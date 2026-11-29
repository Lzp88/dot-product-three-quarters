import AngularRank.EquallySpacedDefs
import AngularRank.MainDefs
import AngularRank.RankCost
import AngularRank.Rays
import AngularRank.EquallySpaced.Transcendental
import AngularRank.EquallySpaced.Totient
import AngularRank.EquallySpaced.RankTransfer
import AngularRank.EquallySpaced.Dobrowolski
import AngularRank.EquallySpaced.LargeHeight
import AngularRank.EquallySpaced.SmallHeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Equally spaced directions

The multiplicative rank of the cosines of the differences of `D` equally
spaced angles in the band is at least a constant times `D / log⁶ (2D)`,
assuming Dobrowolski's theorem. With Lemma 2.3 this bounds from below the
number of dot products of a point set on equally spaced rays.
-/

namespace AngularRank

open EquallySpaced IntermediateField

/-! ### Elementary inequalities -/

/-- `log (2D) ≥ 1` for `D ≥ 2`. -/
theorem one_le_log_two_mul_natCast {D : ℕ} (hD : 2 ≤ D) : 1 ≤ Real.log (2 * (D : ℝ)) := by
  have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

/-- `D / log⁶ (2D)` tends to infinity. -/
theorem exists_forall_le_div_log_pow (T : ℝ) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → T ≤ (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 := by
  have hT : (0 : ℝ) < max T 1 := lt_max_of_lt_right one_pos
  have hc : (0 : ℝ) < 1 / (2 * max T 1) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 6)).def hc
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 2 ⌈a⌉₊, fun D hD => ?_⟩
  have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hD
  have hDa : a ≤ (D : ℝ) := by
    have h1 : ⌈a⌉₊ ≤ D := le_trans (le_max_right _ _) hD
    exact (Nat.ceil_le.mp h1)
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hL := one_le_log_two_mul_natCast hD2
  have hL6 : (0 : ℝ) < Real.log (2 * (D : ℝ)) ^ 6 := by positivity
  have h2 := ha (2 * (D : ℝ)) (by linarith)
  rw [Real.norm_of_nonneg hL6.le, id, Real.norm_of_nonneg (by positivity)] at h2
  rw [le_div_iff₀ hL6]
  have h3 : max T 1 * Real.log (2 * (D : ℝ)) ^ 6 ≤ D := by
    calc max T 1 * Real.log (2 * (D : ℝ)) ^ 6
        ≤ max T 1 * (1 / (2 * max T 1) * (2 * (D : ℝ))) := by gcongr
      _ = D := by field_simp
  calc T * Real.log (2 * (D : ℝ)) ^ 6 ≤ max T 1 * Real.log (2 * (D : ℝ)) ^ 6 := by
        gcongr
        exact le_max_left _ _
    _ ≤ (D : ℝ) := h3

/-- The function `x / (1 + log₂ x)` is increasing on `x ≥ 2`. -/
theorem mul_one_add_logb_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    x * (1 + Real.logb 2 y) ≤ y * (1 + Real.logb 2 x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2' : 0 < Real.log 2 := by linarith
  have hs : 1 ≤ y / x := by rwa [one_le_div hx0]
  have hs0 : 0 < y / x := by positivity
  have h1 : Real.logb 2 y = Real.logb 2 x + Real.logb 2 (y / x) := by
    rw [← Real.logb_mul hx0.ne' hs0.ne']
    congr 1
    field_simp
  have h2 : Real.logb 2 (y / x) ≤ 2 * (y / x - 1) := by
    rw [Real.logb, div_le_iff₀ hlog2']
    have h3 := Real.log_le_sub_one_of_pos hs0
    nlinarith
  have h4 : 1 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]
    simpa using hx
  have h5 : 1 + Real.logb 2 y ≤ y / x * (1 + Real.logb 2 x) := by
    rw [h1]
    nlinarith
  calc x * (1 + Real.logb 2 y) ≤ x * (y / x * (1 + Real.logb 2 x)) := by gcongr
    _ = y * (1 + Real.logb 2 x) := by field_simp

/-- `1 + log₂ (6D) ≤ 6 log⁴ (2D)` for `D ≥ 2`. -/
theorem one_add_logb_six_mul_le {D : ℕ} (hD : 2 ≤ D) :
    1 + Real.logb 2 (6 * (D : ℝ)) ≤ 6 * Real.log (2 * (D : ℝ)) ^ 4 := by
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hL := one_le_log_two_mul_natCast hD
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2' : 0 < Real.log 2 := by linarith
  have h1 : Real.log (6 * (D : ℝ)) = Real.log 3 + Real.log (2 * (D : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h2 : Real.log 3 ≤ Real.log (2 * (D : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h3 : Real.logb 2 (6 * (D : ℝ)) ≤ 4 * Real.log (2 * (D : ℝ)) := by
    rw [Real.logb, div_le_iff₀ hlog2', h1]
    nlinarith
  have h4 : Real.log (2 * (D : ℝ)) ≤ Real.log (2 * (D : ℝ)) ^ 4 :=
    le_self_pow₀ hL (by norm_num)
  linarith

/-! ### Small `D` -/

/-- The multiplicative rank of the cosines is at least one: `cos α ≠ 1`. -/
theorem one_le_mulRank_equallySpacedCosines {D : ℕ} {α : ℝ} (hD : 2 ≤ D)
    (hpos : 0 < (D : ℝ) * α) (hle : (D : ℝ) * α ≤ Real.pi / 6) :
    1 ≤ mulRank (equallySpacedCosines D α) := by
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hα : 0 < α := (pos_iff_pos_of_mul_pos hpos).mp (by linarith)
  have hα2 : 2 * α ≤ Real.pi / 6 := le_trans (by nlinarith) hle
  have hfin : (Real.log '' equallySpacedCosines D α).Finite :=
    ((Set.finite_Ico 1 D).image _).image _
  have : FiniteDimensional ℚ (Submodule.span ℚ (Real.log '' equallySpacedCosines D α)) :=
    FiniteDimensional.span_of_finite ℚ hfin
  have hmem : Real.log (Real.cos α) ∈
      Submodule.span ℚ (Real.log '' equallySpacedCosines D α) :=
    Submodule.subset_span ⟨Real.cos α, ⟨1, ⟨le_refl 1, hD⟩, by simp⟩, rfl⟩
  have hne : Real.log (Real.cos α) ≠ 0 := by
    have h1 : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.cos α < 1 := by
      have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0)
        (by linarith [Real.pi_pos] : α ≤ Real.pi / 2) hα
      rwa [Real.cos_zero] at h3
    exact (Real.log_neg h1 h2).ne
  unfold mulRank
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨_, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩

/-! ### The field `ℚ(z)` -/

/-- The generator of `ℚ(z)`, `z = e^{2iα}`, is not zero. -/
theorem gen_zeta_ne_zero (α : ℝ) : AdjoinSimple.gen ℚ (zeta α) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : ℚ⟮zeta α⟯ => (x : ℂ)) h
  simp only [AdjoinSimple.coe_gen, ZeroMemClass.coe_zero] at h1
  exact Complex.exp_ne_zero _ h1

/-- In the band, `1 + z ^ p ≠ 0` in `ℚ(z)` for `p < D`. -/
theorem one_add_gen_zeta_pow_ne_zero {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {p : ℕ} (hp : p < D) :
    1 + AdjoinSimple.gen ℚ (zeta α) ^ p ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : ℚ⟮zeta α⟯ => (x : ℂ)) h
  simp only [IntermediateField.coe_add, IntermediateField.coe_one, IntermediateField.coe_pow,
    AdjoinSimple.coe_gen, ZeroMemClass.coe_zero] at h1
  exact one_add_zeta_pow_ne_zero hpos hle hp h1

/-- If the generator of `ℚ(z)` is a root of unity, its order is at least `6 D`. -/
theorem le_of_gen_zeta_pow_eq_one {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) {n : ℕ} (hn : 0 < n)
    (h : AdjoinSimple.gen ℚ (zeta α) ^ n = 1) : 6 * D ≤ n := by
  refine le_of_zeta_pow_eq_one hpos hle hn ?_
  have h1 := congrArg (fun x : ℚ⟮zeta α⟯ => (x : ℂ)) h
  simpa only [IntermediateField.coe_one, IntermediateField.coe_pow, AdjoinSimple.coe_gen]
    using h1

/-- An embedding of `ℚ(ζ)` is determined by its value at `ζ`. -/
theorem injective_apply_gen (ζ : ℂ) :
    Function.Injective fun σ : ℚ⟮ζ⟯ →+* ℂ => σ (AdjoinSimple.gen ℚ ζ) := by
  intro σ τ h
  have h1 : σ.toRatAlgHom = τ.toRatAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  ext x
  exact DFunLike.congr_fun h1 x

/-- A number field containing a primitive `N`-th root of unity with `N ≥ 6D`
has degree at least `D / log⁴ (2D)`. -/
theorem div_log_pow_le_finrank_of_isPrimitiveRoot {K : Type} [Field K] [NumberField K] {z : K}
    {N D : ℕ} (hD : 2 ≤ D) (hN : 6 * D ≤ N) (h : IsPrimitiveRoot z N) :
    (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 4 ≤ (Module.finrank ℚ K : ℝ) := by
  have hN0 : 0 < N := by omega
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hNr : (6 : ℝ) * D ≤ N := by exact_mod_cast hN
  have hL := one_le_log_two_mul_natCast hD
  have h1 : (N.totient : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast totient_le_finrank_of_isPrimitiveRoot hN0 h
  have h2 := le_totient_mul N hN0
  have h3 := mul_one_add_logb_le (x := 6 * (D : ℝ)) (y := N) (by linarith) hNr
  have h4 := one_add_logb_six_mul_le hD
  have h5 : 0 ≤ 1 + Real.logb 2 (N : ℝ) := by
    have : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN0)
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have h6 : (N : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (1 + Real.logb 2 (N : ℝ)) :=
    h2.trans (by gcongr)
  have h7 : 6 * (D : ℝ) * N ≤
      (Module.finrank ℚ K : ℝ) * (N * (6 * Real.log (2 * (D : ℝ)) ^ 4)) := by
    calc 6 * (D : ℝ) * N
        ≤ 6 * D * ((Module.finrank ℚ K : ℝ) * (1 + Real.logb 2 (N : ℝ))) := by gcongr
      _ = (Module.finrank ℚ K : ℝ) * (6 * D * (1 + Real.logb 2 (N : ℝ))) := by ring
      _ ≤ (Module.finrank ℚ K : ℝ) * (N * (1 + Real.logb 2 (6 * (D : ℝ)))) := by gcongr
      _ ≤ (Module.finrank ℚ K : ℝ) * (N * (6 * Real.log (2 * (D : ℝ)) ^ 4)) := by gcongr
  rw [div_le_iff₀ (by positivity)]
  have h8 : 6 * (N : ℝ) * D ≤
      6 * N * ((Module.finrank ℚ K : ℝ) * Real.log (2 * (D : ℝ)) ^ 4) := by linarith
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- If the height of `z = e^{2iα}` is small, the degree of `ℚ(z)` is large:
by Dobrowolski's bound when `z` is not a root of unity, and because the order
of `z` is at least `6D` when it is. -/
theorem finrank_adjoin_zeta_ge {D : ℕ} {α : ℝ} (hD : 2 ≤ D) (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) [NumberField ℚ⟮zeta α⟯] {b : ℝ} (hb : 0 < b)
    (hDob : (∀ n : ℕ, 0 < n → AdjoinSimple.gen ℚ (zeta α) ^ n ≠ 1) →
      b / Real.log (2 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ)) ^ 3 ≤
        heightSum (AdjoinSimple.gen ℚ (zeta α)))
    (hΛ : heightSum (AdjoinSimple.gen ℚ (zeta α)) ≤
      61 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * D) / D) :
    min 1 (b / 61) * (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 4 ≤
      (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) := by
  have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hL : 1 ≤ Real.log (2 * (D : ℝ)) := one_le_log_two_mul_natCast hD
  have hL4 : 1 ≤ Real.log (2 * (D : ℝ)) ^ 4 := one_le_pow₀ hL
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ ℚ⟮zeta α⟯)
  rw [div_le_iff₀ (by positivity)]
  by_cases htor : ∀ n : ℕ, 0 < n → AdjoinSimple.gen ℚ (zeta α) ^ n ≠ 1
  · have h1 := (hDob htor).trans hΛ
    rcases le_or_gt (D : ℝ) (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) with hdD | hdD
    · calc min 1 (b / 61) * (D : ℝ) ≤ 1 * D := by
            gcongr
            exact min_le_left _ _
        _ = D := one_mul _
        _ ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) := hdD
        _ ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * (D : ℝ)) ^ 4 :=
            le_mul_of_one_le_right (by linarith) hL4
    · have hld : 0 < Real.log (2 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ)) :=
        Real.log_pos (by linarith)
      have hld' : Real.log (2 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ)) ≤ Real.log (2 * (D : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : b / Real.log (2 * (D : ℝ)) ^ 3 ≤
          b / Real.log (2 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ)) ^ 3 := by gcongr
      have h3 := h2.trans h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
      calc min 1 (b / 61) * (D : ℝ) ≤ b / 61 * D := by
            gcongr
            exact min_le_right _ _
        _ ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * (D : ℝ)) ^ 4 := by
            nlinarith
  · push Not at htor
    obtain ⟨n, hn, hzn⟩ := htor
    have hfin : IsOfFinOrder (AdjoinSimple.gen ℚ (zeta α)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hzn⟩
    have hN0 : 0 < orderOf (AdjoinSimple.gen ℚ (zeta α)) := orderOf_pos_iff.mpr hfin
    have hN : 6 * D ≤ orderOf (AdjoinSimple.gen ℚ (zeta α)) :=
      le_of_gen_zeta_pow_eq_one hpos hle hN0 (pow_orderOf_eq_one _)
    have h1 := div_log_pow_le_finrank_of_isPrimitiveRoot hD hN
      (IsPrimitiveRoot.orderOf (AdjoinSimple.gen ℚ (zeta α)))
    rw [div_le_iff₀ (by positivity)] at h1
    calc min 1 (b / 61) * (D : ℝ) ≤ 1 * D := by
          gcongr
          exact min_le_left _ _
      _ = D := one_mul _
      _ ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * (D : ℝ)) ^ 4 := h1

/-- Large height: half the number of primes between `D / 2` and `D` is at
most the multiplicative rank plus two. -/
theorem card_dyadicPrimes_le_of_large_height {D : ℕ} {α : ℝ} (hD : 4 ≤ D)
    (hpos : 0 < (D : ℝ) * α) (hle : (D : ℝ) * α ≤ Real.pi / 6) [NumberField ℚ⟮zeta α⟯]
    (hΛ : 61 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * D) / D <
      heightSum (AdjoinSimple.gen ℚ (zeta α))) :
    ((dyadicPrimes D).card : ℝ) / 2 ≤ (mulRank (equallySpacedCosines D α) : ℝ) + 2 := by
  have hz := gen_zeta_ne_zero α
  have hz1 : 1 + AdjoinSimple.gen ℚ (zeta α) ≠ 0 := by
    simpa using one_add_gen_zeta_pow_ne_zero hpos hle (p := 1) (by omega)
  obtain ⟨R, hR, φ, u, v, hφ, hrank⟩ := large_height_rank hz hz1 hD
    (fun p hp => one_add_gen_zeta_pow_ne_zero hpos hle (mem_dyadicPrimes.mp hp).1) hΛ
  have h1 := rank_placeMatrix_le hpos hle (dyadicPrimes D)
    (fun p hp => ⟨(mem_dyadicPrimes.mp hp).2.1.one_lt.le, (mem_dyadicPrimes.mp hp).1⟩) φ hφ u v
  have h2 : ((placeMatrix (AdjoinSimple.gen ℚ (zeta α)) (dyadicPrimes D) φ u v).rank : ℝ) ≤
      (mulRank (equallySpacedCosines D α) : ℝ) + 2 := by exact_mod_cast h1
  linarith

/-- The table with entries `log |σ (1 + z ^ p)| + u_σ + p v_σ`, with rows indexed
by the complex embeddings `σ` of `ℚ(z)` and columns by the primes `p` between
`m / 2` and `m`, where `m ≤ D` and `u`, `v` are arbitrary real vectors, has rank
at most the multiplicative rank plus two. -/
theorem rank_embeddings_placeMatrix_le {D : ℕ} {α : ℝ} (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) [NumberField ℚ⟮zeta α⟯] {m : ℕ} (hm : m ≤ D)
    (u v : (ℚ⟮zeta α⟯ →+* ℂ) → ℝ) :
    ((placeMatrix (AdjoinSimple.gen ℚ (zeta α)) (dyadicPrimes m)
      (fun (σ : ℚ⟮zeta α⟯ →+* ℂ) (x : ℚ⟮zeta α⟯) => Real.log ‖σ x‖) u v).rank : ℝ) ≤
      (mulRank (equallySpacedCosines D α) : ℝ) + 2 := by
  have h1 := rank_placeMatrix_le hpos hle (dyadicPrimes m)
    (fun p hp => ⟨(mem_dyadicPrimes.mp hp).2.1.one_lt.le,
      lt_of_lt_of_le (mem_dyadicPrimes.mp hp).1 hm⟩)
    (fun (σ : ℚ⟮zeta α⟯ →+* ℂ) (x : ℚ⟮zeta α⟯) => Real.log ‖σ x‖)
    (fun σ a b ha hb => by
      have ha' : ‖σ a‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ha)
      have hb' : ‖σ b‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hb)
      change Real.log ‖σ (a * b)‖ = Real.log ‖σ a‖ + Real.log ‖σ b‖
      rw [map_mul, norm_mul, Real.log_mul ha' hb']) u v
  exact_mod_cast h1

/-- Small height: with `m` about `c₀ D / log⁵ (2D)`, the table over the
complex embeddings and the primes between `m / 2` and `m` has large rank, so
the multiplicative rank is at least a constant times `D / log⁶ (2D)`. -/
theorem mulRank_ge_of_small_height {D : ℕ} {α : ℝ} (hD : 2 ≤ D) (hpos : 0 < (D : ℝ) * α)
    (hle : (D : ℝ) * α ≤ Real.pi / 6) [NumberField ℚ⟮zeta α⟯]
    {b ε c₁ cπ c₀ : ℝ} {m₀ n₀ : ℕ} (hb : 0 < b) (hc₁ : 0 < c₁) (hcπ : 0 < cπ)
    (hc₀ : 0 < c₀) (hc₀b : c₀ ≤ min 1 (b / 61)) (hc₀ε : c₀ ≤ ε / 61)
    (hDob : (∀ n : ℕ, 0 < n → AdjoinSimple.gen ℚ (zeta α) ^ n ≠ 1) →
      b / Real.log (2 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ)) ^ 3 ≤
        heightSum (AdjoinSimple.gen ℚ (zeta α)))
    (hsm : ∀ m : ℕ, m₀ ≤ m →
      (∀ p ∈ dyadicPrimes m, 1 + AdjoinSimple.gen ℚ (zeta α) ^ p ≠ 0) →
      (m : ℝ) * heightSum (AdjoinSimple.gen ℚ (zeta α)) ≤
        ε * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) →
      (m : ℝ) * Real.log (2 * m) ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) →
      c₁ * ((dyadicPrimes m).card : ℝ) ≤
        ((placeMatrix (AdjoinSimple.gen ℚ (zeta α)) (dyadicPrimes m)
          (fun (σ : ℚ⟮zeta α⟯ →+* ℂ) (x : ℚ⟮zeta α⟯) => Real.log ‖σ x‖)
          (fun _ => -(Real.log 2 / 2))
          (fun σ => -Real.posLog ‖σ (AdjoinSimple.gen ℚ (zeta α))‖)).rank : ℝ))
    (hπ : ∀ m : ℕ, n₀ ≤ m → cπ * (m : ℝ) / Real.log m ≤ ((dyadicPrimes m).card : ℝ))
    (hM : ((max m₀ (max n₀ 2) : ℕ) : ℝ) ≤ c₀ * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6))
    (hq : 2 ≤ c₁ * cπ * c₀ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6))
    (hΛ : heightSum (AdjoinSimple.gen ℚ (zeta α)) ≤
      61 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * D) / D) :
    c₁ * cπ * c₀ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤
      (mulRank (equallySpacedCosines D α) : ℝ) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hL : 1 ≤ Real.log (2 * (D : ℝ)) := one_le_log_two_mul_natCast hD
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ ℚ⟮zeta α⟯)
  have hc₀1 : c₀ ≤ 1 := hc₀b.trans (min_le_left _ _)
  generalize hLdef : Real.log (2 * (D : ℝ)) = L at *
  generalize hddef : (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) = d at *
  generalize hΛdef : heightSum (AdjoinSimple.gen ℚ (zeta α)) = Λ at *
  have hL0 : 0 < L := by linarith
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ hL
  -- the number `x = c₀ D / log⁵ (2D)` and its integer part `m`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = c₀ * (D : ℝ) / L ^ 5 := ⟨_, rfl⟩
  have hxq : c₀ * ((D : ℝ) / L ^ 6) = x / L := by
    rw [hxdef]
    field_simp
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxL : x / L ≤ x := div_le_self hx0 hL
  have hxD : x ≤ D := by
    rw [hxdef]
    calc c₀ * (D : ℝ) / L ^ 5 ≤ c₀ * (D : ℝ) := div_le_self (by positivity) hL5
      _ ≤ 1 * (D : ℝ) := by gcongr
      _ = D := one_mul _
  have hMx : ((max m₀ (max n₀ 2) : ℕ) : ℝ) ≤ x := by
    rw [hxq] at hM
    exact hM.trans hxL
  have hMm : max m₀ (max n₀ 2) ≤ ⌊x⌋₊ := Nat.le_floor hMx
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊x⌋₊ := ⟨_, rfl⟩
  rw [← hmdef] at hMm
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hMm
  have hn₀ : n₀ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hMm
  have hm2 : 2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hMm
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmx : (m : ℝ) ≤ x := by
    rw [hmdef]
    exact Nat.floor_le hx0
  have hmD : m ≤ D := by exact_mod_cast hmx.trans hxD
  have hmD' : (m : ℝ) ≤ D := by exact_mod_cast hmD
  have hxm : x / 2 ≤ m := by
    have h1 := Nat.sub_one_lt_floor x
    rw [← hmdef] at h1
    linarith
  -- the two hypotheses on `m`
  have hs1 : (m : ℝ) * Λ ≤ ε * d := by
    rcases le_or_gt Λ 0 with hneg | hposΛ
    · have hε : 0 ≤ ε := by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hneg).trans (by positivity)
    · calc (m : ℝ) * Λ ≤ x * (61 * d * L / D) := mul_le_mul hmx hΛ hposΛ.le hx0
        _ = 61 * c₀ * d / L ^ 4 := by
            rw [hxdef]
            field_simp
        _ ≤ 61 * c₀ * d := div_le_self (by positivity) hL4
        _ ≤ ε * d := by nlinarith
  have hs2 : (m : ℝ) * Real.log (2 * m) ≤ d := by
    have hlog : Real.log (2 * (m : ℝ)) ≤ L := by
      rw [← hLdef]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hdeg := finrank_adjoin_zeta_ge hD hpos hle hb
      (by rw [hddef, hΛdef]; exact hDob) (by rw [hddef, hΛdef, hLdef]; exact hΛ)
    rw [hddef, hLdef] at hdeg
    calc (m : ℝ) * Real.log (2 * m) ≤ x * L := mul_le_mul hmx hlog hlog0 hx0
      _ = c₀ * (D : ℝ) / L ^ 4 := by
          rw [hxdef]
          field_simp
      _ ≤ min 1 (b / 61) * (D : ℝ) / L ^ 4 := by gcongr
      _ ≤ d := hdeg
  -- the rank of the table
  have h1 := hsm m hm₀ (fun p hp => one_add_gen_zeta_pow_ne_zero hpos hle
    (lt_of_lt_of_le (mem_dyadicPrimes.mp hp).1 hmD)) hs1 hs2
  have h2 := rank_embeddings_placeMatrix_le hpos hle hmD (fun _ => -(Real.log 2 / 2))
    (fun σ => -Real.posLog ‖σ (AdjoinSimple.gen ℚ (zeta α))‖)
  have h3 := hπ m hn₀
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hlogm' : Real.log m ≤ L := by
    rw [← hLdef]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : cπ * (x / 2) / L ≤ cπ * (m : ℝ) / Real.log m :=
    div_le_div₀ (by positivity) (by gcongr) hlogm hlogm'
  have h5 : cπ * (x / 2) / L = cπ / 2 * (x / L) := by ring
  have h6 : c₁ * (cπ / 2 * (x / L)) ≤ (mulRank (equallySpacedCosines D α) : ℝ) + 2 := by
    calc c₁ * (cπ / 2 * (x / L)) = c₁ * (cπ * (x / 2) / L) := by rw [h5]
      _ ≤ c₁ * ((dyadicPrimes m).card : ℝ) := by
          gcongr
          exact h4.trans h3
      _ ≤ _ := h1
      _ ≤ _ := h2
  have h7 : c₁ * cπ * c₀ / 4 * ((D : ℝ) / L ^ 6) = c₁ * cπ / 4 * (x / L) := by
    rw [← hxq]
    ring
  rw [h7] at hq ⊢
  linarith

/-- **Equally spaced directions.** Assume Dobrowolski's theorem. There is an
absolute `c > 0` such that for all `D ≥ 2` and `0 < D α ≤ π / 6` the
multiplicative rank of the cosines `cos (k α)`, `1 ≤ k < D`, is at least
`c D / log⁶ (2D)`. -/
theorem equally_spaced_rank (hDob : DobrowolskiBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℕ) (α : ℝ), 2 ≤ D → 0 < (D : ℝ) * α →
      (D : ℝ) * α ≤ Real.pi / 6 →
      c * (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 ≤
        (mulRank (equallySpacedCosines D α) : ℝ) := by
  obtain ⟨b, hb, hbK⟩ := heightSum_ge_of_not_torsion hDob
  obtain ⟨ε, hε, m₀, c₁, hc₁, hsm⟩ := small_height_rank
  obtain ⟨cπ, hcπ, n₀, hπ⟩ := exists_card_dyadicPrimes_ge
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = min 1 (min (b / 61) (ε / 61)) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀def]
    positivity
  have hc₀b : c₀ ≤ min 1 (b / 61) := by
    rw [hc₀def]
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hc₀ε : c₀ ≤ ε / 61 := by
    rw [hc₀def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := exists_forall_le_div_log_pow
    (max (((max m₀ (max n₀ 2) : ℕ) : ℝ) / c₀) (max (8 / cπ) (8 / (c₁ * cπ * c₀))))
  obtain ⟨D₀, hD₀def⟩ : ∃ D₀ : ℕ, D₀ = max N (max n₀ 4) := ⟨_, rfl⟩
  have hD₀N : N ≤ D₀ := by
    rw [hD₀def]
    exact le_max_left _ _
  have hD₀n : n₀ ≤ D₀ := by
    rw [hD₀def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hD₀4 : 4 ≤ D₀ := by
    rw [hD₀def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hD₀pos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = min (1 / 2) (min (cπ / 4) (min (c₁ * cπ * c₀ / 4) (1 / D₀))) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hcdef]
    exact min_le_left _ _
  have hcπ4 : c ≤ cπ / 4 := by
    rw [hcdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ c₁ * cπ * c₀ / 4 := by
    rw [hcdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcD : c ≤ 1 / D₀ := by
    rw [hcdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc, ?_⟩
  intro D α hD hpos hle
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hL : 1 ≤ Real.log (2 * (D : ℝ)) := one_le_log_two_mul_natCast hD
  have hL6 : 1 ≤ Real.log (2 * (D : ℝ)) ^ 6 := one_le_pow₀ hL
  rw [mul_div_assoc]
  have hq0 : 0 ≤ (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 := by positivity
  have hqD : (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 ≤ D := div_le_self (by positivity) hL6
  rcases lt_or_ge D D₀ with hsmall | hlarge
  · -- small `D`
    have h1 : (1 : ℝ) ≤ (mulRank (equallySpacedCosines D α) : ℝ) := by
      exact_mod_cast one_le_mulRank_equallySpacedCosines hD hpos hle
    have hDD₀ : (D : ℝ) ≤ D₀ := by exact_mod_cast hsmall.le
    calc c * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤ 1 / D₀ * D := by gcongr
      _ = D / D₀ := by ring
      _ ≤ 1 := (div_le_one hD₀pos).mpr hDD₀
      _ ≤ _ := h1
  · -- large `D`
    have hD4 : 4 ≤ D := hD₀4.trans hlarge
    have hT := hN D (hD₀N.trans hlarge)
    have hM : ((max m₀ (max n₀ 2) : ℕ) : ℝ) ≤
        c₀ * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) := by
      have h1 := (le_max_left _ _).trans hT
      rw [div_le_iff₀ hc₀] at h1
      linarith
    have hqπ : 2 ≤ cπ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) := by
      have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
      rw [div_le_iff₀ hcπ] at h1
      linarith
    have hq3 : 2 ≤ c₁ * cπ * c₀ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) := by
      have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    by_cases htr : Transcendental ℚ (Real.cos α)
    · -- a transcendental cosine
      have h1 := mulRank_of_transcendental hpos hle htr
      have h2 : (D : ℝ) - 1 ≤ (mulRank (equallySpacedCosines D α) : ℝ) := by
        have h3 : ((D - 1 : ℕ) : ℝ) ≤ (mulRank (equallySpacedCosines D α) : ℝ) := by
          exact_mod_cast h1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h3
      have h4 : c * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤ 1 / 2 * D := by gcongr
      linarith
    · -- an algebraic cosine
      have halg : IsAlgebraic ℚ (Real.cos α) := by
        by_contra h
        exact htr h
      have hζ := isAlgebraic_zeta halg
      have : FiniteDimensional ℚ ℚ⟮zeta α⟯ :=
        IntermediateField.adjoin.finiteDimensional hζ.isIntegral
      have : NumberField ℚ⟮zeta α⟯ := {}
      by_cases hΛ : 61 * (Module.finrank ℚ ℚ⟮zeta α⟯ : ℝ) * Real.log (2 * D) / D <
          heightSum (AdjoinSimple.gen ℚ (zeta α))
      · -- large height
        have h1 := card_dyadicPrimes_le_of_large_height hD4 hpos hle hΛ
        have h2 := hπ D (hD₀n.trans hlarge)
        have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith)
        have hlogD' : Real.log (D : ℝ) ≤ Real.log (2 * (D : ℝ)) ^ 6 :=
          (Real.log_le_log (by linarith) (by linarith)).trans (le_self_pow₀ hL (by norm_num))
        have h3 : cπ * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤
            cπ * (D : ℝ) / Real.log (D : ℝ) := by
          rw [mul_div_assoc]
          gcongr
        have h4 : c * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤
            cπ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) := by gcongr
        linarith
      · -- small height
        rw [not_lt] at hΛ
        have h1 := mulRank_ge_of_small_height hD hpos hle hb hc₁ hcπ hc₀ hc₀b hc₀ε
          (hbK ℚ⟮zeta α⟯ (AdjoinSimple.gen ℚ (zeta α)) (gen_zeta_ne_zero α)
            (injective_apply_gen _))
          (fun m => hsm ℚ⟮zeta α⟯ (AdjoinSimple.gen ℚ (zeta α)) m (gen_zeta_ne_zero α)
            (injective_apply_gen _))
          hπ hM hq3 hΛ
        have h4 : c * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) ≤
            c₁ * cπ * c₀ / 4 * ((D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) := by gcongr
        linarith

/-- **Dot products on equally spaced rays.** Assume Dobrowolski's theorem and
Freiman's lemma. If `P` contains `h` points on each of `D` rays with equally
spaced directions in the band, then `P` has at least
`h + c h D / log⁶ (2D)` distinct dot products. -/
theorem equally_spaced_dot_products (hDob : DobrowolskiBound) (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D h : ℕ) (α β : ℝ) (A : Fin D → Finset ℝ) (P : Finset (ℝ × ℝ)),
      2 ≤ D → 0 < h → 0 < (D : ℝ) * α → (D : ℝ) * α ≤ Real.pi / 6 →
      (∀ i, (A i).card = h) → (∀ i, ∀ r ∈ A i, 0 < r) →
      (∀ i, ∀ r ∈ A i, r • Reduction.unitAt (β + (i : ℝ) * α) ∈ P) →
      (h : ℝ) + c * (h : ℝ) * (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 ≤
        ((dotSet P).card : ℝ) := by
  obtain ⟨c, hc, hrank⟩ := equally_spaced_rank hDob
  refine ⟨c / 2, by positivity, ?_⟩
  intro D h α β A P hD hh hpos hle hcard hApos hP
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hα : 0 < α := (pos_iff_pos_of_mul_pos hpos).mp (by linarith)
  have hpi := Real.pi_pos
  -- the cosines of the differences of the directions
  obtain ⟨g, hgdef⟩ : ∃ g : Fin D → Fin D → ℝ,
      g = fun (i j : Fin D) => Real.cos ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * α) := ⟨_, rfl⟩
  have hg : ∀ i j, 0 < g i j := by
    intro i j
    rw [hgdef]
    have hi : ((i : ℕ) : ℝ) < D := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℝ) < D := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * α ≤ (D : ℝ) * α := by nlinarith
    have h2 : -((D : ℝ) * α) ≤ (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * α := by nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hgii : ∀ i, g i i = 1 := by
    intro i
    rw [hgdef]
    simp
  have hT : ∀ i j a, a ∈ A i → ∀ b ∈ A j, g i j * a * b ∈ dotSet P := by
    intro i j a ha b hb
    rw [Reduction.mem_dotSet]
    refine ⟨_, hP i a ha, _, hP j b hb, ?_⟩
    have h1 : (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * α =
        (β + ((i : ℕ) : ℝ) * α) - (β + ((j : ℕ) : ℝ) * α) := by ring
    rw [hgdef]
    simp only [Reduction.dot, Reduction.unitAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [h1, Real.cos_sub]
    ring
  have key := Reduction.dot_products_pay_for_rank hFreiman (by omega : 0 < D) hh g hg A
    (fun i a ha => hApos i a ha) hcard (dotSet P) hT
  -- the cosines `cos (k α)` are among the normalized entries
  have hsub : equallySpacedCosines D α ⊆ Set.range (fun ij : Fin D × Fin D =>
      g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2)) := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(⟨k, hk.2⟩, ⟨0, by omega⟩), ?_⟩
    simp only [hgii, mul_one, Real.sqrt_one, div_one]
    rw [hgdef]
    simp
  have hmono : mulRank (equallySpacedCosines D α) ≤
      mulRank (Set.range (fun ij : Fin D × Fin D =>
        g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2))) := by
    unfold mulRank
    have : FiniteDimensional ℚ (Submodule.span ℚ (Real.log '' Set.range
        (fun ij : Fin D × Fin D => g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2)))) :=
      FiniteDimensional.span_of_finite ℚ ((Set.finite_range _).image _)
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hsub))
  have hmono' : (mulRank (equallySpacedCosines D α) : ℝ) ≤
      (mulRank (Set.range (fun ij : Fin D × Fin D =>
        g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2))) : ℝ) := by
    exact_mod_cast hmono
  have h1 := hrank D α hD hpos hle
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h2 : c / 2 * (h : ℝ) * (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6 =
      (c * (D : ℝ) / Real.log (2 * (D : ℝ)) ^ 6) * h / 2 := by ring
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right (h1.trans hmono') hh0]

end AngularRank
