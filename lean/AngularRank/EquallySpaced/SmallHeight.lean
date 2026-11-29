import AngularRank.EquallySpaced.DyadicPrimes
import AngularRank.EquallySpaced.RootProximity
import AngularRank.EquallySpaced.Denominators
import AngularRank.EquallySpaced.PoissonSeparation
import AngularRank.EquallySpaced.Spectral

/-!
# Equally spaced directions: small height

Let `z` be a nonzero generator of a number field of degree `d`, and let `m` be
large with `m log (2m) ≤ d` and `1 + z ^ p ≠ 0` for the primes `p` between
`m / 2` and `m`. If the height sum of `z` is at most a small constant times
`d / m`, then the normalized table with entries
`log |1 + σ(z) ^ p| - (log 2) / 2 - p log⁺ |σ(z)|` at the complex embeddings
`σ`, for these primes `p`, has rank at least a constant times the number of
these primes. This entry is `log |1 + w ^ p| - (log 2) / 2` for the reflection
`w` of `σ(z)` into the closed unit disk; many of the reflected conjugates are
close to the unit circle and separated, and such samples detect rank.
-/

namespace AngularRank
namespace EquallySpaced

/-- If `c m / log m ≤ N` and `1 / c ≤ log m`, then `m ≤ log² m · N`. -/
private theorem le_log_sq_mul_of_div_log_le {c t N : ℝ} (hc : 0 < c)
    (hlog : 1 / c ≤ Real.log t) (ht : 0 ≤ t) (hN : c * t / Real.log t ≤ N) :
    t ≤ Real.log t ^ 2 * N := by
  have hlogpos : 0 < Real.log t := lt_of_lt_of_le (by positivity) hlog
  have h1 : 1 ≤ c * Real.log t := by
    have h := mul_le_mul_of_nonneg_left hlog hc.le
    rwa [mul_one_div_cancel hc.ne'] at h
  calc t = 1 * t := (one_mul t).symm
    _ ≤ c * Real.log t * t := mul_le_mul_of_nonneg_right h1 ht
    _ = Real.log t ^ 2 * (c * t / Real.log t) := by
      field_simp
    _ ≤ Real.log t ^ 2 * N := mul_le_mul_of_nonneg_left hN (by positivity)

/-- Points of the closed unit disk whose pairwise interaction is not too
negative and which are mostly close to the unit circle: the table of the values
`log |1 + w_i ^ p| - (log 2) / 2`, for the primes `p` between `m / 2` and `m`,
has rank at least a constant times the number of these primes. -/
theorem analytic_small_height :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (Λ : ℝ) (m : ℕ), m₀ ≤ m →
        (∀ i, w i ≠ 0) → (∀ i, ‖w i‖ ≤ 1) →
        (∀ i j, i ≠ j → 1 - w i * starRingEnd ℂ (w j) ≠ 0) →
        ∑ i, -Real.log ‖w i‖ ≤ 2 * Λ →
        -(2 * (Fintype.card ι : ℝ) * Λ) ≤
          ∑ i, ∑ j, (if i = j then 0 else Real.log ‖1 - w i * starRingEnd ℂ (w j)‖) →
        (m : ℝ) * Λ ≤ ε * Fintype.card ι →
        (m : ℝ) * Real.log (2 * m) ≤ Fintype.card ι →
        (∀ i, ∀ p ∈ dyadicPrimes m, 1 + w i ^ p ≠ 0) →
        c * ((dyadicPrimes m).card : ℝ) ≤
          ((Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
            Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) := by
  obtain ⟨ε, hε, hsep⟩ := exists_separated_conjugates
  obtain ⟨c, hc, m₁, hrank⟩ := separated_samples_rank
  obtain ⟨cπ, hcπ, m₂, hprimes⟩ := exists_card_dyadicPrimes_ge
  refine ⟨ε, hε, max (max m₁ m₂) (max 2 ⌈Real.exp (1 / cπ)⌉₊), c, hc, ?_⟩
  intro ι _ _ w Λ m hm hnz hle hne hrad hdisc hs1 hs2 hp
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm2 : m₂ ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm3 : 2 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm4 : Real.exp (1 / cπ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hlog : 1 / cπ ≤ Real.log m := by
    rw [← Real.log_exp (1 / cπ)]
    exact Real.log_le_log (Real.exp_pos _) hm4
  have hcount : (m : ℝ) ≤ Real.log m ^ 2 * (dyadicPrimes m).card :=
    le_log_sq_mul_of_div_log_le hcπ hlog (Nat.cast_nonneg m) (hprimes m hm2)
  obtain ⟨I, hI1, hI2, hI3⟩ := hsep ι w Λ m hm3 hnz hle hne hrad hdisc hs1 hs2
  have key := hrank (↥I) (fun i => w i) m hm1 (fun i => hnz i) (fun i => hle i)
    (fun i => hI2 i i.2) (fun i j hij => hI3 i i.2 j j.2 fun h => hij (Subtype.ext h))
    (by rw [Fintype.card_coe]; exact hI1) (fun i p hp' => hp i p hp') hcount
  refine key.trans ?_
  have hsub := Matrix.rank_submatrix_le
    (Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
      Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2)
    (Subtype.val : ↥I → ι) (id : dyadicPrimes m → dyadicPrimes m)
  exact_mod_cast hsub

section NumberField

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The interaction of two reflected points is bounded below by the distance of
the original points, corrected by their positive logarithms. -/
private theorem log_norm_sub_le_log_norm_one_sub_reflect {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    Real.log ‖x - y‖ - Real.posLog ‖x‖ - Real.posLog ‖y‖ ≤
      Real.log ‖1 - reflect x * starRingEnd ℂ (reflect y)‖ := by
  have h := norm_sub_div_le_norm_one_sub_reflect hx hy
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hmx : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmy : 0 < max 1 ‖y‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 := Real.log_le_log (div_pos hpos (mul_pos hmx hmy)) h
  rw [Real.log_div hpos.ne' (mul_pos hmx hmy).ne', Real.log_mul hmx.ne' hmy.ne',
    ← Real.posLog_eq_log_max_one (norm_nonneg x),
    ← Real.posLog_eq_log_max_one (norm_nonneg y)] at h2
  linarith

/-- The reflected conjugates of `z` satisfy the lower bound for the pairwise
interaction, with the sum over all places of `log⁺ |z|_v` as parameter. -/
private theorem sum_log_reflect_interaction_ge [DecidableEq (K →+* ℂ)] {z : K} (hz : z ≠ 0)
    (hinj : Function.Injective fun σ : K →+* ℂ => σ z) :
    -(2 * (Fintype.card (K →+* ℂ) : ℝ) * heightSum z) ≤
      ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ, (if σ = τ then 0 else
        Real.log ‖1 - reflect (σ z) * starRingEnd ℂ (reflect (τ z))‖) := by
  have hσz : ∀ σ : K →+* ℂ, σ z ≠ 0 := fun σ => (map_ne_zero σ).mpr hz
  have hterm : ∀ σ τ : K →+* ℂ,
      Real.log ‖σ z - τ z‖ - Real.posLog ‖σ z‖ - Real.posLog ‖τ z‖ ≤
        (if σ = τ then 0 else
          Real.log ‖1 - reflect (σ z) * starRingEnd ℂ (reflect (τ z))‖) := by
    intro σ τ
    by_cases hστ : σ = τ
    · rw [if_pos hστ, hστ, sub_self, norm_zero, Real.log_zero]
      have := Real.posLog_nonneg (x := ‖τ z‖)
      linarith
    · rw [if_neg hστ]
      exact log_norm_sub_le_log_norm_one_sub_reflect (hσz σ) (hσz τ)
        fun h => hστ (hinj h)
  have hsum : ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ,
      (Real.log ‖σ z - τ z‖ - Real.posLog ‖σ z‖ - Real.posLog ‖τ z‖) =
      ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ, Real.log ‖σ z - τ z‖ -
        2 * (Fintype.card (K →+* ℂ) : ℝ) * archHeight z := by
    unfold archHeight
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have h1 := sum_log_conjugate_differences_ge hz hinj
  have h2 : ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ,
      (Real.log ‖σ z - τ z‖ - Real.posLog ‖σ z‖ - Real.posLog ‖τ z‖) ≤
      ∑ σ : K →+* ℂ, ∑ τ : K →+* ℂ, (if σ = τ then 0 else
        Real.log ‖1 - reflect (σ z) * starRingEnd ℂ (reflect (τ z))‖) :=
    Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hterm σ τ
  have h3 := finHeight_nonneg z
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [Embeddings.card K ℂ]
  rw [hsum, hcard] at h2
  rw [hcard]
  unfold heightSum
  linarith

end NumberField

/-- There are absolute constants `ε > 0`, `c > 0` and `m₀` such that the
following holds. Let `z` be a nonzero element of a number field of degree `d`
whose values at the complex embeddings are pairwise distinct, and let `m ≥ m₀`
with `1 + z ^ p ≠ 0` for the primes `p` between `m / 2` and `m`,
`m * heightSum z ≤ ε d` and `m log (2m) ≤ d`. Then the table of the values
`log |1 + σ(z) ^ p| - (log 2) / 2 - p log⁺ |σ(z)|` at the complex embeddings `σ`,
for these primes `p`, has rank at least `c` times the number of these primes. -/
theorem small_height_rank :
    ∃ ε : ℝ, 0 < ε ∧ ∃ m₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (z : K) (m : ℕ), z ≠ 0 →
        Function.Injective (fun σ : K →+* ℂ => σ z) → m₀ ≤ m →
        (∀ p ∈ dyadicPrimes m, 1 + z ^ p ≠ 0) →
        (m : ℝ) * heightSum z ≤ ε * (Module.finrank ℚ K : ℝ) →
        (m : ℝ) * Real.log (2 * m) ≤ (Module.finrank ℚ K : ℝ) →
        c * ((dyadicPrimes m).card : ℝ) ≤
          ((placeMatrix z (dyadicPrimes m) (fun (σ : K →+* ℂ) (x : K) => Real.log ‖σ x‖)
            (fun _ => -(Real.log 2 / 2)) (fun σ => -Real.posLog ‖σ z‖)).rank : ℝ) := by
  obtain ⟨ε, hε, m₀, c, hc, h⟩ := analytic_small_height
  refine ⟨ε, hε, m₀, c, hc, ?_⟩
  intro K _ _ z m hz hinj hm hp hs1 hs2
  classical
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
    rw [NumberField.Embeddings.card K ℂ]
  have hσz : ∀ σ : K →+* ℂ, σ z ≠ 0 := fun σ => (map_ne_zero σ).mpr hz
  have hval : ∀ (σ : K →+* ℂ) (p : ℕ), p ∈ dyadicPrimes m → 1 + σ z ^ p ≠ 0 := by
    intro σ p hp'
    have h1 := (map_ne_zero σ).mpr (hp p hp')
    rwa [map_add, map_one, map_pow] at h1
  have hmax : ∀ σ : K →+* ℂ, 0 < max 1 ‖σ z‖ := fun σ =>
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have key := h (K →+* ℂ) (fun σ => reflect (σ z)) (heightSum z) m hm
    (fun σ => reflect_ne_zero (hσz σ)) (fun σ => norm_reflect_le_one (hσz σ))
    (by
      intro σ τ hστ h0
      have hne : σ z ≠ τ z := fun h' => hστ (hinj h')
      have h1 := norm_sub_div_le_norm_one_sub_reflect (hσz σ) (hσz τ)
      rw [h0, norm_zero] at h1
      have h2 : 0 < ‖σ z - τ z‖ / (max 1 ‖σ z‖ * max 1 ‖τ z‖) :=
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (mul_pos (hmax σ) (hmax τ))
      linarith)
    (by
      have h1 := sum_abs_log_embedding_le hz
      have h2 : ∑ σ : K →+* ℂ, -Real.log ‖reflect (σ z)‖ =
          ∑ σ : K →+* ℂ, |Real.log ‖σ z‖| :=
        Finset.sum_congr rfl fun σ _ => neg_log_norm_reflect (hσz σ)
      rw [h2]
      exact h1)
    (sum_log_reflect_interaction_ge hz hinj)
    (by rw [hcard]; exact hs1)
    (by rw [hcard]; exact hs2)
    (by
      intro σ p hp' h0
      have h1 := norm_one_add_reflect_pow (hσz σ) p
      rw [h0, norm_zero] at h1
      have h2 : 0 < ‖1 + σ z ^ p‖ / max 1 ‖σ z‖ ^ p :=
        div_pos (norm_pos_iff.mpr (hval σ p hp')) (pow_pos (hmax σ) p)
      linarith)
  have hmat : (Matrix.of fun (σ : K →+* ℂ) (p : dyadicPrimes m) =>
      Real.log ‖1 + reflect (σ z) ^ (p : ℕ)‖ - Real.log 2 / 2) =
      placeMatrix z (dyadicPrimes m) (fun (σ : K →+* ℂ) (x : K) => Real.log ‖σ x‖)
        (fun _ => -(Real.log 2 / 2)) (fun σ => -Real.posLog ‖σ z‖) := by
    ext σ p
    simp only [placeMatrix, Matrix.of_apply]
    rw [norm_one_add_reflect_pow (hσz σ), map_add, map_one, map_pow,
      Real.log_div (norm_ne_zero_iff.mpr (hval σ p p.2)) (pow_pos (hmax σ) _).ne',
      Real.log_pow, Real.posLog_eq_log_max_one (norm_nonneg _)]
    ring
  rw [← hmat]
  exact key

end EquallySpaced
end AngularRank
