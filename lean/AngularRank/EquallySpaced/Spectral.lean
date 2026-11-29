import AngularRank.EquallySpaced.RootProximity
import AngularRank.EquallySpaced.TraceRank
import AngularRank.EquallySpaced.Frobenius
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Equally spaced directions: separated samples detect rank

For about `m` points `w_i` close to the unit circle with separated directions,
the table `log |1 + w_i ^ p| - (log 2) / 2`, with `p` running over the primes
between `m / 2` and `m`, has rank at least a constant times the number of
these primes: it correlates with the table `Re (u_i ^ p)`, whose operator norm
is small by the large sieve.
-/

namespace AngularRank
namespace EquallySpaced

/-- For every constant `Q` there is `m₀` such that every `m ≥ m₀` is at least
`1200` and every `Pn` with `m ≤ log² m · Pn` satisfies `Pn ≥ 6`,
`Pn ≥ 3 (log (6 m³) + 3) ^ 6` and `Pn ≥ 3 Q`. -/
private theorem exists_threshold (Q : ℝ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    1200 ≤ m ∧ ∀ Pn : ℝ, (m : ℝ) ≤ Real.log m ^ 2 * Pn →
      6 ≤ Pn ∧ 3 * (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 6 ≤ Pn ∧ 3 * Q ≤ Pn := by
  set K : ℝ := 6 + 3 * 11 ^ 6 + 3 * |Q| with hK
  have hKpos : 0 < K := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 8)).def (c := 1 / K) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max m₁ 1200, fun m hm => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 1200 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨hm2, fun Pn hPn => ?_⟩
  have hmR : (1200 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m := by linarith
  have hlog1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hmpos]
    have := Real.exp_one_lt_three
    linarith
  have hlogpos : 0 < Real.log m := by linarith
  have h8 := hm₁ m hm1
  simp only [id, Real.norm_eq_abs] at h8
  rw [abs_of_nonneg (by positivity), abs_of_nonneg hmpos.le] at h8
  have hK8 : K * Real.log m ^ 8 ≤ m := by
    have := mul_le_mul_of_nonneg_left h8 hKpos.le
    rwa [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul] at this
  have hl2 : 0 < Real.log m ^ 2 := by positivity
  have hPn6 : K * Real.log m ^ 6 ≤ Pn := by
    have : Real.log m ^ 2 * (K * Real.log m ^ 6) ≤ Real.log m ^ 2 * Pn := by
      calc Real.log m ^ 2 * (K * Real.log m ^ 6) = K * Real.log m ^ 8 := by ring
        _ ≤ (m : ℝ) := hK8
        _ ≤ _ := hPn
    exact le_of_mul_le_mul_left this hl2
  have hl6 : 1 ≤ Real.log m ^ 6 := one_le_pow₀ hlog1
  have hlog6 : Real.log (6 * (m : ℝ) ^ 3) + 3 ≤ 11 * Real.log m := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    push_cast
    linarith
  have hlognn : 0 ≤ Real.log (6 * (m : ℝ) ^ 3) + 3 := by
    have : 0 ≤ Real.log (6 * (m : ℝ) ^ 3) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    linarith
  have hK6 : 6 ≤ K := by rw [hK]; nlinarith [abs_nonneg Q]
  have hK11 : 3 * 11 ^ 6 ≤ K := by rw [hK]; nlinarith [abs_nonneg Q]
  have hKQ : 3 * |Q| ≤ K := by rw [hK]; nlinarith [abs_nonneg Q]
  refine ⟨?_, ?_, ?_⟩
  · calc (6 : ℝ) ≤ K * 1 := by linarith
      _ ≤ K * Real.log m ^ 6 := by gcongr
      _ ≤ Pn := hPn6
  · calc 3 * (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 6 ≤ 3 * (11 * Real.log m) ^ 6 := by gcongr
      _ = 3 * 11 ^ 6 * Real.log m ^ 6 := by ring
      _ ≤ K * Real.log m ^ 6 := by gcongr
      _ ≤ Pn := hPn6
  · calc 3 * Q ≤ 3 * |Q| := by gcongr; exact le_abs_self Q
      _ ≤ K * 1 := by linarith
      _ ≤ K * Real.log m ^ 6 := by gcongr
      _ ≤ Pn := hPn6

/-- The elementary inequality behind the correlation: with `r` close to `1`
and `x ∈ [-1, 1]`, the number `(1 / 2) log ((1 + r² + 2 r x) / 2)` correlates
with `x`. -/
private theorem real_corr {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hlog : -(1 / 1000) ≤ Real.log r) (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hT : 0 < 1 + r ^ 2 + 2 * r * x) :
    x ^ 2 / 4 - 1 / 2000 ≤
      x * (Real.log (1 + r ^ 2 + 2 * r * x) / 2 - Real.log 2 / 2) := by
  have hT2 : 0 < (1 + r ^ 2 + 2 * r * x) / 2 := by positivity
  have hL : Real.log (1 + r ^ 2 + 2 * r * x) / 2 - Real.log 2 / 2 =
      Real.log ((1 + r ^ 2 + 2 * r * x) / 2) / 2 := by
    rw [Real.log_div hT.ne' (by norm_num)]; ring
  rw [hL]
  have hr' : 1 - r ≤ 1 / 1000 := by
    have := Real.log_le_sub_one_of_pos hr0
    linarith
  rcases le_or_gt 0 x with hx | hx
  · have h1x : 0 < 1 + x := by linarith
    have hge : r * (1 + x) ≤ (1 + r ^ 2 + 2 * r * x) / 2 := by nlinarith [sq_nonneg (1 - r)]
    have hlog2 : Real.log r + Real.log (1 + x) ≤ Real.log ((1 + r ^ 2 + 2 * r * x) / 2) := by
      rw [← Real.log_mul hr0.ne' h1x.ne']
      exact Real.log_le_log (by positivity) hge
    have hlog3 : x / 2 ≤ Real.log (1 + x) := by
      have h3 := Real.one_sub_inv_le_log_of_pos h1x
      have h4 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
        rw [inv_le_iff_one_le_mul₀ h1x]
        nlinarith
      linarith
    have h6 : -(1 / 1000) + x / 2 ≤ Real.log ((1 + r ^ 2 + 2 * r * x) / 2) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hx
    nlinarith
  · have hle : (1 + r ^ 2 + 2 * r * x) / 2 ≤ 1 + x + (1 - r) ^ 2 / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (by linarith : (0 : ℝ) ≤ 1 + x)]
    have hlog2 : Real.log ((1 + r ^ 2 + 2 * r * x) / 2) ≤ x + (1 - r) ^ 2 / 2 := by
      have := Real.log_le_sub_one_of_pos hT2
      linarith
    have hδ : (1 - r) ^ 2 / 2 ≤ 1 / 2000000 := by nlinarith
    have hδ0 : 0 ≤ (1 - r) ^ 2 / 2 := by positivity
    have h7 := mul_le_mul_of_nonpos_left hlog2 hx.le
    have h8 : -((1 - r) ^ 2 / 2) ≤ x * ((1 - r) ^ 2 / 2) := by nlinarith
    nlinarith

/-- The pointwise correlation between `log |1 + w ^ p| - (log 2) / 2` and the
real part of `u ^ p`, where `u = w / |w|`. -/
private theorem complex_corr {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) {m p : ℕ} (hm : 1 ≤ m)
    (hpm : p ≤ m) (hlog : -Real.log ‖w‖ ≤ 1 / (1000 * (m : ℝ))) (hne : 1 + w ^ p ≠ 0) :
    (1 + ((w / (‖w‖ : ℂ)) ^ (2 * p)).re) / 8 - 1 / 2000 ≤
      (Real.log ‖1 + w ^ p‖ - Real.log 2 / 2) * ((w / (‖w‖ : ℂ)) ^ p).re := by
  have hρ0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hρne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = (w / (‖w‖ : ℂ)) ^ p := ⟨_, rfl⟩
  have hvnorm : ‖v‖ = 1 := by
    rw [hv, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hρ0.ne',
      one_pow]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖w‖ ^ p := ⟨_, rfl⟩
  have hwp : w ^ p = (r : ℂ) * v := by
    rw [hv, hr, div_pow]; push_cast; field_simp
  have hr0 : 0 < r := by rw [hr]; exact pow_pos hρ0 p
  have hr1 : r ≤ 1 := by rw [hr]; exact pow_le_one₀ hρ0.le hw1
  have hlogr : -(1 / 1000) ≤ Real.log r := by
    rw [hr, Real.log_pow]
    have h1 : -(1 / (1000 * (m : ℝ))) ≤ Real.log ‖w‖ := by linarith
    have hlogρ : Real.log ‖w‖ ≤ 0 := Real.log_nonpos hρ0.le hw1
    have hpm' : (p : ℝ) ≤ m := by exact_mod_cast hpm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc -(1 / 1000) = (m : ℝ) * -(1 / (1000 * (m : ℝ))) := by field_simp
      _ ≤ m * Real.log ‖w‖ := by gcongr
      _ ≤ p * Real.log ‖w‖ := by nlinarith
  have hre2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h := Complex.sq_norm v
    rw [hvnorm, Complex.normSq_apply] at h
    nlinarith
  have hx1 : -1 ≤ v.re := by nlinarith [sq_nonneg v.im]
  have hx2 : v.re ≤ 1 := by nlinarith [sq_nonneg v.im]
  have hnormsq : ‖1 + w ^ p‖ ^ 2 = 1 + r ^ 2 + 2 * r * v.re := by
    rw [hwp, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
      zero_add, add_zero]
    nlinarith
  have hpos : 0 < ‖1 + w ^ p‖ := norm_pos_iff.mpr hne
  have hT : 0 < 1 + r ^ 2 + 2 * r * v.re := by rw [← hnormsq]; positivity
  have hlogeq : Real.log ‖1 + w ^ p‖ = Real.log (1 + r ^ 2 + 2 * r * v.re) / 2 := by
    rw [← hnormsq, Real.log_pow]; push_cast; ring
  have hv2 : ((w / (‖w‖ : ℂ)) ^ (2 * p)).re = 2 * v.re ^ 2 - 1 := by
    rw [mul_comm, pow_mul, ← hv, sq, Complex.mul_re]; nlinarith
  have h := real_corr hr0 hr1 hlogr hx1 hx2 hT
  rw [hv2, hlogeq, ← hv]
  linarith

/-- Two consequences of the large sieve for separated points of the unit
circle: the table `Re (u_i ^ p)` has small operator norm, and the sums of the
`u_i ^ (2 p)` are small on average. -/
private theorem sieve_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Type) [Fintype κ] (u : κ → ℂ) (m : ℕ) (P : Finset ℕ), 1 ≤ m →
      (∀ i, ‖u i‖ = 1) → (∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) ≤ ‖u i - u j‖) →
      (Fintype.card κ : ℝ) ≤ m → (∀ p ∈ P, p ≤ m) →
      (∀ b : P → ℝ, ∑ i, (∑ p : P, (u i ^ (p : ℕ)).re * b p) ^ 2 ≤
        6 * C * m * ∑ p, b p ^ 2) ∧
      (∑ i, ‖∑ p ∈ P, u i ^ (2 * p)‖) ^ 2 ≤ 5 * C * m * Fintype.card κ * P.card := by
  obtain ⟨C, hC, hLS⟩ := large_sieve
  refine ⟨C, hC, fun κ _ u m P hm hu hsep hcard hP => ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hδ : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  constructor
  · intro b
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ → ℂ, b' = fun j => if h : j ∈ P then ((b ⟨j, h⟩ : ℝ) : ℂ) else 0 :=
      ⟨_, rfl⟩
    have hb'p : ∀ p : P, b' p = ((b p : ℝ) : ℂ) := by
      intro p
      rw [hb']
      simp [p.2]
    have h := hLS κ u (1 / (2 * (m : ℝ))) P m b' hu hδ hsep (by omega) hP
    have hfac : (m : ℝ) + 1 / ((m : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) + (Fintype.card κ : ℝ) / m ≤
        6 * m := by
      have h1 : 1 / ((m : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) = 4 * m := by field_simp; ring
      have h2 : (Fintype.card κ : ℝ) / m ≤ 1 := by rw [div_le_one hmpos]; exact hcard
      rw [h1]; linarith
    have hsum : ∑ j ∈ P, ‖b' j‖ ^ 2 = ∑ p : P, b p ^ 2 := by
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hb'p p, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hinner : ∀ i, (∑ p : P, (u i ^ (p : ℕ)).re * b p) ^ 2 ≤
        ‖∑ j ∈ P, b' j * u i ^ j‖ ^ 2 := by
      intro i
      have : ∑ p : P, (u i ^ (p : ℕ)).re * b p = (∑ j ∈ P, b' j * u i ^ j).re := by
        rw [← Finset.sum_coe_sort P, Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hb'p p, Complex.re_ofReal_mul, mul_comm]
      rw [this, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    calc ∑ i, (∑ p : P, (u i ^ (p : ℕ)).re * b p) ^ 2
        ≤ ∑ i, ‖∑ j ∈ P, b' j * u i ^ j‖ ^ 2 := Finset.sum_le_sum fun i _ => hinner i
      _ ≤ C * ((m : ℝ) + 1 / ((m : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) + (Fintype.card κ : ℝ) / m) *
            ∑ j ∈ P, ‖b' j‖ ^ 2 := h
      _ ≤ C * (6 * m) * ∑ j ∈ P, ‖b' j‖ ^ 2 := by gcongr
      _ = 6 * C * m * ∑ p : P, b p ^ 2 := by rw [hsum]; ring
  · have hinj : Function.Injective fun p : ℕ => 2 * p := fun a b hab => by
      simpa using hab
    have h := hLS κ u (1 / (2 * (m : ℝ))) (P.image fun p => 2 * p) (2 * m) (fun _ => 1) hu hδ hsep
      (by omega) (by
        intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        have := hP p hp
        omega)
    have himg : ∀ i, ∑ j ∈ P.image (fun p => 2 * p), (1 : ℂ) * u i ^ j =
        ∑ p ∈ P, u i ^ (2 * p) := by
      intro i
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      simp
    have hcardimg : (P.image fun p => 2 * p).card = P.card :=
      Finset.card_image_of_injective _ hinj
    simp only [himg, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcardimg] at h
    have hfac : ((2 * m : ℕ) : ℝ) + 1 / (((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) +
        (Fintype.card κ : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 5 * m := by
      push_cast
      have h1 : 1 / ((2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) ^ 2) = 2 * m := by field_simp
      have h2 : (Fintype.card κ : ℝ) / (2 * m) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [h1]; linarith
    calc (∑ i, ‖∑ p ∈ P, u i ^ (2 * p)‖) ^ 2
        ≤ ((Finset.univ : Finset κ).card : ℝ) * ∑ i, ‖∑ p ∈ P, u i ^ (2 * p)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ Fintype.card κ * (C * (5 * m) * P.card) := by
          rw [Finset.card_univ]
          gcongr
          exact h.trans (by gcongr)
      _ = 5 * C * m * Fintype.card κ * P.card := by ring

/-- On a rectangle of points and exponents without extremely negative
entries, the number of exponents is at most a constant times the rank of the
table `log |1 + w_i ^ p| - (log 2) / 2`. -/
private theorem rectangle_rank :
    ∃ K : ℝ, 0 < K ∧ ∃ Q : ℝ, ∀ (κ : Type) [Fintype κ] (w : κ → ℂ) (m : ℕ) (P : Finset ℕ),
      1 ≤ m → (∀ i, w i ≠ 0) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i, -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))) →
      (∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) ≤ ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖) →
      (Fintype.card κ : ℝ) ≤ m → (m : ℝ) ≤ 1200 * Fintype.card κ →
      (∀ p ∈ P, 1 ≤ p ∧ p ≤ m) →
      (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 6 ≤ P.card →
      (∀ i, ∀ p ∈ P, 1 / (4 * (m : ℝ) ^ 3) ≤ ‖1 + w i ^ p‖) →
      Q ≤ P.card →
      (P.card : ℝ) ≤ K * ((Matrix.of fun (i : κ) (p : P) =>
          Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) := by
  obtain ⟨C, hC, hS⟩ := sieve_bounds
  obtain ⟨CF, hCF, hF⟩ := frobenius_bound
  refine ⟨720000 * C * CF, by positivity, 384000 * C, ?_⟩
  intro κ _ w m P hm hw0 hw1 hlog hsep hcard1 hcard2 hP hPlog hcut hQ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hunorm : ∀ i, ‖w i / (‖w i‖ : ℂ)‖ = 1 := by
    intro i
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_pos_iff.mpr (hw0 i)).ne']
  obtain ⟨hA, hB⟩ := hS κ (fun i => w i / (‖w i‖ : ℂ)) m P hm hunorm hsep hcard1
    (fun p hp => (hP p hp).2)
  obtain ⟨L, hL⟩ : ∃ L : Matrix κ P ℝ, L = Matrix.of fun (i : κ) (p : P) =>
      Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix κ P ℝ, W = Matrix.of fun (i : κ) (p : P) =>
      ((w i / (‖w i‖ : ℂ)) ^ (p : ℕ)).re := ⟨_, rfl⟩
  rw [← hL]
  have hrank := sq_inner_le_rank_mul L W (6 * C * m) (by positivity) (fun b => by
    simpa [hW] using hA b)
  have hFrob : ∑ i, ∑ p : P, L i p ^ 2 ≤ CF * Fintype.card κ * P.card := by
    have h := hF κ w m P hm hw0 hw1 hlog hsep hcard1 hcard2 hP hPlog hcut
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort P]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hL, Matrix.of_apply]
  have hSpos : (0 : ℝ) < Fintype.card κ := by linarith
  have hPpos : (0 : ℝ) < P.card := by linarith
  have hcorr : (Fintype.card κ : ℝ) * P.card / 10 ≤ ∑ i, ∑ p : P, L i p * W i p := by
    have hpt : ∀ i, ∀ p : P,
        (1 + ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re) / 8 - 1 / 2000 ≤ L i p * W i p := by
      intro i p
      have hne : 1 + w i ^ (p : ℕ) ≠ 0 := by
        intro h0
        have h1 := hcut i p p.2
        rw [h0, norm_zero] at h1
        have : (0 : ℝ) < 1 / (4 * (m : ℝ) ^ 3) := by positivity
        linarith
      have := complex_corr (hw0 i) (hw1 i) hm (hP p p.2).2 (hlog i) hne
      rw [hL, hW, Matrix.of_apply, Matrix.of_apply]
      exact this
    have hT : (∑ i, ‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖) ≤
        (Fintype.card κ : ℝ) * P.card / 8 := by
      have h1 : (∑ i, ‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖) ^ 2 ≤
          ((Fintype.card κ : ℝ) * P.card / 8) ^ 2 := by
        calc (∑ i, ‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖) ^ 2
            ≤ 5 * C * m * Fintype.card κ * P.card := hB
          _ ≤ 5 * C * (1200 * Fintype.card κ) * Fintype.card κ * P.card := by gcongr
          _ = (Fintype.card κ : ℝ) ^ 2 * P.card * (384000 * C) / 64 := by ring
          _ ≤ (Fintype.card κ : ℝ) ^ 2 * P.card * P.card / 64 := by gcongr
          _ = ((Fintype.card κ : ℝ) * P.card / 8) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have hre : -((Fintype.card κ : ℝ) * P.card / 8) ≤
        ∑ i, ∑ p : P, ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re := by
      have h2 : ∀ i, -‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖ ≤
          ∑ p : P, ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re := by
        intro i
        have h3 : ∑ p : P, ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re =
            (∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)).re := by
          rw [← Finset.sum_coe_sort P, Complex.re_sum]
        rw [h3]
        have := Complex.abs_re_le_norm (∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p))
        linarith [neg_abs_le (∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)).re]
      calc -((Fintype.card κ : ℝ) * P.card / 8)
          ≤ -∑ i, ‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖ := by linarith
        _ = ∑ i, -‖∑ p ∈ P, (w i / (‖w i‖ : ℂ)) ^ (2 * p)‖ := by
            rw [Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h2 i
    calc (Fintype.card κ : ℝ) * P.card / 10
        ≤ (Fintype.card κ : ℝ) * P.card * (1 / 8 - 1 / 2000) +
            (-((Fintype.card κ : ℝ) * P.card / 8)) / 8 := by nlinarith [mul_pos hSpos hPpos]
      _ ≤ (Fintype.card κ : ℝ) * P.card * (1 / 8 - 1 / 2000) +
            (∑ i, ∑ p : P, ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re) / 8 := by gcongr
      _ = ∑ i, ∑ p : P,
            ((1 + ((w i / (‖w i‖ : ℂ)) ^ (2 * (p : ℕ))).re) / 8 - 1 / 2000) := by
          simp only [add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_div]
          ring
      _ ≤ ∑ i, ∑ p : P, L i p * W i p :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hpt i p
  have hsq : ((Fintype.card κ : ℝ) * P.card / 10) ^ 2 ≤
      (L.rank : ℝ) * (6 * C * m) * (CF * Fintype.card κ * P.card) := by
    calc ((Fintype.card κ : ℝ) * P.card / 10) ^ 2
        ≤ (∑ i, ∑ p : P, L i p * W i p) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcorr 2
      _ ≤ (L.rank : ℝ) * (6 * C * m) * ∑ i, ∑ p : P, L i p ^ 2 := hrank
      _ ≤ (L.rank : ℝ) * (6 * C * m) * (CF * Fintype.card κ * P.card) := by gcongr
  have hsq2 : (L.rank : ℝ) * (6 * C * m) * (CF * Fintype.card κ * P.card) ≤
      (L.rank : ℝ) * (6 * C * (1200 * Fintype.card κ)) * (CF * Fintype.card κ * P.card) := by
    gcongr
  by_contra hlt
  rw [not_le] at hlt
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) * P.card) := by positivity
  have := mul_lt_mul_of_pos_left hlt hpos
  nlinarith

/-- A combinatorial selection: if at most one row is bad and every other row
has at most one marked column, then after discarding a bounded proportion of
rows and columns no mark remains. -/
private theorem select_rectangle {ι : Type} [Fintype ι] (P₀ : Finset ℕ) (bad : ι → Prop)
    (marked : ι → ℕ → Prop) (m : ℕ) (hbad : ∀ i j, bad i → bad j → i = j)
    (hmark : ∀ i, ¬bad i → ∀ p ∈ P₀, ∀ q ∈ P₀, marked i p → marked i q → p = q) :
    ∃ (I' : Finset ι) (P' : Finset ℕ), P' ⊆ P₀ ∧ P₀.card ≤ 2 * P'.card + 1 ∧ I'.card ≤ m ∧
      min (Fintype.card ι) m ≤ 2 * I'.card + 1 ∧ ∀ i ∈ I', ∀ p ∈ P', ¬marked i p := by
  classical
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := min (Fintype.card ι) m) (by rw [Finset.card_univ]; exact min_le_left _ _)
  obtain ⟨I₁, hI₁def⟩ : ∃ I₁ : Finset ι, I₁ = I₀.filter fun i => ¬bad i := ⟨_, rfl⟩
  have hI₁ : I₀.card ≤ I₁.card + 1 := by
    have h1 : (I₀.filter bad).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      hbad a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have h2 := Finset.card_filter_add_card_filter_not (s := I₀) bad
    rw [hI₁def]
    omega
  have hI₁m : I₁.card ≤ m := by
    calc I₁.card ≤ I₀.card := by rw [hI₁def]; exact Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ m := by rw [hI₀]; exact min_le_right _ _
  obtain ⟨A, hAP₀, hAcard⟩ := Finset.exists_subset_card_eq (s := P₀) (n := P₀.card / 2)
    (Nat.div_le_self _ _)
  have hBcard : (P₀ \ A).card = P₀.card - P₀.card / 2 := by
    rw [Finset.card_sdiff_of_subset hAP₀, hAcard]
  obtain ⟨RA, hRA⟩ : ∃ RA : Finset ι, RA = I₁.filter fun i => ∃ p ∈ A, marked i p := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ RB : Finset ι, RB = I₁.filter fun i => ∃ p ∈ P₀ \ A, marked i p :=
    ⟨_, rfl⟩
  have hRAsub : RA ⊆ I₁ := by rw [hRA]; exact Finset.filter_subset _ _
  have hRBsub : RB ⊆ I₁ := by rw [hRB]; exact Finset.filter_subset _ _
  have hdisj : Disjoint RA RB := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [hRA] at hiA
    rw [hRB] at hiB
    obtain ⟨hi1, p, hpA, hp⟩ := Finset.mem_filter.mp hiA
    obtain ⟨-, q, hqB, hq⟩ := Finset.mem_filter.mp hiB
    have hnb : ¬bad i := by
      rw [hI₁def] at hi1
      exact (Finset.mem_filter.mp hi1).2
    have hpq := hmark i hnb p (hAP₀ hpA) q (Finset.sdiff_subset hqB) hp hq
    subst hpq
    exact (Finset.mem_sdiff.mp hqB).2 hpA
  have hsum : RA.card + RB.card ≤ I₁.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hRAsub hRBsub)
  rcases le_total RA.card RB.card with h | h
  · refine ⟨I₁ \ RA, A, hAP₀, by omega, ?_, ?_, ?_⟩
    · exact (Finset.card_le_card Finset.sdiff_subset).trans hI₁m
    · have : (I₁ \ RA).card = I₁.card - RA.card := Finset.card_sdiff_of_subset hRAsub
      omega
    · intro i hi p hp hmk
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
      apply hi2
      rw [hRA]
      exact Finset.mem_filter.mpr ⟨hi1, p, hp, hmk⟩
  · refine ⟨I₁ \ RB, P₀ \ A, Finset.sdiff_subset, by omega, ?_, ?_, ?_⟩
    · exact (Finset.card_le_card Finset.sdiff_subset).trans hI₁m
    · have : (I₁ \ RB).card = I₁.card - RB.card := Finset.card_sdiff_of_subset hRBsub
      omega
    · intro i hi p hp hmk
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
      apply hi2
      rw [hRB]
      exact Finset.mem_filter.mpr ⟨hi1, p, hp, hmk⟩

/-- The distance from a nonzero point of the closed unit disk to its radial
projection on the unit circle. -/
private theorem norm_div_norm_sub_self {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ‖w / (‖w‖ : ℂ) - w‖ = 1 - ‖w‖ := by
  have hρ : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hρne : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h : w / (‖w‖ : ℂ) - w = (w / (‖w‖ : ℂ)) * ((1 - ‖w‖ : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [h, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_norm, div_self hρ.ne', one_mul, abs_of_nonneg (by linarith)]

/-- **Separated samples detect rank.** There are `c > 0` and `m₀` such that,
for `m ≥ m₀` and at least `m / 400` nonzero points `w_i` of the closed unit
disk with `-log |w_i| ≤ 1 / (1000 m)` whose directions `w_i / |w_i|` are
pairwise more than `1 / (2 m)` apart, the matrix
`log |1 + w_i ^ p| - (log 2) / 2`, with `p` running over the primes between
`m / 2` and `m`, has rank at least `c` times the number of these primes,
provided that no `1 + w_i ^ p` vanishes and that there are at least
`m / log² m` such primes. -/
theorem separated_samples_rank :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ (ι : Type) [Fintype ι] (w : ι → ℂ) (m : ℕ), m₀ ≤ m →
      (∀ i, w i ≠ 0) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i, -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))) →
      (∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) < ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖) →
      (m : ℝ) ≤ 400 * Fintype.card ι →
      (∀ i, ∀ p ∈ dyadicPrimes m, 1 + w i ^ p ≠ 0) →
      (m : ℝ) ≤ Real.log m ^ 2 * (dyadicPrimes m).card →
      c * ((dyadicPrimes m).card : ℝ) ≤
        ((Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
          Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) := by
  obtain ⟨K, hK, Q, hcore⟩ := rectangle_rank
  obtain ⟨m₀, hm₀⟩ := exists_threshold Q
  refine ⟨1 / (3 * K), by positivity, m₀, ?_⟩
  intro ι _ w m hm hw0 hw1 hlog hsep hcard hne hprimes
  obtain ⟨hm1200, hthr⟩ := hm₀ m hm
  obtain ⟨hPn6, hPnlog, hPnQ⟩ := hthr _ hprimes
  have hmR : (1200 : ℝ) ≤ m := by exact_mod_cast hm1200
  have hmpos : (0 : ℝ) < m := by linarith
  -- at most one point is very close to `-1`
  have hbad : ∀ i j, ‖1 + w i‖ < 1 / (2 * (m : ℝ) ^ 2) → ‖1 + w j‖ < 1 / (2 * (m : ℝ) ^ 2) →
      i = j := by
    intro i j hi hj
    by_contra hij
    have h1 := hsep i j hij
    have h2 : ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖ ≤
        ‖w i / (‖w i‖ : ℂ) - w i‖ + (‖1 + w i‖ + ‖1 + w j‖) + ‖w j / (‖w j‖ : ℂ) - w j‖ := by
      have e : w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ) =
          (w i / (‖w i‖ : ℂ) - w i) + ((1 + w i) - (1 + w j)) - (w j / (‖w j‖ : ℂ) - w j) := by
        ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)
    rw [norm_div_norm_sub_self (hw0 i) (hw1 i), norm_div_norm_sub_self (hw0 j) (hw1 j)] at h2
    have h3 : ∀ k, 1 - ‖w k‖ ≤ 1 / (1000 * (m : ℝ)) := by
      intro k
      have := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (hw0 k))
      linarith [hlog k]
    have h4 : 1 / (1000 * (m : ℝ)) + (1 / (2 * (m : ℝ) ^ 2) + 1 / (2 * (m : ℝ) ^ 2)) +
        1 / (1000 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
      rw [← sub_nonneg]
      have e : 1 / (2 * (m : ℝ)) - (1 / (1000 * (m : ℝ)) +
          (1 / (2 * (m : ℝ) ^ 2) + 1 / (2 * (m : ℝ) ^ 2)) + 1 / (1000 * (m : ℝ))) =
          (249 * (m : ℝ) - 500) / (500 * (m : ℝ) ^ 2) := by
        field_simp; ring
      rw [e]
      apply div_nonneg <;> nlinarith
    linarith [h3 i, h3 j]
  -- away from that point, at most one exponent gives a value very close to `-1`
  have hmark : ∀ i, ¬‖1 + w i‖ < 1 / (2 * (m : ℝ) ^ 2) → ∀ p ∈ dyadicPrimes m,
      ∀ q ∈ dyadicPrimes m, ‖1 + w i ^ p‖ < 1 / (4 * (m : ℝ) ^ 3) →
      ‖1 + w i ^ q‖ < 1 / (4 * (m : ℝ) ^ 3) → p = q := by
    intro i hi p hp q hq hmp hmq
    by_contra hpq
    obtain ⟨hpm, hpp, -⟩ := mem_dyadicPrimes.mp hp
    obtain ⟨hqm, hqp, -⟩ := mem_dyadicPrimes.mp hq
    have hpo : Odd p := hpp.odd_of_ne_two (ne_two_of_mem_dyadicPrimes (by omega) hp)
    have hqo : Odd q := hqp.odd_of_ne_two (ne_two_of_mem_dyadicPrimes (by omega) hq)
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hpq
    have h := norm_one_add_lt_of_pow (hw1 i) hpm hqm hpo hqo hcop hmp hmq
    apply hi
    calc ‖1 + w i‖ < 2 * (m : ℝ) * (1 / (4 * (m : ℝ) ^ 3)) := h
      _ = 1 / (2 * (m : ℝ) ^ 2) := by field_simp; ring
  obtain ⟨I', P', hP', hP'card, hI'm, hI'card, hnomark⟩ :=
    select_rectangle (dyadicPrimes m) (fun i => ‖1 + w i‖ < 1 / (2 * (m : ℝ) ^ 2))
      (fun i p => ‖1 + w i ^ p‖ < 1 / (4 * (m : ℝ) ^ 3)) m hbad hmark
  have hP'R : ((dyadicPrimes m).card : ℝ) ≤ 2 * (P'.card : ℝ) + 1 := by exact_mod_cast hP'card
  have hI'R : (m : ℝ) / 400 ≤ 2 * (I'.card : ℝ) + 1 := by
    have h1 : ((min (Fintype.card ι) m : ℕ) : ℝ) ≤ 2 * (I'.card : ℝ) + 1 := by
      exact_mod_cast hI'card
    rcases le_total (Fintype.card ι) m with h | h
    · rw [min_eq_left h] at h1
      linarith
    · rw [min_eq_right h] at h1
      linarith
  have hcoreapp := hcore I' (fun i => w i) m P' (by omega) (fun i => hw0 i) (fun i => hw1 i)
    (fun i => hlog i) (fun i j hij => (hsep i j fun h => hij (Subtype.ext h)).le)
    (by rw [Fintype.card_coe]; exact_mod_cast hI'm)
    (by rw [Fintype.card_coe]; linarith)
    (fun p hp => by
      obtain ⟨hpm, hpp, -⟩ := mem_dyadicPrimes.mp (hP' hp)
      exact ⟨hpp.one_lt.le, hpm.le⟩)
    (by linarith)
    (fun i p hp => not_lt.mp (hnomark i i.2 p hp))
    (by linarith)
  have hsub : (Matrix.of fun (i : I') (p : P') =>
      Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2) =
      (Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
        Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).submatrix (fun i => i.1)
        (fun p => ⟨p.1, hP' p.2⟩) := by
    ext i p
    rfl
  have hrank_le := Matrix.rank_submatrix_le
    (Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
      Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2)
    (fun i : I' => i.1) (fun p : P' => (⟨p.1, hP' p.2⟩ : dyadicPrimes m))
  rw [← hsub] at hrank_le
  have hrank_leR : ((Matrix.of fun (i : I') (p : P') =>
      Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) ≤
      ((Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
        Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) := by
    exact_mod_cast hrank_le
  have hfinal : ((dyadicPrimes m).card : ℝ) ≤ 3 * K *
      ((Matrix.of fun (i : ι) (p : dyadicPrimes m) =>
        Real.log ‖1 + w i ^ (p : ℕ)‖ - Real.log 2 / 2).rank : ℝ) := by
    have h1 : ((dyadicPrimes m).card : ℝ) ≤ 3 * (P'.card : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left hrank_leR hK.le
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hfinal

end EquallySpaced
end AngularRank
