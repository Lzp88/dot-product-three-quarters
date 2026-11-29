import AngularRank.EquallySpaced.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Chebyshev

/-!
# Equally spaced directions: a separated set of conjugates

Let `w_i` be nonzero points of the closed unit disk with
`1 - w_i conj(w_j) ≠ 0` for `i ≠ j`. If their pairwise interaction
`Σ_{i ≠ j} log |1 - w_i conj(w_j)|` is not too negative and they are mostly
close to the unit circle, then they contain about `m` points that are close to
the circle and whose directions are `1 / (2m)`-separated. The proof compares
the Poisson kernel with the logarithmic kernel through their power series.
-/

open scoped ComplexConjugate

namespace AngularRank
namespace EquallySpaced

/-! ### Elementary inequalities for the exponential -/

/-- `1 - e^{-x} ≥ x / 2` for `0 ≤ x ≤ 1`. -/
theorem half_le_one_sub_exp_neg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  linarith

/-- `n e^{-n / c} ≤ c` for `c > 0`. -/
theorem nat_mul_exp_neg_pow_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (n : ℝ) * Real.exp (-(1 / c)) ^ n ≤ c := by
  rw [← Real.exp_nat_mul]
  set y : ℝ := n * (1 / c) with hy
  have h1 : (n : ℝ) * -(1 / c) = -y := by rw [hy]; ring
  rw [h1]
  have h2 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h4 : y * Real.exp (-y) ≤ 1 := by
    calc y * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := h3
  have h5 : (n : ℝ) = c * y := by rw [hy]; field_simp
  rw [h5]
  calc c * y * Real.exp (-y) = c * (y * Real.exp (-y)) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left h4 hc.le
    _ = c := mul_one c

/-! ### The Poisson kernel and two power series -/

/-- The Poisson kernel `(1 - |x|²) / |1 - x|²` of the unit disk at the boundary point `1`. -/
noncomputable def poissonKer (x : ℂ) : ℝ := (1 - ‖x‖ ^ 2) / ‖1 - x‖ ^ 2

theorem norm_one_sub_sq (x : ℂ) : ‖1 - x‖ ^ 2 = 1 - 2 * x.re + ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  ring

theorem poissonKer_nonneg {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 ≤ poissonKer x := by
  unfold poissonKer
  have h : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  exact div_nonneg (by linarith) (by positivity)

theorem one_sub_ne_zero_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) : (1 : ℂ) - x ≠ 0 := by
  intro h
  have h1 : x = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hx
  exact lt_irrefl _ hx

theorem norm_mul_conj_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * conj b‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_one₀ ha (norm_nonneg _) hb

theorem norm_ofReal_mul_le {s : ℝ} (hs0 : 0 ≤ s) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(s : ℂ) * u‖ ≤ s := by
  rw [norm_mul, Complex.norm_of_nonneg hs0]
  exact mul_le_of_le_one_right hs0 hu

/-- The real part of the logarithmic series: for `|x| < 1`,
`-log |1 - x| = Σ_{n ≥ 1} Re(x^n) / n`. -/
theorem hasSum_re_pow_div {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (x ^ n / n).re) (-Real.log ‖1 - x‖) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hx)
  rwa [Complex.neg_re, Complex.log_re] at h

/-- The real part of the geometric series, expressed through the Poisson kernel. -/
theorem hasSum_re_pow {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (x ^ n).re) ((1 + poissonKer x) / 2) := by
  have h := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hx)
  have hne : ‖1 - x‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_ne_zero_of_norm_lt_one hx)
  have h2 := norm_one_sub_sq x
  convert h using 1
  rw [Complex.inv_re, ← Complex.sq_norm, poissonKer]
  simp only [Complex.sub_re, Complex.one_re]
  field_simp
  linarith

/-- The power sums `Σ_{i,j} Re((w_i conj(w_j))^k) = |Σ_i w_i^k|²`. -/
theorem sum_sum_re_pow_eq {ι : Type} [Fintype ι] (w : ι → ℂ) (k : ℕ) :
    ∑ i, ∑ j, ((w i * conj (w j)) ^ k).re = Complex.normSq (∑ i, w i ^ k) := by
  rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, map_pow]

theorem hasSum_logKernel {ι : Type} [Fintype ι] (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun n : ℕ => s ^ n / n * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re)
      (∑ i, ∑ j, -Real.log ‖1 - (s : ℂ) * (w i * conj (w j))‖) := by
  have key : ∀ i j, HasSum (fun n : ℕ => s ^ n / n * ((w i * conj (w j)) ^ n).re)
      (-Real.log ‖1 - (s : ℂ) * (w i * conj (w j))‖) := by
    intro i j
    have hx : ‖(s : ℂ) * (w i * conj (w j))‖ < 1 :=
      lt_of_le_of_lt (norm_ofReal_mul_le hs0 (norm_mul_conj_le (hw i) (hw j))) hs1
    convert hasSum_re_pow_div hx using 2 with n
    rw [mul_pow (s : ℂ), ← Complex.ofReal_pow, mul_div_right_comm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.re_ofReal_mul]
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => key i j
  simpa only [Finset.mul_sum] using h

theorem hasSum_poissonKernel {ι : Type} [Fintype ι] (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => t ^ n * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re)
      (∑ i, ∑ j, (1 + poissonKer ((t : ℂ) * (w i * conj (w j)))) / 2) := by
  have key : ∀ i j, HasSum (fun n : ℕ => t ^ n * ((w i * conj (w j)) ^ n).re)
      ((1 + poissonKer ((t : ℂ) * (w i * conj (w j)))) / 2) := by
    intro i j
    have hx : ‖(t : ℂ) * (w i * conj (w j))‖ < 1 :=
      lt_of_le_of_lt (norm_ofReal_mul_le ht0 (norm_mul_conj_le (hw i) (hw j))) ht1
    convert hasSum_re_pow hx using 2 with n
    rw [mul_pow (t : ℂ), ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => key i j
  simpa only [Finset.mul_sum] using h

/-- Comparison of the Poisson sum at radius `s²` with the logarithmic sum at radius `s`. -/
theorem sum_poissonKer_le {ι : Type} [Fintype ι] (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) {s M : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hM : ∀ n : ℕ, (n : ℝ) * s ^ n ≤ M) :
    ∑ i, ∑ j, poissonKer (((s * s : ℝ) : ℂ) * (w i * conj (w j))) ≤
      (Fintype.card ι : ℝ) ^ 2 +
        2 * M * ∑ i, ∑ j, -Real.log ‖1 - (s : ℂ) * (w i * conj (w j))‖ := by
  have ha0 : ∀ n : ℕ, 0 ≤ ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re := fun n => by
    rw [sum_sum_re_pow_eq]; exact Complex.normSq_nonneg _
  have hQ := hasSum_logKernel w hw hs0.le hs1
  have hP := hasSum_poissonKernel w hw (mul_nonneg hs0.le hs0.le)
    (by nlinarith : s * s < 1)
  have hcmp : ∀ n : ℕ, (s * s) ^ n * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re ≤
      (if n = 0 then (Fintype.card ι : ℝ) ^ 2 else 0) +
        M * (s ^ n / n * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sq]
    · rw [if_neg hn.ne', zero_add]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : s ^ n ≤ M / n := by
        rw [le_div_iff₀ hn']; linarith [hM n]
      have h2 : (s * s) ^ n ≤ M * (s ^ n / n) := by
        rw [mul_pow]
        calc s ^ n * s ^ n ≤ M / n * s ^ n :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hs0.le n)
          _ = M * (s ^ n / n) := by ring
      calc (s * s) ^ n * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re
          ≤ M * (s ^ n / n) * ∑ i, ∑ j, ((w i * conj (w j)) ^ n).re :=
            mul_le_mul_of_nonneg_right h2 (ha0 n)
        _ = _ := by ring
  have hR := (hasSum_ite_eq (0 : ℕ) ((Fintype.card ι : ℝ) ^ 2)).add (hQ.mul_left M)
  have hle := hasSum_le hcmp hP hR
  have hsum : ∑ i, ∑ j, (1 + poissonKer (((s * s : ℝ) : ℂ) * (w i * conj (w j)))) / 2 =
      ((Fintype.card ι : ℝ) ^ 2 +
        ∑ i, ∑ j, poissonKer (((s * s : ℝ) : ℂ) * (w i * conj (w j)))) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sq]
  rw [hsum] at hle
  linarith

/-! ### Comparing the logarithmic kernel at radius `s` and at radius `1` -/

theorem neg_log_norm_one_sub_le_of_ne {u : ℂ} (hu : ‖u‖ ≤ 1) (hu1 : 1 - u ≠ 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    -Real.log ‖1 - (s : ℂ) * u‖ ≤ -Real.log ‖1 - u‖ - Real.log s / 2 := by
  have h : s * ‖1 - u‖ ^ 2 ≤ ‖1 - (s : ℂ) * u‖ ^ 2 := by
    rw [norm_one_sub_sq, norm_one_sub_sq, norm_mul, Complex.norm_of_nonneg hs0.le,
      Complex.re_ofReal_mul]
    have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have h2 : 0 ≤ 1 - s * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) h2]
  have hpos : 0 < ‖1 - u‖ := norm_pos_iff.mpr hu1
  have h3 := Real.log_le_log (by positivity) h
  rw [Real.log_mul hs0.ne' (by positivity), Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith

theorem neg_log_norm_one_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    -Real.log ‖1 - (s : ℂ) * u‖ ≤ -Real.log (1 - s) := by
  have h : 1 - s ≤ ‖1 - (s : ℂ) * u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * u)
    have h2 := norm_ofReal_mul_le hs0 hu
    rw [norm_one] at h1
    linarith
  have h3 := Real.log_le_log (by linarith) h
  linarith

/-! ### Close pairs have a large Poisson kernel -/

theorem norm_one_sub_mul_conj_le (a : ℂ) {b : ℂ} (hb : ‖b‖ = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ‖1 - (ρ : ℂ) * (a * conj b)‖ ≤ (1 - ρ) + ‖a - b‖ := by
  have hbb : b * conj b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
  have h : 1 - (ρ : ℂ) * (a * conj b) = ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((b - a) * conj b) := by
    push_cast
    linear_combination (-(ρ : ℂ)) * hbb
  rw [h]
  calc ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((b - a) * conj b)‖
      ≤ ‖((1 - ρ : ℝ) : ℂ)‖ + ‖(ρ : ℂ) * ((b - a) * conj b)‖ := norm_add_le _ _
    _ = (1 - ρ) + ρ * ‖b - a‖ := by
        rw [Complex.norm_of_nonneg (by linarith), norm_mul, norm_mul,
          Complex.norm_of_nonneg hρ0, Complex.norm_conj, hb, mul_one]
    _ ≤ (1 - ρ) + ‖a - b‖ := by
        rw [norm_sub_rev b a]
        nlinarith [norm_nonneg (a - b)]

theorem poissonKer_ge_of_close {a b : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : ‖a‖ ≤ 1)
    (hb1 : ‖b‖ ≤ 1) {m : ℝ} (hm : 2 ≤ m)
    (ha : -Real.log ‖a‖ ≤ 1 / (1000 * m)) (hb : -Real.log ‖b‖ ≤ 1 / (1000 * m))
    (hab : ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 1 / m) :
    m / 5 ≤ poissonKer ((Real.exp (-(1 / m)) : ℂ) * (a * conj b)) := by
  have hmpos : 0 < m := by linarith
  have hra : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hrb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  set t : ℝ := Real.exp (-(1 / m)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by
    rw [ht, Real.exp_lt_one_iff]
    have : 0 < 1 / m := by positivity
    linarith
  have hub : ‖b / (‖b‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hrb.le, div_self hrb.ne']
  set ρ : ℝ := t * ‖a‖ * ‖b‖ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρt : ρ ≤ t := by
    rw [hρ]
    calc t * ‖a‖ * ‖b‖ ≤ t * 1 * 1 := by gcongr
      _ = t := by ring
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρt ht1
  have hx : (t : ℂ) * (a * conj b) = (ρ : ℂ) * (a / (‖a‖ : ℂ) * conj (b / (‖b‖ : ℂ))) := by
    have h1 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hra.ne'
    have h2 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrb.ne'
    rw [hρ, map_div₀, Complex.conj_ofReal]
    push_cast
    field_simp
  -- the radius is close to `1`
  have hea : Real.exp (-(1 / (1000 * m))) ≤ ‖a‖ := by
    rw [← Real.exp_log hra]
    exact Real.exp_le_exp.mpr (by linarith)
  have heb : Real.exp (-(1 / (1000 * m))) ≤ ‖b‖ := by
    rw [← Real.exp_log hrb]
    exact Real.exp_le_exp.mpr (by linarith)
  have hρlow : 1 - (1 / m + 2 / (1000 * m)) ≤ ρ := by
    have h1 : Real.exp (-(1 / m)) * Real.exp (-(1 / (1000 * m))) * Real.exp (-(1 / (1000 * m)))
        ≤ ρ := by
      rw [hρ, ht]
      gcongr
    rw [← Real.exp_add, ← Real.exp_add] at h1
    have h2 := Real.add_one_le_exp (-(1 / m) + -(1 / (1000 * m)) + -(1 / (1000 * m)))
    have h3 : 2 / (1000 * m) = 1 / (1000 * m) + 1 / (1000 * m) := by ring
    linarith
  -- denominator
  have hden : ‖1 - (t : ℂ) * (a * conj b)‖ ≤ 2002 / (1000 * m) := by
    rw [hx]
    have h1 := norm_one_sub_mul_conj_le (a / (‖a‖ : ℂ)) hub hρ0 hρ1.le
    have h2 : 1 / m + 2 / (1000 * m) + 1 / m = 2002 / (1000 * m) := by
      field_simp; ring
    linarith
  have hdenpos : 0 < ‖1 - (t : ℂ) * (a * conj b)‖ := by
    apply norm_pos_iff.mpr
    apply one_sub_ne_zero_of_norm_lt_one
    exact lt_of_le_of_lt (norm_ofReal_mul_le ht0.le (norm_mul_conj_le ha1 hb1)) ht1
  -- numerator
  have hnorm : ‖(t : ℂ) * (a * conj b)‖ ≤ t :=
    norm_ofReal_mul_le ht0.le (norm_mul_conj_le ha1 hb1)
  have hnum : 1 / m ≤ 1 - ‖(t : ℂ) * (a * conj b)‖ ^ 2 := by
    have h1 : ‖(t : ℂ) * (a * conj b)‖ ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : t ^ 2 = Real.exp (-(2 / m)) := by
      rw [ht, sq, ← Real.exp_add]; congr 1; ring
    have h3 := half_le_one_sub_exp_neg (x := 2 / m) (by positivity)
      (by rw [div_le_one hmpos]; exact hm)
    have h4 : 2 / m / 2 = 1 / m := by ring
    linarith
  unfold poissonKer
  rw [le_div_iff₀ (by positivity)]
  have h5 : ‖1 - (t : ℂ) * (a * conj b)‖ ^ 2 ≤ (2002 / (1000 * m)) ^ 2 :=
    pow_le_pow_left₀ hdenpos.le hden 2
  have h6 : m / 5 * (2002 / (1000 * m)) ^ 2 ≤ 1 / m := by
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg m, mul_pos hmpos hmpos, mul_pos (mul_pos hmpos hmpos) hmpos]
  calc m / 5 * ‖1 - (t : ℂ) * (a * conj b)‖ ^ 2 ≤ m / 5 * (2002 / (1000 * m)) ^ 2 := by gcongr
    _ ≤ 1 / m := h6
    _ ≤ _ := hnum

/-! ### Selecting a separated set -/

/-- If a nonnegative kernel `K` with total mass at most `B` is at least `c` on all pairs of
`G` at distance at most `2δ`, then `G` contains a `δ`-separated subset `I` with
`c |G|² ≤ B |I|`. -/
theorem exists_separated_of_kernel {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (K : ι → ι → ℝ) (G : Finset ι) {δ c B : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hK : ∀ i j, 0 ≤ K i j)
    (hclose : ∀ i ∈ G, ∀ j ∈ G, ‖v i - v j‖ ≤ 2 * δ → c ≤ K i j)
    (hsum : ∑ i, ∑ j, K i j ≤ B) :
    ∃ I : Finset ι, I ⊆ G ∧ c * (G.card : ℝ) ^ 2 ≤ B * I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ < ‖v i - v j‖ := by
  classical
  let S : Finset (Finset ι) :=
    G.powerset.filter fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ < ‖v i - v j‖
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I, hIS, hImax⟩ := S.exists_max_image Finset.card hS
  have hIG : I ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hIS).1
  have hIsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ < ‖v i - v j‖ := (Finset.mem_filter.mp hIS).2
  -- every point of `G` is within `δ` of a point of `I`
  have hcov : ∀ y ∈ G, ∃ x ∈ I, ‖v y - v x‖ ≤ δ := by
    intro y hy
    by_contra! hcon
    have hyI : y ∉ I := fun h => by
      have h1 := hcon y h
      rw [sub_self, norm_zero] at h1
      linarith
    have hins : insert y I ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hIG), ?_⟩
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hi' | hi' <;>
        rcases Finset.mem_insert.mp hj with hj' | hj'
      · exact absurd (hi'.trans hj'.symm) hij
      · rw [hi']; exact hcon j hj'
      · rw [hj', norm_sub_rev]; exact hcon i hi'
      · exact hIsep i hi' j hj' hij
    have h2 := hImax _ hins
    rw [Finset.card_insert_of_notMem hyI] at h2
    omega
  have hcov' : ∀ y : ι, ∃ x : ι, y ∈ G → (x ∈ I ∧ ‖v y - v x‖ ≤ δ) := by
    intro y
    by_cases hy : y ∈ G
    · obtain ⟨x, hx, hxy⟩ := hcov y hy
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨y, fun h => absurd h hy⟩
  choose f hf using hcov'
  have hmaps : (G : Set ι).MapsTo f I := fun y hy => (hf y hy).1
  have hcard : (G.card : ℝ) = ∑ x ∈ I, ((G.filter fun y => f y = x).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    rfl
  have hCS : (G.card : ℝ) ^ 2 ≤
      I.card * ∑ x ∈ I, ((G.filter fun y => f y = x).card : ℝ) ^ 2 := by
    rw [hcard]
    exact sq_sum_le_card_mul_sum_sq
  have hfib : ∀ x ∈ I, c * ((G.filter fun y => f y = x).card : ℝ) ^ 2 ≤
      ∑ y ∈ G.filter (fun y => f y = x), ∑ y', K y y' := by
    intro x _
    have h1 : ∀ y ∈ G.filter (fun y => f y = x),
        ((G.filter fun y => f y = x).card : ℝ) * c ≤ ∑ y', K y y' := by
      intro y hy
      obtain ⟨hyG, hyx⟩ := Finset.mem_filter.mp hy
      calc ((G.filter fun y => f y = x).card : ℝ) * c
          = ∑ _y' ∈ G.filter (fun y => f y = x), c := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y' ∈ G.filter (fun y => f y = x), K y y' := by
            refine Finset.sum_le_sum fun y' hy' => ?_
            obtain ⟨hy'G, hy'x⟩ := Finset.mem_filter.mp hy'
            refine hclose y hyG y' hy'G ?_
            have h3 := (hf y hyG).2
            have h4 := (hf y' hy'G).2
            rw [hyx] at h3
            rw [hy'x, norm_sub_rev] at h4
            calc ‖v y - v y'‖ = ‖(v y - v x) + (v x - v y')‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖v y - v x‖ + ‖v x - v y'‖ := norm_add_le _ _
              _ ≤ 2 * δ := by linarith
        _ ≤ ∑ y', K y y' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hK _ _
    calc c * ((G.filter fun y => f y = x).card : ℝ) ^ 2
        = ∑ _y ∈ G.filter (fun y => f y = x), ((G.filter fun y => f y = x).card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum h1
  have htot : ∑ x ∈ I, ∑ y ∈ G.filter (fun y => f y = x), ∑ y', K y y' =
      ∑ y ∈ G, ∑ y', K y y' :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hle : ∑ y ∈ G, ∑ y', K y y' ≤ ∑ y, ∑ y', K y y' :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => hK _ _
  have hsq : c * ∑ x ∈ I, ((G.filter fun y => f y = x).card : ℝ) ^ 2 ≤ B := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ I, c * ((G.filter fun y => f y = x).card : ℝ) ^ 2
        ≤ ∑ x ∈ I, ∑ y ∈ G.filter (fun y => f y = x), ∑ y', K y y' := Finset.sum_le_sum hfib
      _ = ∑ y ∈ G, ∑ y', K y y' := htot
      _ ≤ ∑ y, ∑ y', K y y' := hle
      _ ≤ B := hsum
  refine ⟨I, hIG, ?_, hIsep⟩
  calc c * (G.card : ℝ) ^ 2
      ≤ c * (I.card * ∑ x ∈ I, ((G.filter fun y => f y = x).card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS hc
    _ = I.card * (c * ∑ x ∈ I, ((G.filter fun y => f y = x).card : ℝ) ^ 2) := by ring
    _ ≤ I.card * B := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = B * I.card := mul_comm _ _

/-! ### The main statement -/

/-- **Separated conjugates.** There is `ε > 0` such that, for nonzero points `w_i` of the
closed unit disk (`d` of them) with `1 - w_i conj(w_j) ≠ 0` for `i ≠ j`,
`Σ_i -log |w_i| ≤ 2Λ` and `Σ_{i ≠ j} log |1 - w_i conj(w_j)| ≥ -2dΛ`, and every `m ≥ 2` with
`m Λ ≤ ε d` and `m log (2m) ≤ d`, there is a set `I` of at least `m / 400` indices such that
`-log |w_i| ≤ 1 / (1000 m)` for `i ∈ I` and the directions `w_i / |w_i|`, `i ∈ I`, are
pairwise more than `1 / (2m)` apart. -/
theorem exists_separated_conjugates :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (Λ : ℝ) (m : ℕ),
      2 ≤ m → (∀ i, w i ≠ 0) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i j, i ≠ j → 1 - w i * starRingEnd ℂ (w j) ≠ 0) →
      ∑ i, -Real.log ‖w i‖ ≤ 2 * Λ →
      -(2 * (Fintype.card ι : ℝ) * Λ) ≤
        ∑ i, ∑ j, (if i = j then 0 else Real.log ‖1 - w i * starRingEnd ℂ (w j)‖) →
      (m : ℝ) * Λ ≤ ε * Fintype.card ι →
      (m : ℝ) * Real.log (2 * m) ≤ Fintype.card ι →
      ∃ I : Finset ι, (m : ℝ) ≤ 400 * I.card ∧
        (∀ i ∈ I, -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))) ∧
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          1 / (2 * (m : ℝ)) < ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖ := by
  refine ⟨1 / 4000, by norm_num, ?_⟩
  intro ι _ _ w Λ m hm hw0 hw1 hnz hrad hdisc hs1 hs2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogpos : 0 < Real.log (2 * m) := Real.log_pos (by linarith)
  have hdpos : (0 : ℝ) < Fintype.card ι := lt_of_lt_of_le (mul_pos hmpos hlogpos) hs2
  -- the two radii `s = e^{-1/(2m)}` and `t = s² = e^{-1/m}`
  have hs_pos : 0 < Real.exp (-(1 / (2 * (m : ℝ)))) := Real.exp_pos _
  have hs_lt : Real.exp (-(1 / (2 * (m : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  have hss : Real.exp (-(1 / (2 * (m : ℝ)))) * Real.exp (-(1 / (2 * (m : ℝ)))) =
      Real.exp (-(1 / (m : ℝ))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have ht_pos : 0 < Real.exp (-(1 / (m : ℝ))) := Real.exp_pos _
  have ht_lt : Real.exp (-(1 / (m : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  -- comparison of the Poisson sum with the logarithmic sum
  have hP := sum_poissonKer_le w hw1 hs_pos hs_lt
    (fun n => nat_mul_exp_neg_pow_le (by positivity : (0 : ℝ) < 2 * m) n)
  rw [hss] at hP
  -- upper bound for the logarithmic sum
  have hQ : ∑ i, ∑ j,
      -Real.log ‖1 - (Real.exp (-(1 / (2 * (m : ℝ)))) : ℂ) * (w i * conj (w j))‖ ≤
      2 * (Fintype.card ι : ℝ) * Λ + (Fintype.card ι : ℝ) * (2 * Real.log (2 * m)) +
        (Fintype.card ι : ℝ) ^ 2 * (1 / (4 * m)) := by
    have hterm : ∀ i j,
        -Real.log ‖1 - (Real.exp (-(1 / (2 * (m : ℝ)))) : ℂ) * (w i * conj (w j))‖ ≤
        (if i = j then 2 * Real.log (2 * m) else 0) +
          -(if i = j then 0 else Real.log ‖1 - w i * conj (w j)‖) + 1 / (4 * m) := by
      intro i j
      have hu : ‖w i * conj (w j)‖ ≤ 1 := norm_mul_conj_le (hw1 i) (hw1 j)
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        have h1 := neg_log_norm_one_sub_le hu hs_pos.le hs_lt
        have h2 : 1 / (4 * (m : ℝ)) ≤ 1 - Real.exp (-(1 / (2 * (m : ℝ)))) := by
          have h := half_le_one_sub_exp_neg (x := 1 / (2 * (m : ℝ))) (by positivity)
            (by rw [div_le_one (by positivity)]; linarith)
          have h' : 1 / (2 * (m : ℝ)) / 2 = 1 / (4 * m) := by field_simp; ring
          linarith
        have h3 : -Real.log (1 - Real.exp (-(1 / (2 * (m : ℝ))))) ≤ Real.log (4 * m) := by
          have h := Real.log_le_log (by positivity) h2
          rw [one_div, Real.log_inv] at h
          linarith
        have h4 : Real.log (4 * m) ≤ 2 * Real.log (2 * m) := by
          have h : (4 : ℝ) * m = 2 * (2 * m) := by ring
          rw [h, Real.log_mul (by norm_num) (by positivity)]
          have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * m)
          linarith
        have h5 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
        linarith
      · rw [if_neg hij, if_neg hij]
        have h1 := neg_log_norm_one_sub_le_of_ne hu (hnz i j hij) hs_pos hs_lt.le
        rw [Real.log_exp] at h1
        have h2 : -(-(1 / (2 * (m : ℝ)))) / 2 = 1 / (4 * m) := by field_simp; ring
        linarith
    calc ∑ i, ∑ j,
          -Real.log ‖1 - (Real.exp (-(1 / (2 * (m : ℝ)))) : ℂ) * (w i * conj (w j))‖
        ≤ ∑ i, ∑ j, ((if i = j then 2 * Real.log (2 * m) else 0) +
          -(if i = j then 0 else Real.log ‖1 - w i * conj (w j)‖) + 1 / (4 * m)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
  have hPsum : ∑ i, ∑ j, poissonKer ((Real.exp (-(1 / (m : ℝ))) : ℂ) * (w i * conj (w j))) ≤
      11 * (Fintype.card ι : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * (2 * m))
    have h2 := mul_le_mul_of_nonneg_left hs1 hdpos.le
    have h3 := mul_le_mul_of_nonneg_left hs2 hdpos.le
    have h4 : 2 * (2 * (m : ℝ)) * (2 * (Fintype.card ι : ℝ) * Λ +
        (Fintype.card ι : ℝ) * (2 * Real.log (2 * m)) +
        (Fintype.card ι : ℝ) ^ 2 * (1 / (4 * m))) =
        8 * ((Fintype.card ι : ℝ) * (m * Λ)) +
        8 * ((Fintype.card ι : ℝ) * (m * Real.log (2 * m))) + (Fintype.card ι : ℝ) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
  -- the indices close to the unit circle
  set G : Finset ι := Finset.univ.filter fun i => -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))
    with hG
  have hGcard : (Fintype.card ι : ℝ) ≤ 2 * G.card := by
    have h1 : (Gᶜ.card : ℝ) * (1 / (1000 * (m : ℝ))) ≤ ∑ i ∈ Gᶜ, -Real.log ‖w i‖ := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
      have h : ¬ (-Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))) := by simpa [hG] using hi
      linarith
    have h2 : ∑ i ∈ Gᶜ, -Real.log ‖w i‖ ≤ ∑ i, -Real.log ‖w i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
        have h := Real.log_nonpos (norm_nonneg (w i)) (hw1 i)
        linarith
    have h3 : (Gᶜ.card : ℝ) ≤ 2000 * (m * Λ) := by
      have h : (Gᶜ.card : ℝ) * (1 / (1000 * (m : ℝ))) ≤ 2 * Λ := by linarith
      rw [mul_one_div, div_le_iff₀ (by positivity)] at h
      linarith
    have h4 : (G.card : ℝ) + Gᶜ.card = Fintype.card ι := by
      exact_mod_cast G.card_add_card_compl
    linarith
  -- close pairs of such indices have a large Poisson kernel
  have hclose : ∀ i ∈ G, ∀ j ∈ G,
      ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖ ≤ 2 * (1 / (2 * (m : ℝ))) →
      (m : ℝ) / 5 ≤ poissonKer ((Real.exp (-(1 / (m : ℝ))) : ℂ) * (w i * conj (w j))) := by
    intro i hi j hj hij
    have hi' : -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ)) := (Finset.mem_filter.mp hi).2
    have hj' : -Real.log ‖w j‖ ≤ 1 / (1000 * (m : ℝ)) := (Finset.mem_filter.mp hj).2
    refine poissonKer_ge_of_close (hw0 i) (hw0 j) (hw1 i) (hw1 j) hm2 hi' hj' ?_
    calc ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖ ≤ 2 * (1 / (2 * (m : ℝ))) := hij
      _ = 1 / m := by field_simp
  obtain ⟨I, hIG, hIcard, hIsep⟩ := exists_separated_of_kernel
    (fun i => w i / (‖w i‖ : ℂ))
    (fun i j => poissonKer ((Real.exp (-(1 / (m : ℝ))) : ℂ) * (w i * conj (w j)))) G
    (δ := 1 / (2 * (m : ℝ))) (c := (m : ℝ) / 5) (by positivity) (by positivity)
    (fun i j => poissonKer_nonneg (le_trans
      (norm_ofReal_mul_le ht_pos.le (norm_mul_conj_le (hw1 i) (hw1 j))) ht_lt.le))
    hclose hPsum
  refine ⟨I, ?_, fun i hi => (Finset.mem_filter.mp (hIG hi)).2, hIsep⟩
  have h1 : (Fintype.card ι : ℝ) ^ 2 ≤ 4 * (G.card : ℝ) ^ 2 := by
    nlinarith [hGcard, hdpos]
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) / 5)
  have h3 : (Fintype.card ι : ℝ) ^ 2 * ((m : ℝ) / 5) ≤
      (Fintype.card ι : ℝ) ^ 2 * (44 * I.card) := by
    linarith
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  linarith

end EquallySpaced
end AngularRank
