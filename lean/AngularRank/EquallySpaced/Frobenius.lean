import AngularRank.EquallySpaced.LargeSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Equally spaced directions: the mean square of the logarithms

For points `w_i` close to the unit circle with separated directions, the
values `log |1 + w_i ^ p| - (log 2) / 2` have bounded mean square over a
rectangle of points and exponents on which none of them is extremely
negative. The large sieve bounds the number of pairs `(i, p)` for which
`w_i ^ p` is close to `-1`.
-/

namespace AngularRank
namespace EquallySpaced

open Finset

/-! ### Elementary facts about unit complex numbers -/

/-- For a real `r` and a unit complex number `v`,
`|1 + r v|² = (1 - r)² + r |1 + v|²`. -/
private lemma norm_one_add_real_mul_sq (r : ℝ) (v : ℂ) (hv : ‖v‖ = 1) :
    ‖1 + (r : ℂ) * v‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 + v‖ ^ 2 := by
  have hv' : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]; norm_num
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
    add_zero, zero_add]
  linear_combination (r ^ 2 - r) * hv'

/-- For a unit complex number `v`, `|v ^ b - 1| ≤ b |v - 1|`. -/
private lemma norm_pow_sub_one_le (v : ℂ) (hv : ‖v‖ = 1) (b : ℕ) :
    ‖v ^ b - 1‖ ≤ b * ‖v - 1‖ := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : v ^ (b + 1) - 1 = v * (v ^ b - 1) + (v - 1) := by ring
    rw [h]
    calc ‖v * (v ^ b - 1) + (v - 1)‖ ≤ ‖v * (v ^ b - 1)‖ + ‖v - 1‖ := norm_add_le _ _
      _ = ‖v ^ b - 1‖ + ‖v - 1‖ := by rw [norm_mul, hv, one_mul]
      _ ≤ b * ‖v - 1‖ + ‖v - 1‖ := by gcongr
      _ = ((b + 1 : ℕ) : ℝ) * ‖v - 1‖ := by push_cast; ring

/-- If the unit complex number `v` is within `1 / H` of `1`, then the geometric sum
`1 + v + ⋯ + v ^ (H - 1)` has absolute value at least `H / 2`. -/
private lemma half_le_norm_geom_sum (v : ℂ) (hv : ‖v‖ = 1) (H : ℕ) (hH : 1 ≤ H)
    (h : ‖1 - v‖ ≤ 1 / (H : ℝ)) : (H : ℝ) / 2 ≤ ‖∑ b ∈ range H, v ^ b‖ := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsum : (∑ b ∈ range H, (b : ℝ)) * 2 = H * (H - 1) := by
    have h0 := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two H)
    push_cast [Nat.cast_sub hH] at h0
    exact h0
  have h1 : ‖(∑ b ∈ range H, v ^ b) - H‖ ≤ (H : ℝ) / 2 := by
    have hrw : (∑ b ∈ range H, v ^ b) - (H : ℂ) = ∑ b ∈ range H, (v ^ b - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [hrw]
    calc ‖∑ b ∈ range H, (v ^ b - 1)‖ ≤ ∑ b ∈ range H, ‖v ^ b - 1‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ range H, (b : ℝ) * (1 / (H : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          refine (norm_pow_sub_one_le v hv b).trans ?_
          rw [norm_sub_rev]
          gcongr
      _ = (∑ b ∈ range H, (b : ℝ)) * (1 / (H : ℝ)) := by rw [Finset.sum_mul]
      _ = ((H : ℝ) - 1) / 2 := by
          have h2 : (∑ b ∈ range H, (b : ℝ)) = H * (H - 1) / 2 := by linarith
          rw [h2]; field_simp
      _ ≤ (H : ℝ) / 2 := by linarith
  have h2 : (H : ℝ) ≤ ‖∑ b ∈ range H, v ^ b‖ + ‖(∑ b ∈ range H, v ^ b) - H‖ := by
    calc (H : ℝ) = ‖(H : ℂ)‖ := by simp
      _ = ‖(∑ b ∈ range H, v ^ b) - ((∑ b ∈ range H, v ^ b) - H)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- For a unit complex number `v` and `b ≤ a`, `v ^ a * conj (v ^ b) = v ^ (a - b)`. -/
private lemma pow_mul_conj_pow (v : ℂ) (hv : ‖v‖ = 1) {a b : ℕ} (h : b ≤ a) :
    v ^ a * (starRingEnd ℂ) (v ^ b) = v ^ (a - b) := by
  have h1 : v ^ a = v ^ (a - b) * v ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [h1, mul_assoc, Complex.mul_conj', norm_pow, hv]
  simp

/-! ### Counting the points close to `1` by a Fejér kernel -/

private lemma norm_sum_pow_mul_conj_le {α : Type*} (X : Finset α) (v : α → ℂ)
    (hv : ∀ x ∈ X, ‖v x‖ = 1) (H : ℕ) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ j : ℕ, 1 ≤ j → j < H → ‖∑ x ∈ X, v x ^ j‖ ≤ E) (a b : ℕ) (ha : a < H)
    (hb : b < H) :
    ‖∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b)‖ ≤
      (if a = b then (X.card : ℝ) else 0) + E := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : ∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b) =
        (starRingEnd ℂ) (∑ x ∈ X, v x ^ (b - a)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← pow_mul_conj_pow (v x) (hv x hx) hab.le, map_mul, Complex.conj_conj, mul_comm]
    rw [h1, Complex.norm_conj, if_neg hab.ne, zero_add]
    exact hE (b - a) (by omega) (by omega)
  · subst hab
    have h1 : ∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ a) = (X.card : ℂ) := by
      rw [Finset.sum_congr rfl fun x hx => pow_mul_conj_pow (v x) (hv x hx) le_rfl]
      simp
    rw [h1, if_pos rfl]
    simpa using hE0
  · have h1 : ∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b) = ∑ x ∈ X, v x ^ (a - b) :=
      Finset.sum_congr rfl fun x hx => pow_mul_conj_pow (v x) (hv x hx) hab.le
    rw [h1, if_neg hab.ne', zero_add]
    exact hE (a - b) (by omega) (by omega)

/-- If the power sums `∑ₓ vₓ ^ j`, `1 ≤ j < H`, of unit complex numbers are at most `E`,
then the squares of the geometric sums `∑_{b < H} vₓ ^ b` add up to at most
`H |X| + H² E`. -/
private lemma sum_norm_geom_sq_le {α : Type*} (X : Finset α) (v : α → ℂ)
    (hv : ∀ x ∈ X, ‖v x‖ = 1) (H : ℕ) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ j : ℕ, 1 ≤ j → j < H → ‖∑ x ∈ X, v x ^ j‖ ≤ E) :
    ∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2 ≤ H * X.card + (H : ℝ) ^ 2 * E := by
  have key : ((∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ range H, ∑ b ∈ range H, ∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b) := by
    push_cast
    have hx : ∀ x ∈ X, ((‖∑ b ∈ range H, v x ^ b‖ : ℂ)) ^ 2 =
        ∑ a ∈ range H, ∑ b ∈ range H, v x ^ a * (starRingEnd ℂ) (v x ^ b) := by
      intro x _
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have h0 : 0 ≤ ∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2
      = ‖((∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2 : ℝ) : ℂ)‖ :=
        (Complex.norm_of_nonneg h0).symm
    _ = ‖∑ a ∈ range H, ∑ b ∈ range H, ∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b)‖ := by
        rw [key]
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, ‖∑ x ∈ X, v x ^ a * (starRingEnd ℂ) (v x ^ b)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, ((if a = b then (X.card : ℝ) else 0) + E) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        exact norm_sum_pow_mul_conj_le X v hv H E hE0 hE a b (Finset.mem_range.mp ha)
          (Finset.mem_range.mp hb)
    _ = H * X.card + (H : ℝ) ^ 2 * E := by
        have hrow : ∀ a ∈ range H,
            ∑ b ∈ range H, ((if a = b then (X.card : ℝ) else 0) + E) = X.card + H * E := by
          intro a ha
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ha]
          simp
        rw [Finset.sum_congr rfl hrow]
        simp
        ring

/-- If the power sums `∑ₓ vₓ ^ j`, `1 ≤ j < H`, of unit complex numbers are at most `E`,
then at most `4 |X| / H + 4 E` of the numbers are within `1 / H` of `1`. -/
private lemma count_near_one_le {α : Type*} (X : Finset α) (v : α → ℂ)
    (hv : ∀ x ∈ X, ‖v x‖ = 1) (H : ℕ) (hH : 1 ≤ H) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ j : ℕ, 1 ≤ j → j < H → ‖∑ x ∈ X, v x ^ j‖ ≤ E) :
    ∑ x ∈ X, (if ‖1 - v x‖ ≤ 1 / (H : ℝ) then (1 : ℝ) else 0) ≤
      4 * X.card / H + 4 * E := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 : (∑ x ∈ X, (if ‖1 - v x‖ ≤ 1 / (H : ℝ) then (1 : ℝ) else 0)) *
      ((H : ℝ) ^ 2 / 4) ≤ ∑ x ∈ X, ‖∑ b ∈ range H, v x ^ b‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    split_ifs with h
    · have h2 := half_le_norm_geom_sum (v x) (hv x hx) H hH h
      rw [one_mul]
      nlinarith [h2]
    · rw [zero_mul]; positivity
  have h3 := h1.trans (sum_norm_geom_sq_le X v hv H E hE0 hE)
  have h4 : 4 * (X.card : ℝ) / H + 4 * E =
      (H * X.card + (H : ℝ) ^ 2 * E) / ((H : ℝ) ^ 2 / 4) := by
    field_simp
  rw [h4, le_div_iff₀ (by positivity)]
  exact h3

/-! ### The exponential sums -/

/-- The large sieve inequality with the constant `C`. -/
private def LargeSieveBound (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → ℂ) (δ : ℝ) (J : Finset ℕ) (N : ℕ)
    (b : ℕ → ℂ), (∀ i, ‖u i‖ = 1) → 0 < δ → (∀ i j, i ≠ j → δ ≤ ‖u i - u j‖) →
    0 < N → (∀ j ∈ J, j ≤ N) →
    ∑ i, ‖∑ j ∈ J, b j * u i ^ j‖ ^ 2 ≤
      C * ((N : ℝ) + 1 / ((N : ℝ) * δ ^ 2) + (Fintype.card ι : ℝ) / N) *
        ∑ j ∈ J, ‖b j‖ ^ 2

/-- The sum of `(-u_i ^ p) ^ j` over well separated unit complex numbers `u_i` and
exponents `p ≤ m` is small, by the large sieve and the Cauchy–Schwarz inequality. -/
private lemma norm_sum_neg_pow_le (C_LS : ℝ) (hC : 0 < C_LS) (hLS : LargeSieveBound C_LS)
    (ι : Type) [Fintype ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (m : ℕ) (hm : 1 ≤ m)
    (hsep : ∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) ≤ ‖u i - u j‖)
    (hS : (Fintype.card ι : ℝ) ≤ m) (P : Finset ℕ) (hP : ∀ p ∈ P, p ≤ m) (j : ℕ)
    (hj : 1 ≤ j) :
    ‖∑ x ∈ (Finset.univ : Finset ι) ×ˢ P, (-(u x.1 ^ x.2)) ^ j‖ ≤
      Real.sqrt (Fintype.card ι * (6 * C_LS * j * m * P.card)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < j := by linarith
  have hS0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hinj : Set.InjOn (fun p : ℕ => j * p) (P : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hj h
  have hls := hLS ι u (1 / (2 * (m : ℝ))) (P.image (fun p => j * p)) (j * m) (fun _ => 1) hu
    (by positivity) hsep (Nat.mul_pos hj hm) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mul_le_mul_left j (hP p hp))
  have hsum : ∀ i, ∑ x ∈ P.image (fun p => j * p), (1 : ℂ) * u i ^ x =
      ∑ p ∈ P, u i ^ (j * p) := by
    intro i
    rw [Finset.sum_image hinj]
    simp
  have hcard : ∑ x ∈ P.image (fun p => j * p), ‖(1 : ℂ)‖ ^ 2 = (P.card : ℝ) := by
    simp [Finset.card_image_of_injOn hinj]
  simp only [hsum, hcard] at hls
  have hfac : ((j * m : ℕ) : ℝ) + 1 / (((j * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) +
      (Fintype.card ι : ℝ) / ((j * m : ℕ) : ℝ) ≤ 6 * j * m := by
    push_cast
    have e1 : 1 / ((j : ℝ) * m * (1 / (2 * (m : ℝ))) ^ 2) = 4 * m / j := by
      field_simp
      ring
    have hjj : (1 : ℝ) ≤ j * j := by nlinarith
    have hmjm : (m : ℝ) ≤ j * m := by nlinarith
    have hjm1 : (1 : ℝ) ≤ j * m := by linarith
    have e2 : 4 * (m : ℝ) / j ≤ 4 * j * m := by
      rw [div_le_iff₀ hjpos]
      nlinarith [mul_le_mul_of_nonneg_left hjj hmpos.le]
    have e3 : (Fintype.card ι : ℝ) / ((j : ℝ) * m) ≤ j * m := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hjm1 (show (0 : ℝ) ≤ j * m by positivity)]
    rw [e1]
    linarith
  have hsq : ∑ i, ‖∑ p ∈ P, u i ^ (j * p)‖ ^ 2 ≤ 6 * C_LS * j * m * P.card := by
    refine hls.trans ?_
    calc C_LS * (((j * m : ℕ) : ℝ) + 1 / (((j * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) ^ 2) +
            (Fintype.card ι : ℝ) / ((j * m : ℕ) : ℝ)) * P.card
        ≤ C_LS * (6 * j * m) * P.card := by gcongr
      _ = 6 * C_LS * j * m * P.card := by ring
  have hrw : ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P, (-(u x.1 ^ x.2)) ^ j =
      (-1) ^ j * ∑ i, ∑ p ∈ P, u i ^ (j * p) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [neg_pow, ← pow_mul, mul_comm p j]
  rw [hrw, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
    (f := fun i => ‖∑ p ∈ P, u i ^ (j * p)‖)
  rw [Finset.card_univ] at hcs
  calc ‖∑ i, ∑ p ∈ P, u i ^ (j * p)‖ ≤ ∑ i, ‖∑ p ∈ P, u i ^ (j * p)‖ := norm_sum_le _ _
    _ ≤ Real.sqrt (Fintype.card ι * (6 * C_LS * j * m * P.card)) := by
        rw [Real.le_sqrt (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)]
        refine hcs.trans ?_
        gcongr

/-! ### Pointwise bounds for the logarithms -/

/-- For `|w| ≤ 1`, `m ≥ 1` and `|1 + w ^ p| ≥ 1 / (4 m³)`, the entry
`log |1 + w ^ p| - (log 2) / 2` lies in `[-log (6 m³), 1)`. -/
private lemma log_entry_bounds (w : ℂ) (m p : ℕ) (hm : 1 ≤ m) (hw1 : ‖w‖ ≤ 1)
    (hcut : 1 / (4 * (m : ℝ) ^ 3) ≤ ‖1 + w ^ p‖) :
    Real.log ‖1 + w ^ p‖ - Real.log 2 / 2 < 1 ∧
      -Real.log (6 * (m : ℝ) ^ 3) ≤ Real.log ‖1 + w ^ p‖ - Real.log 2 / 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < ‖1 + w ^ p‖ := lt_of_lt_of_le (by positivity) hcut
  have hle2 : ‖1 + w ^ p‖ ≤ 2 := by
    calc ‖1 + w ^ p‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ p‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hw1
      _ = 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  constructor
  · have h1 := Real.log_le_log hpos hle2
    linarith
  · have h1 : Real.log (1 / (4 * (m : ℝ) ^ 3)) ≤ Real.log ‖1 + w ^ p‖ :=
      Real.log_le_log (by positivity) hcut
    have h4 : Real.log (1 / (4 * (m : ℝ) ^ 3)) = -(Real.log 4 + Real.log ((m : ℝ) ^ 3)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
    have h6 : Real.log (6 * (m : ℝ) ^ 3) = Real.log 6 + Real.log ((m : ℝ) ^ 3) :=
      Real.log_mul (by norm_num) (by positivity)
    have h46 : Real.log 4 + Real.log 2 / 2 ≤ Real.log 6 := by
      have ha : Real.log 32 = 2 * Real.log 4 + Real.log 2 := by
        rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]
        norm_num
      have hb : Real.log 36 = 2 * Real.log 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hc : Real.log 32 ≤ Real.log 36 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    linarith

/-- If `w` is close to the unit circle, then `|1 + u ^ p|` for the direction `u = w / |w|`
is at most slightly larger than `|1 + w ^ p|`. -/
private lemma norm_one_add_unit_pow_le (w : ℂ) (m p : ℕ) (hm : 1 ≤ m) (hw0 : w ≠ 0)
    (hw1 : ‖w‖ ≤ 1) (hlog : -Real.log ‖w‖ ≤ 1 / (1000 * (m : ℝ))) (hp : p ≤ m) :
    ‖1 + (w / (‖w‖ : ℂ)) ^ p‖ ≤ Real.exp (1 / 2000) * ‖1 + w ^ p‖ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hrpos : 0 < ‖w‖ ^ p := pow_pos hnpos p
  have hu : ‖(w / (‖w‖ : ℂ)) ^ p‖ = 1 := by
    rw [norm_pow, norm_div, Complex.norm_real, norm_norm, div_self hnpos.ne', one_pow]
  have hwp : w ^ p = ((‖w‖ ^ p : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) ^ p := by
    rw [div_pow, Complex.ofReal_pow, mul_div_cancel₀]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnpos.ne')
  have hrge : Real.exp (-(1 / 1000)) ≤ ‖w‖ ^ p := by
    have h0 : ‖w‖ ^ p = Real.exp (p * Real.log ‖w‖) := by
      rw [Real.exp_nat_mul, Real.exp_log hnpos]
    rw [h0]
    apply Real.exp_le_exp.mpr
    have h1 : (p : ℝ) ≤ m := by exact_mod_cast hp
    have h2 : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hw1
    have h3 : (p : ℝ) * (-Real.log ‖w‖) ≤ m * (1 / (1000 * (m : ℝ))) :=
      mul_le_mul h1 hlog (by linarith) hmpos.le
    have h4 : (m : ℝ) * (1 / (1000 * (m : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hid := norm_one_add_real_mul_sq (‖w‖ ^ p) _ hu
  rw [← hwp] at hid
  have hsq : ‖1 + (w / (‖w‖ : ℂ)) ^ p‖ ^ 2 ≤ (Real.exp (1 / 2000) * ‖1 + w ^ p‖) ^ 2 := by
    have he : Real.exp (1 / 2000) ^ 2 = Real.exp (1 / 1000) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he' : Real.exp (1 / 1000) * Real.exp (-(1 / 1000)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hepos : 0 < Real.exp (1 / 1000) := Real.exp_pos _
    have hX : 0 ≤ ‖1 + (w / (‖w‖ : ℂ)) ^ p‖ ^ 2 := by positivity
    have her : 1 ≤ Real.exp (1 / 1000) * ‖w‖ ^ p := by
      calc 1 = Real.exp (1 / 1000) * Real.exp (-(1 / 1000)) := he'.symm
        _ ≤ Real.exp (1 / 1000) * ‖w‖ ^ p := by gcongr
    rw [mul_pow, he, hid]
    nlinarith [mul_nonneg hepos.le (sq_nonneg (1 - ‖w‖ ^ p)),
      mul_le_mul_of_nonneg_right her hX]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- If the entry `log |1 + w ^ p| - (log 2) / 2` is below `-(k + 1)`, then the power
`u ^ p` of the direction `u = w / |w|` is within `e ^ (-(k + 1/2))` of `-1`. -/
private lemma near_neg_one_of_log_lt (w : ℂ) (m p : ℕ) (hm : 1 ≤ m) (hw0 : w ≠ 0)
    (hw1 : ‖w‖ ≤ 1) (hlog : -Real.log ‖w‖ ≤ 1 / (1000 * (m : ℝ))) (hp : p ≤ m)
    (hpos : 0 < ‖1 + w ^ p‖) (k H : ℕ) (hH : 1 ≤ H)
    (hHk : (H : ℝ) ≤ Real.exp ((k : ℝ) + 1 / 2))
    (hL : Real.log ‖1 + w ^ p‖ - Real.log 2 / 2 < -((k : ℝ) + 1)) :
    ‖1 - -((w / (‖w‖ : ℂ)) ^ p)‖ ≤ 1 / (H : ℝ) := by
  rw [sub_neg_eq_add]
  have h1 := norm_one_add_unit_pow_le w m p hm hw0 hw1 hlog hp
  have h2 : ‖1 + w ^ p‖ ≤ Real.exp (-((k : ℝ) + 1) + Real.log 2 / 2) := by
    calc ‖1 + w ^ p‖ = Real.exp (Real.log ‖1 + w ^ p‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (-((k : ℝ) + 1) + Real.log 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  calc ‖1 + (w / (‖w‖ : ℂ)) ^ p‖ ≤ Real.exp (1 / 2000) * ‖1 + w ^ p‖ := h1
    _ ≤ Real.exp (1 / 2000) * Real.exp (-((k : ℝ) + 1) + Real.log 2 / 2) := by gcongr
    _ = Real.exp (1 / 2000 + (-((k : ℝ) + 1) + Real.log 2 / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((k : ℝ) + 1 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp ((k : ℝ) + 1 / 2) := by rw [Real.exp_neg, inv_eq_one_div]
    _ ≤ 1 / (H : ℝ) := one_div_le_one_div_of_le hHpos hHk

/-! ### Summation over the level sets -/

/-- A square is bounded by a sum over the levels below the number: for `L < 1`,
`min (L², (K + 1)²) ≤ 1 + ∑_{k < K} (2 k + 3) [L < -(k + 1)]`. -/
private lemma sq_le_layer (K : ℕ) (L : ℝ) (hL : L < 1) :
    min (L ^ 2) (((K : ℝ) + 1) ^ 2) ≤
      1 + ∑ k ∈ range K, (2 * (k : ℝ) + 3) * (if L < -((k : ℝ) + 1) then (1 : ℝ) else 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [Finset.sum_range_succ]
    by_cases h : L < -((K : ℝ) + 1)
    · rw [if_pos h]
      have h1 : ((K : ℝ) + 1) ^ 2 ≤ L ^ 2 := by nlinarith
      rw [min_eq_right h1] at ih
      refine (min_le_right _ _).trans ?_
      push_cast
      nlinarith
    · rw [if_neg h]
      have h' : -((K : ℝ) + 1) ≤ L := not_lt.mp h
      have h1 : L ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
      rw [min_eq_left h1] at ih
      refine (min_le_left _ _).trans ?_
      linarith

private lemma sum_two_mul_add_three (K : ℕ) :
    ∑ k ∈ range K, (2 * (k : ℝ) + 3) = (K : ℝ) ^ 2 + 2 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_weighted_exp_le (K : ℕ) :
    ∑ k ∈ range K, (2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2)) ≤ 12 := by
  have hterm : ∀ k : ℕ,
      (2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2)) ≤ 3 * (3 / 4 : ℝ) ^ k := by
    intro k
    have h1 : (2 * (k : ℝ) + 3) ≤ 3 * 2 ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
    have h2 : Real.exp (-((k : ℝ) + 1 / 2)) ≤ (3 / 8 : ℝ) ^ k := by
      have he : Real.exp (-1) ≤ 3 / 8 := by
        have h3 := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num at h3 ⊢
        linarith
      calc Real.exp (-((k : ℝ) + 1 / 2)) ≤ Real.exp ((k : ℝ) * (-1)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) ^ k := Real.exp_nat_mul _ _
        _ ≤ (3 / 8 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le he k
    calc (2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2))
        ≤ (3 * 2 ^ k) * (3 / 8 : ℝ) ^ k := by gcongr
      _ = 3 * (3 / 4 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  have hgeom : ∀ n : ℕ, ∑ k ∈ range n, (3 / 4 : ℝ) ^ k = 4 - 4 * (3 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  calc ∑ k ∈ range K, (2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2))
      ≤ ∑ k ∈ range K, 3 * (3 / 4 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = 3 * (4 - 4 * (3 / 4 : ℝ) ^ K) := by rw [← Finset.mul_sum, hgeom]
    _ ≤ 12 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) K]

/-! ### The level sets and the main estimate -/

/-- The number of pairs `(i, p)` whose entry `log |1 + w_i ^ p| - (log 2) / 2` is below
`-(k + 1)` decays exponentially in `k`, up to a term which is small when there are many
exponents. -/
private lemma level_count_le (C_LS : ℝ) (hC : 0 < C_LS) (hLS : LargeSieveBound C_LS)
    (ι : Type) [Fintype ι] (w : ι → ℂ) (m : ℕ) (P : Finset ℕ) (hm : 1 ≤ m)
    (hw0 : ∀ i, w i ≠ 0) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (hlog : ∀ i, -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ)))
    (hsep : ∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) ≤ ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖)
    (hS1 : (Fintype.card ι : ℝ) ≤ m) (hS2 : (m : ℝ) ≤ 1200 * Fintype.card ι)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≤ m)
    (hcard : (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 6 ≤ P.card)
    (hcut : ∀ i, ∀ p ∈ P, 1 / (4 * (m : ℝ) ^ 3) ≤ ‖1 + w i ^ p‖) (k : ℕ) :
    ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
        (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1)
          then (1 : ℝ) else 0) ≤
      Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) +
        (8 + 4 * (7200 * C_LS + 1)) / (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log (6 * (m : ℝ) ^ 3) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 2 := ⟨_, rfl⟩
  have hq9 : 9 ≤ q := by rw [hq]; nlinarith
  have hqpos : 0 < q := by linarith
  have hq3 : q ^ 3 ≤ P.card := by rw [hq, ← pow_mul]; exact hcard
  have hPpos : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hq3
  rw [← hq]
  -- the directions and the points `-u_i ^ p`
  have hu : ∀ i, ‖w i / (‖w i‖ : ℂ)‖ = 1 := by
    intro i
    have h0 : 0 < ‖w i‖ := norm_pos_iff.mpr (hw0 i)
    rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne']
  have hXcard : ((((Finset.univ : Finset ι) ×ˢ P).card : ℕ) : ℝ) =
      Fintype.card ι * P.card := by
    rw [Finset.card_product, Finset.card_univ]
    push_cast
    rfl
  have hv : ∀ x ∈ (Finset.univ : Finset ι) ×ˢ P,
      ‖-((w x.1 / (‖w x.1‖ : ℂ)) ^ x.2)‖ = 1 := by
    intro x _
    rw [norm_neg, norm_pow, hu, one_pow]
  -- the length of the Fejér kernel
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp ((k : ℝ) + 1 / 2) := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_exp (by positivity)
  have hapos : 0 < a := by linarith
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = ⌊min a q⌋₊ := ⟨_, rfl⟩
  have hmin1 : 1 ≤ min a q := le_min ha1 (by linarith)
  have hH1 : 1 ≤ H := by rw [hH]; exact Nat.le_floor (by exact_mod_cast hmin1)
  have hHle : (H : ℝ) ≤ min a q := by rw [hH]; exact Nat.floor_le (by linarith)
  have hHlt : min a q < H + 1 := by rw [hH]; exact Nat.lt_floor_add_one _
  have hH1' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHpos : (0 : ℝ) < H := by linarith
  have hHa : (H : ℝ) ≤ a := hHle.trans (min_le_left _ _)
  have hHq : (H : ℝ) ≤ q := hHle.trans (min_le_right _ _)
  -- the exponential sums
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.sqrt (Fintype.card ι * (6 * C_LS * H * m * P.card)) :=
    ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Real.sqrt_nonneg _
  have hEbound : ∀ j : ℕ, 1 ≤ j → j < H →
      ‖∑ x ∈ (Finset.univ : Finset ι) ×ˢ P, (-((w x.1 / (‖w x.1‖ : ℂ)) ^ x.2)) ^ j‖ ≤ E := by
    intro j hj hjH
    refine (norm_sum_neg_pow_le C_LS hC hLS ι (fun i => w i / (‖w i‖ : ℂ)) hu m hm hsep hS1 P
      (fun p hp => (hP p hp).2) j hj).trans ?_
    rw [hE]
    apply Real.sqrt_le_sqrt
    have hjH' : (j : ℝ) ≤ H := by exact_mod_cast hjH.le
    gcongr
  have hcount := count_near_one_le ((Finset.univ : Finset ι) ×ˢ P)
    (fun x => -((w x.1 / (‖w x.1‖ : ℂ)) ^ x.2)) hv H hH1 E hE0 hEbound
  -- entries below the level are close to `-1`
  have hstep1 : ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
      (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1) then (1 : ℝ) else 0) ≤
      ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
        (if ‖1 - -((w x.1 / (‖w x.1‖ : ℂ)) ^ x.2)‖ ≤ 1 / (H : ℝ) then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hxP : x.2 ∈ P := (Finset.mem_product.mp hx).2
    by_cases hL : Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1)
    · have hpos : 0 < ‖1 + w x.1 ^ x.2‖ :=
        lt_of_lt_of_le (by positivity) (hcut x.1 x.2 hxP)
      have hnear := near_neg_one_of_log_lt (w x.1) m x.2 hm (hw0 _) (hw1 _) (hlog _)
        (hP _ hxP).2 hpos k H hH1 (ha ▸ hHa) hL
      rw [if_pos hL, if_pos hnear]
    · rw [if_neg hL]
      split_ifs <;> norm_num
  -- the main term
  have hstep2 : 4 * ((((Finset.univ : Finset ι) ×ˢ P).card : ℕ) : ℝ) / H ≤
      Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) + 8 / q) := by
    have h1 : 1 / (H : ℝ) ≤ 2 / a + 2 / q := by
      have h2 : min a q < 2 * H := by linarith
      have h3 : 0 ≤ 2 / q := by positivity
      have h4 : 0 ≤ 2 / a := by positivity
      rcases le_total a q with haq | haq
      · rw [min_eq_left haq] at h2
        have h5 : 1 / (H : ℝ) ≤ 2 / a := by
          rw [div_le_div_iff₀ hHpos hapos]
          linarith
        linarith
      · rw [min_eq_right haq] at h2
        have h5 : 1 / (H : ℝ) ≤ 2 / q := by
          rw [div_le_div_iff₀ hHpos hqpos]
          linarith
        linarith
    have h6 : Real.exp (-((k : ℝ) + 1 / 2)) = 1 / a := by
      rw [ha, Real.exp_neg, inv_eq_one_div]
    rw [hXcard, h6]
    calc 4 * ((Fintype.card ι : ℝ) * P.card) / H
        = Fintype.card ι * P.card * (4 * (1 / (H : ℝ))) := by ring
      _ ≤ Fintype.card ι * P.card * (4 * (2 / a + 2 / q)) := by gcongr
      _ = Fintype.card ι * P.card * (8 * (1 / a) + 8 / q) := by ring
  -- the error term
  have hstep3 : E ≤ Fintype.card ι * P.card * ((7200 * C_LS + 1) / q) := by
    rw [hE, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc1 : 7200 * C_LS ≤ (7200 * C_LS + 1) ^ 2 := by nlinarith
    have e2 : q * (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 / q ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc q * (P.card : ℝ) * q ^ 2 = q ^ 3 * P.card := by ring
        _ ≤ (P.card : ℝ) * P.card := by gcongr
        _ = (P.card : ℝ) ^ 2 := by ring
    calc (Fintype.card ι : ℝ) * (6 * C_LS * H * m * P.card)
        ≤ (Fintype.card ι : ℝ) * (6 * C_LS * q * (1200 * Fintype.card ι) * P.card) := by
          gcongr
      _ = 7200 * C_LS * ((Fintype.card ι : ℝ) ^ 2 * (q * P.card)) := by ring
      _ ≤ (7200 * C_LS + 1) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * ((P.card : ℝ) ^ 2 / q ^ 2)) := by
          gcongr
      _ = (Fintype.card ι * P.card * ((7200 * C_LS + 1) / q)) ^ 2 := by ring
  calc ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
        (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1) then (1 : ℝ) else 0)
      ≤ ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
        (if ‖1 - -((w x.1 / (‖w x.1‖ : ℂ)) ^ x.2)‖ ≤ 1 / (H : ℝ) then (1 : ℝ) else 0) := hstep1
    _ ≤ 4 * ((((Finset.univ : Finset ι) ×ˢ P).card : ℕ) : ℝ) / H + 4 * E := hcount
    _ ≤ Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) + 8 / q) +
        4 * (Fintype.card ι * P.card * ((7200 * C_LS + 1) / q)) := by gcongr
    _ = Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) +
        (8 + 4 * (7200 * C_LS + 1)) / q) := by ring

/-- For points `w_i` near the unit circle with separated directions and a set `P` of
exponents, the numbers `log |1 + w_i ^ p| - (log 2) / 2` have bounded mean square, provided
that `P` is large and no `|1 + w_i ^ p|` is extremely small. -/
theorem frobenius_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (w : ι → ℂ) (m : ℕ) (P : Finset ℕ), 1 ≤ m →
      (∀ i, w i ≠ 0) → (∀ i, ‖w i‖ ≤ 1) →
      (∀ i, -Real.log ‖w i‖ ≤ 1 / (1000 * (m : ℝ))) →
      (∀ i j, i ≠ j → 1 / (2 * (m : ℝ)) ≤ ‖w i / (‖w i‖ : ℂ) - w j / (‖w j‖ : ℂ)‖) →
      (Fintype.card ι : ℝ) ≤ m → (m : ℝ) ≤ 1200 * Fintype.card ι →
      (∀ p ∈ P, 1 ≤ p ∧ p ≤ m) →
      (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 6 ≤ P.card →
      (∀ i, ∀ p ∈ P, 1 / (4 * (m : ℝ) ^ 3) ≤ ‖1 + w i ^ p‖) →
      ∑ i, ∑ p ∈ P, (Real.log ‖1 + w i ^ p‖ - Real.log 2 / 2) ^ 2 ≤
        C * Fintype.card ι * P.card := by
  obtain ⟨C_LS, hC, hLS⟩ := large_sieve
  refine ⟨105 + 4 * (7200 * C_LS + 1), by positivity, ?_⟩
  intro ι _ w m P hm hw0 hw1 hlog hsep hS1 hS2 hP hcard hcut
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log (6 * (m : ℝ) ^ 3) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    linarith
  have hlevel := level_count_le C_LS hC hLS ι w m P hm hw0 hw1 hlog hsep hS1 hS2 hP hcard hcut
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Real.log (6 * (m : ℝ) ^ 3) + 3) ^ 2 := ⟨_, rfl⟩
  rw [← hq] at hlevel
  have hq9 : 9 ≤ q := by rw [hq]; nlinarith
  have hqpos : 0 < q := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.log (6 * (m : ℝ) ^ 3)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.log (6 * (m : ℝ) ^ 3) ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.log (6 * (m : ℝ) ^ 3) + 1 := by
    rw [hK]; exact Nat.ceil_lt_add_one hlog0
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hKq : (K : ℝ) ^ 2 + 2 * K ≤ q := by rw [hq]; nlinarith
  have hXcard : ((((Finset.univ : Finset ι) ×ˢ P).card : ℕ) : ℝ) =
      Fintype.card ι * P.card := by
    rw [Finset.card_product, Finset.card_univ]
    push_cast
    rfl
  -- each square is bounded by a sum over the levels
  have hpt : ∀ x ∈ (Finset.univ : Finset ι) ×ˢ P,
      (Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2) ^ 2 ≤
        1 + ∑ k ∈ range K, (2 * (k : ℝ) + 3) *
          (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1)
            then (1 : ℝ) else 0) := by
    intro x hx
    have hxP : x.2 ∈ P := (Finset.mem_product.mp hx).2
    obtain ⟨hlt, hge⟩ := log_entry_bounds (w x.1) m x.2 hm (hw1 _) (hcut _ _ hxP)
    have hlayer := sq_le_layer K _ hlt
    rwa [min_eq_left (by nlinarith)] at hlayer
  rw [← Finset.sum_product' (Finset.univ : Finset ι) P
    (fun i p => (Real.log ‖1 + w i ^ p‖ - Real.log 2 / 2) ^ 2)]
  calc ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
        (Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2) ^ 2
      ≤ ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P, (1 + ∑ k ∈ range K, (2 * (k : ℝ) + 3) *
          (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1)
            then (1 : ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = Fintype.card ι * P.card + ∑ k ∈ range K, (2 * (k : ℝ) + 3) *
          ∑ x ∈ (Finset.univ : Finset ι) ×ˢ P,
            (if Real.log ‖1 + w x.1 ^ x.2‖ - Real.log 2 / 2 < -((k : ℝ) + 1)
              then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, mul_one,
          hXcard]
        simp only [Finset.mul_sum]
    _ ≤ Fintype.card ι * P.card + ∑ k ∈ range K, (2 * (k : ℝ) + 3) *
          (Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) +
            (8 + 4 * (7200 * C_LS + 1)) / q)) := by
        gcongr with k hk
        exact hlevel k
    _ = Fintype.card ι * P.card * (1 +
          8 * ∑ k ∈ range K, (2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2)) +
          (8 + 4 * (7200 * C_LS + 1)) * ((∑ k ∈ range K, (2 * (k : ℝ) + 3)) / q)) := by
        have hsplit : ∀ k ∈ range K, (2 * (k : ℝ) + 3) *
            (Fintype.card ι * P.card * (8 * Real.exp (-((k : ℝ) + 1 / 2)) +
              (8 + 4 * (7200 * C_LS + 1)) / q)) =
            Fintype.card ι * P.card * 8 * ((2 * (k : ℝ) + 3) * Real.exp (-((k : ℝ) + 1 / 2))) +
              Fintype.card ι * P.card * (8 + 4 * (7200 * C_LS + 1)) / q *
                (2 * (k : ℝ) + 3) := by
          intro k _
          ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring
    _ ≤ Fintype.card ι * P.card * (1 + 8 * 12 + (8 + 4 * (7200 * C_LS + 1)) * 1) := by
        have h1 := sum_weighted_exp_le K
        have h2 : (∑ k ∈ range K, (2 * (k : ℝ) + 3)) / q ≤ 1 := by
          rw [sum_two_mul_add_three, div_le_one hqpos]
          exact hKq
        gcongr
    _ = (105 + 4 * (7200 * C_LS + 1)) * Fintype.card ι * P.card := by ring

end EquallySpaced
end AngularRank
