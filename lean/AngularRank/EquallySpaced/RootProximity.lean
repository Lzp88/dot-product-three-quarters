import AngularRank.EquallySpaced.Basic

/-!
# Equally spaced directions: values near `-1` and the reflection

A point `w` of the closed unit disk cannot have `w ^ p` and `w ^ q` both very
close to `-1` for two coprime odd exponents unless `w` itself is close to
`-1`. Consequently, for fixed `w`, the alternating sums `altSum w p`, which
satisfy `(1 + w) * altSum w p = 1 + w ^ p` for odd `p`, are of moderate size
for all odd primes `p < M` except at most one. The second half records how the
reflection in the unit circle acts on the quantities that occur.
-/

open scoped ComplexConjugate

namespace AngularRank
namespace EquallySpaced

/-! ### Powers and alternating sums -/

/-- For two points of the closed unit disk, `‖a ^ n - b ^ n‖ ≤ n ‖a - b‖`. -/
theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    have han : ‖a ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha
    calc ‖a ^ (n + 1) - b ^ (n + 1)‖
        = ‖a ^ n * (a - b) + (a ^ n - b ^ n) * b‖ := by rw [h]
      _ ≤ ‖a ^ n‖ * ‖a - b‖ + ‖a ^ n - b ^ n‖ * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖a - b‖ + (n * ‖a - b‖) * 1 := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by
          push_cast
          ring

/-- The alternating sum is a geometric sum with ratio `-w`. -/
theorem one_add_mul_altSum {R : Type*} [Ring R] (w : R) (p : ℕ) :
    (1 + w) * altSum w p = 1 - (-w) ^ p := by
  have h := mul_neg_geom_sum (-w) p
  rw [sub_neg_eq_add] at h
  exact h

/-- For odd `p`, `(1 + w) * altSum w p = 1 + w ^ p`. -/
theorem one_add_mul_altSum_of_odd {R : Type*} [Ring R] (w : R) {p : ℕ} (hp : Odd p) :
    (1 + w) * altSum w p = 1 + w ^ p := by
  rw [one_add_mul_altSum, hp.neg_pow, sub_neg_eq_add]

theorem altSum_succ {R : Type*} [Ring R] (w : R) (n : ℕ) :
    altSum w (n + 1) = altSum w n + (-w) ^ n :=
  Finset.sum_range_succ _ _

theorem altSum_succ' {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    altSum w (n + 1) = 1 - w * altSum w n := by
  unfold altSum
  calc ∑ j ∈ Finset.range (n + 1), (-w) ^ j
      = ∑ j ∈ Finset.range n, (-w) ^ (j + 1) + (-w) ^ 0 := Finset.sum_range_succ' _ _
    _ = ∑ j ∈ Finset.range n, -(w * (-w) ^ j) + 1 := by
        rw [pow_zero]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 1 - w * ∑ j ∈ Finset.range n, (-w) ^ j := by
        rw [Finset.sum_neg_distrib, Finset.mul_sum]
        ring

/-- On the closed unit disk, the alternating sum with `p` terms has norm at most `p`. -/
theorem norm_altSum_le {w : ℂ} (hw : ‖w‖ ≤ 1) (p : ℕ) : ‖altSum w p‖ ≤ p := by
  unfold altSum
  calc ‖∑ j ∈ Finset.range p, (-w) ^ j‖ ≤ ∑ j ∈ Finset.range p, ‖(-w) ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_pow, norm_neg]
        exact pow_le_one₀ (norm_nonneg _) hw
    _ = p := by simp

/-- Near `w = -1` the alternating sum with `p` terms is close to `p`. -/
theorem norm_altSum_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) (p : ℕ) :
    ‖altSum w p - p‖ ≤ p * (p * ‖1 + w‖) := by
  have h : altSum w p - p = ∑ j ∈ Finset.range p, ((-w) ^ j - 1 ^ j) := by
    simp [altSum, Finset.sum_sub_distrib]
  rw [h]
  calc ‖∑ j ∈ Finset.range p, ((-w) ^ j - 1 ^ j)‖
      ≤ ∑ j ∈ Finset.range p, ‖(-w) ^ j - 1 ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range p, ((p : ℝ) * ‖1 + w‖) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := norm_pow_sub_pow_le (a := -w) (b := 1) (by rwa [norm_neg]) (by simp) j
        have h2 : ‖-w - 1‖ = ‖1 + w‖ := by
          rw [← norm_neg]
          congr 1
          ring
        rw [h2] at h1
        have h3 : (j : ℝ) ≤ p := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    _ = p * (p * ‖1 + w‖) := by simp

/-- For coprime positive `p`, `q` there are `1 ≤ a ≤ q` and `b ≤ p` with
`a p = b q + 1`. -/
theorem exists_mul_eq_mul_add_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Nat.Coprime p q) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ q ∧ b ≤ p ∧ a * p = b * q + 1 := by
  rcases Nat.lt_or_ge 1 q with hq1 | hq1
  · obtain ⟨m, hmq, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hpq hq1
    refine ⟨m, p * m / q, ?_, hmq.le, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm
      · exact h
    · have h : p * m / q ≤ p * q / q := Nat.div_le_div_right (Nat.mul_le_mul_left p hmq.le)
      rwa [Nat.mul_div_cancel _ hq] at h
    · have h := Nat.div_add_mod (p * m) q
      rw [hm] at h
      rw [mul_comm m p, mul_comm (p * m / q) q]
      exact h.symm
  · have hq1' : q = 1 := by omega
    subst hq1'
    exact ⟨1, p - 1, one_pos, le_rfl, Nat.sub_le _ _, by omega⟩

/-! ### Powers close to `-1` -/

/-- If `w` lies in the closed unit disk and `w ^ p`, `w ^ q` are within `ε` of
`-1` for coprime odd `p, q < M`, then `w` is within `2 M ε` of `-1`. -/
theorem norm_one_add_lt_of_pow {w : ℂ} (hw : ‖w‖ ≤ 1) {p q M : ℕ} (hp : p < M) (hq : q < M)
    (hpo : Odd p) (hqo : Odd q) (hpq : Nat.Coprime p q) {ε : ℝ}
    (h1 : ‖1 + w ^ p‖ < ε) (h2 : ‖1 + w ^ q‖ < ε) : ‖1 + w‖ < 2 * (M : ℝ) * ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt h1
  obtain ⟨a, b, ha, haq, hbp, hab⟩ := exists_mul_eq_mul_add_one hpo.pos hqo.pos hpq
  have hsign : (-1 : ℂ) ^ a = -(-1) ^ b := by
    calc (-1 : ℂ) ^ a = ((-1) ^ p) ^ a := by rw [hpo.neg_one_pow]
      _ = (-1) ^ (b * q + 1) := by rw [← pow_mul, mul_comm p a, hab]
      _ = -((-1) ^ q) ^ b := by rw [pow_succ, mul_comm b q, pow_mul, mul_neg_one]
      _ = -(-1) ^ b := by rw [hqo.neg_one_pow]
  have hpow : (w ^ p) ^ a = w * (w ^ q) ^ b := by
    rw [← pow_mul, ← pow_mul, mul_comm p a, hab, pow_succ', mul_comm q b]
  have hwp : ‖w ^ p‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  have hwq : ‖w ^ q‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  have hone : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  have hA : ‖(w ^ p) ^ a - (-1) ^ a‖ ≤ a * ‖1 + w ^ p‖ := by
    have h := norm_pow_sub_pow_le hwp hone a
    rwa [sub_neg_eq_add, add_comm (w ^ p) 1] at h
  have hB : ‖(w ^ q) ^ b - (-1) ^ b‖ ≤ b * ‖1 + w ^ q‖ := by
    have h := norm_pow_sub_pow_le hwq hone b
    rwa [sub_neg_eq_add, add_comm (w ^ q) 1] at h
  have hkey : (1 + w) * (-1) ^ b
      = ((w ^ p) ^ a - (-1) ^ a) - w * ((w ^ q) ^ b - (-1) ^ b) := by
    rw [hpow, hsign]
    ring
  have hnorm : ‖1 + w‖ = ‖(1 + w) * (-1) ^ b‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have h3 : (a : ℝ) * ‖1 + w ^ p‖ < a * ε :=
    mul_lt_mul_of_pos_left h1 (by exact_mod_cast ha)
  have h4 : (b : ℝ) * ‖1 + w ^ q‖ ≤ b * ε :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg _)
  have h5 : (a : ℝ) ≤ q := by exact_mod_cast haq
  have h6 : (b : ℝ) ≤ p := by exact_mod_cast hbp
  have h7 : (q : ℝ) < M := by exact_mod_cast hq
  have h8 : (p : ℝ) < M := by exact_mod_cast hp
  calc ‖1 + w‖ = ‖((w ^ p) ^ a - (-1) ^ a) - w * ((w ^ q) ^ b - (-1) ^ b)‖ := by
        rw [hnorm, hkey]
    _ ≤ ‖(w ^ p) ^ a - (-1) ^ a‖ + ‖w‖ * ‖(w ^ q) ^ b - (-1) ^ b‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ a * ‖1 + w ^ p‖ + 1 * (b * ‖1 + w ^ q‖) := by gcongr
    _ < a * ε + 1 * (b * ε) := by linarith
    _ = ((a : ℝ) + b) * ε := by ring
    _ ≤ ((q : ℝ) + p) * ε := by gcongr
    _ < 2 * (M : ℝ) * ε := by
        refine mul_lt_mul_of_pos_right ?_ hε
        linarith

/-- On the closed unit disk, `log ‖altSum w p‖ ≤ log (8 M ^ 3)` for `p < M`. -/
theorem log_norm_altSum_le {w : ℂ} (hw : ‖w‖ ≤ 1) {p M : ℕ} (hp : p < M) :
    Real.log ‖altSum w p‖ ≤ Real.log (8 * (M : ℝ) ^ 3) := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM1 : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  rw [pow_one] at hM1
  rcases eq_or_ne (altSum w p) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by linarith)
  · refine Real.log_le_log (norm_pos_iff.mpr h0) ?_
    have h := norm_altSum_le hw p
    have hpM : (p : ℝ) ≤ M := by exact_mod_cast hp.le
    linarith

/-- For a point `w` of the closed unit disk, at most one odd prime `p < M` has
`log ‖altSum w p‖ < -log (8 M ^ 3)`. -/
theorem altSum_exceptional_unique {w : ℂ} (hw : ‖w‖ ≤ 1) {p q M : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpM : p < M) (hqM : q < M)
    (h1 : Real.log ‖altSum w p‖ < -Real.log (8 * (M : ℝ) ^ 3))
    (h2 : Real.log ‖altSum w q‖ < -Real.log (8 * (M : ℝ) ^ 3)) : p = q := by
  by_contra hne
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  rw [pow_one] at hM1
  have hN : (1 : ℝ) ≤ 8 * (M : ℝ) ^ 3 := by linarith
  have hsmall : ∀ r : ℕ, Real.log ‖altSum w r‖ < -Real.log (8 * (M : ℝ) ^ 3) →
      ‖altSum w r‖ < (8 * (M : ℝ) ^ 3)⁻¹ := by
    intro r hr
    have hlogN : 0 ≤ Real.log (8 * (M : ℝ) ^ 3) := Real.log_nonneg hN
    have hne0 : ‖altSum w r‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at hr
      linarith
    have hpos : 0 < ‖altSum w r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
    rw [← Real.log_inv] at hr
    exact (Real.log_lt_log_iff hpos (by positivity)).mp hr
  have hp' := hsmall p h1
  have hq' := hsmall q h2
  rcases lt_or_ge ‖1 + w‖ (1 / (2 * (M : ℝ) ^ 2)) with hs | hs
  · -- `w` is close to `-1`, so `altSum w p` is close to `p`
    have h3 := norm_altSum_sub_le hw p
    have hpR : (p : ℝ) ≤ M := by exact_mod_cast hpM.le
    have hp0 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h4 : (p : ℝ) * (p * ‖1 + w‖) ≤ M * (M * ‖1 + w‖) := by gcongr
    have h5 : (M : ℝ) * (M * ‖1 + w‖) < M * (M * (1 / (2 * (M : ℝ) ^ 2))) := by gcongr
    have h6 : (M : ℝ) * (M * (1 / (2 * (M : ℝ) ^ 2))) = 1 / 2 := by
      field_simp
    have h7 : ‖(p : ℂ)‖ ≤ ‖altSum w p‖ + ‖altSum w p - p‖ := by
      have h : (p : ℂ) = altSum w p - (altSum w p - p) := by ring
      calc ‖(p : ℂ)‖ = ‖altSum w p - (altSum w p - p)‖ := by rw [← h]
        _ ≤ ‖altSum w p‖ + ‖altSum w p - p‖ := norm_sub_le _ _
    rw [Complex.norm_natCast] at h7
    have h8 : (8 * (M : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    linarith
  · -- `w` is far from `-1`, so `w ^ p` and `w ^ q` are both close to `-1`
    have hw2 : ‖1 + w‖ ≤ 2 := by
      calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 2 := by
          rw [norm_one]
          linarith
    have hpow : ∀ r : ℕ, Odd r → ‖altSum w r‖ < (8 * (M : ℝ) ^ 3)⁻¹ →
        ‖1 + w ^ r‖ < 2 * (8 * (M : ℝ) ^ 3)⁻¹ := by
      intro r hr hlt
      rw [← one_add_mul_altSum_of_odd w hr, norm_mul]
      calc ‖1 + w‖ * ‖altSum w r‖ ≤ 2 * ‖altSum w r‖ := by gcongr
        _ < 2 * (8 * (M : ℝ) ^ 3)⁻¹ := by gcongr
    have h3 := norm_one_add_lt_of_pow hw hpM hqM hpo hqo hcop (hpow p hpo hp') (hpow q hqo hq')
    have h4 : 2 * (M : ℝ) * (2 * (8 * (M : ℝ) ^ 3)⁻¹) = 1 / (2 * (M : ℝ) ^ 2) := by
      field_simp
      ring
    rw [h4] at h3
    exact absurd h3 (not_lt.mpr hs)

/-! ### The reflection in the unit circle -/

theorem reflect_of_le {x : ℂ} (h : ‖x‖ ≤ 1) : reflect x = x :=
  if_pos h

theorem reflect_of_lt {x : ℂ} (h : 1 < ‖x‖) : reflect x = (conj x)⁻¹ :=
  if_neg (not_le.mpr h)

/-- The reflection of a nonzero number is nonzero. -/
theorem reflect_ne_zero {x : ℂ} (hx : x ≠ 0) : reflect x ≠ 0 := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rwa [reflect_of_le h]
  · rw [reflect_of_lt h]
    exact inv_ne_zero ((map_ne_zero _).mpr hx)

/-- The reflection takes values in the closed unit disk. -/
theorem norm_reflect_le_one {x : ℂ} (hx : x ≠ 0) : ‖reflect x‖ ≤ 1 := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rwa [reflect_of_le h]
  · rw [reflect_of_lt h, norm_inv, Complex.norm_conj]
    exact (inv_le_one₀ (norm_pos_iff.mpr hx)).mpr h.le

/-- `-log ‖reflect x‖ = |log ‖x‖|`. -/
theorem neg_log_norm_reflect {x : ℂ} (hx : x ≠ 0) :
    -Real.log ‖reflect x‖ = |Real.log ‖x‖| := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [reflect_of_le h, abs_of_nonpos (Real.log_nonpos (norm_nonneg _) h)]
  · rw [reflect_of_lt h, norm_inv, Complex.norm_conj, Real.log_inv, neg_neg,
      abs_of_nonneg ((Real.log_nonneg_iff (norm_pos_iff.mpr hx)).mpr h.le)]

/-- Reversing the order of summation: `altSum x⁻¹ (n + 1) * x ^ n` is
`(-1) ^ n * altSum x (n + 1)`. -/
theorem altSum_inv_mul_pow {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    altSum x⁻¹ (n + 1) * x ^ n = (-1) ^ n * altSum x (n + 1) := by
  induction n with
  | zero => simp [altSum]
  | succ n ih =>
    have h : (-x⁻¹) ^ (n + 1) * x ^ (n + 1) = (-1) ^ (n + 1) := by
      rw [← mul_pow, neg_mul, inv_mul_cancel₀ hx]
    calc altSum x⁻¹ (n + 1 + 1) * x ^ (n + 1)
        = altSum x⁻¹ (n + 1) * x ^ n * x + (-x⁻¹) ^ (n + 1) * x ^ (n + 1) := by
          rw [altSum_succ x⁻¹ (n + 1)]
          ring
      _ = (-1) ^ n * altSum x (n + 1) * x + (-1) ^ (n + 1) := by rw [ih, h]
      _ = (-1) ^ (n + 1) * altSum x (n + 1 + 1) := by
          rw [altSum_succ' x (n + 1)]
          ring

theorem norm_altSum_inv {x : ℂ} (hx : x ≠ 0) (p : ℕ) :
    ‖altSum x⁻¹ p‖ = ‖altSum x p‖ / ‖x‖ ^ (p - 1) := by
  rcases p with _ | n
  · simp [altSum]
  · have h := congrArg norm (altSum_inv_mul_pow hx n)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
    rw [Nat.add_sub_cancel, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
    exact h

theorem altSum_conj (w : ℂ) (p : ℕ) : altSum (conj w) p = conj (altSum w p) := by
  simp [altSum, map_sum]

/-- The alternating sum at the reflected point. -/
theorem norm_altSum_reflect {x : ℂ} (hx : x ≠ 0) (p : ℕ) :
    ‖altSum (reflect x) p‖ = ‖altSum x p‖ / max 1 ‖x‖ ^ (p - 1) := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [reflect_of_le h, max_eq_left h, one_pow, div_one]
  · rw [reflect_of_lt h, max_eq_right h.le, ← map_inv₀, altSum_conj, Complex.norm_conj,
      norm_altSum_inv hx]

/-- The quantity `1 + x ^ p` at the reflected point. -/
theorem norm_one_add_reflect_pow {x : ℂ} (hx : x ≠ 0) (p : ℕ) :
    ‖1 + reflect x ^ p‖ = ‖1 + x ^ p‖ / max 1 ‖x‖ ^ p := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [reflect_of_le h, max_eq_left h, one_pow, div_one]
  · rw [reflect_of_lt h, max_eq_right h.le]
    have hc : conj x ≠ 0 := (map_ne_zero _).mpr hx
    have h1 : 1 + ((conj x)⁻¹) ^ p = conj ((1 + x ^ p) / x ^ p) := by
      rw [map_div₀, map_add, map_one, map_pow, eq_div_iff (pow_ne_zero _ hc), add_mul, one_mul,
        ← mul_pow, inv_mul_cancel₀ hc, one_pow, add_comm]
    rw [h1, Complex.norm_conj, norm_div, norm_pow]

/-- `‖1 - a conj b‖² - ‖a - b‖² = (1 - ‖a‖²) (1 - ‖b‖²)`. -/
theorem norm_one_sub_mul_conj_sq (a b : ℂ) :
    ‖1 - a * conj b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem norm_sub_le_norm_one_sub_mul_conj {a b : ℂ}
    (h : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) : ‖a - b‖ ≤ ‖1 - a * conj b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have h1 := norm_one_sub_mul_conj_sq a b
  linarith

/-- The distance of two points, normalized by their sizes outside the unit
disk, is at most `‖1 - x' conj y'‖` for the reflected points `x'`, `y'`. -/
theorem norm_sub_div_le_norm_one_sub_reflect {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x - y‖ / (max 1 ‖x‖ * max 1 ‖y‖) ≤
      ‖1 - reflect x * starRingEnd ℂ (reflect y)‖ := by
  have hxc : conj x ≠ 0 := (map_ne_zero _).mpr hx
  have hyc : conj y ≠ 0 := (map_ne_zero _).mpr hy
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1 <;> rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · -- both points in the closed unit disk
    rw [reflect_of_le hx1, reflect_of_le hy1, max_eq_left hx1, max_eq_left hy1, mul_one,
      div_one]
    refine norm_sub_le_norm_one_sub_mul_conj (mul_nonneg ?_ ?_)
    · exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx1)
    · exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hy1)
  · -- `x` inside, `y` outside
    rw [reflect_of_le hx1, reflect_of_lt hy1, max_eq_left hx1, max_eq_right hy1.le, one_mul,
      map_inv₀, Complex.conj_conj]
    have h : 1 - x * y⁻¹ = (y - x) / y := by
      field_simp
    rw [h, norm_div, norm_sub_rev]
  · -- `x` outside, `y` inside
    rw [reflect_of_lt hx1, reflect_of_le hy1, max_eq_right hx1.le, max_eq_left hy1, mul_one]
    have h : 1 - (conj x)⁻¹ * conj y = conj ((x - y) / x) := by
      rw [map_div₀, map_sub]
      field_simp
    rw [h, Complex.norm_conj, norm_div]
  · -- both points outside
    rw [reflect_of_lt hx1, reflect_of_lt hy1, max_eq_right hx1.le, max_eq_right hy1.le,
      map_inv₀, Complex.conj_conj]
    have h : 1 - (conj x)⁻¹ * y⁻¹ = -(1 - y * conj x) / (conj x * y) := by
      field_simp
      ring
    rw [h, norm_div, norm_neg, norm_mul, Complex.norm_conj]
    have h2 : ‖x - y‖ ≤ ‖1 - y * conj x‖ := by
      rw [norm_sub_rev]
      refine norm_sub_le_norm_one_sub_mul_conj (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
      · exact sub_nonpos.mpr (one_le_pow₀ hy1.le)
      · exact sub_nonpos.mpr (one_le_pow₀ hx1.le)
    gcongr

end EquallySpaced
end AngularRank
