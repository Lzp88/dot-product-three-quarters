import AngularRank.EquallySpaced.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Equally spaced directions: places of a number field

The product formula written with the complex embeddings, the two parts of the
height, and the behaviour of the alternating sums `altSum z p` at a finite
place: where `|z|_v ≠ 1` their absolute value is `max(1, |z|_v) ^ (p - 1)`,
and where `|z|_v = 1` at most one odd prime `p` gives a value below one.
-/

namespace AngularRank
namespace EquallySpaced

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

/-! ### Elementary properties of a finite place -/

/-- A finite place satisfies the ultrametric inequality. -/
private theorem place_isNonarchimedean (v : FinitePlace K) :
    IsNonarchimedean (v : K → ℝ) :=
  fun a b => FinitePlace.add_le v a b

/-- The ultrametric inequality for a difference. -/
private theorem place_sub_le (v : FinitePlace K) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg, ← map_neg_eq_map v y]
  exact FinitePlace.add_le v x (-y)

/-- Natural numbers have absolute value at most one at a finite place. -/
private theorem place_natCast_le_one (v : FinitePlace K) (n : ℕ) : v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (place_isNonarchimedean v)

/-- Integers have absolute value at most one at a finite place. -/
private theorem place_intCast_le_one (v : FinitePlace K) (n : ℤ) : v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (place_isNonarchimedean v)

/-- The ultrametric inequality for a finite sum. -/
private theorem place_sum_le (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The logarithm of a place value vanishes where the value is one. -/
private theorem support_log_place_subset (x : K) :
    (Function.support fun v : FinitePlace K => Real.log (v x)) ⊆
      Function.mulSupport fun v : FinitePlace K => v x := by
  intro v hv hv1
  have hv1' : v x = 1 := hv1
  exact hv (show Real.log (v x) = 0 by rw [hv1', Real.log_one])

/-- The positive logarithm of a place value vanishes where the value is one. -/
private theorem support_posLog_place_subset (x : K) :
    (Function.support fun v : FinitePlace K => Real.posLog (v x)) ⊆
      Function.mulSupport fun v : FinitePlace K => v x := by
  intro v hv hv1
  have hv1' : v x = 1 := hv1
  exact hv (show Real.posLog (v x) = 0 by rw [hv1', Real.posLog_one])

/-! ### The product formula -/

/-- The product of the absolute values of the conjugates of `x` is the absolute
value of its norm. -/
private theorem prod_norm_embedding (x : K) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f x‖)
    (fun φ => ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

/-- The product formula with the complex embeddings: for `x ≠ 0` the sum of
`log |σ x|` over the embeddings `σ` and of `log |x|_v` over the finite places
`v` is zero. -/
theorem sum_log_embedding_add_finsum_log_place {x : K} (hx : x ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ x‖ + ∑ᶠ v : FinitePlace K, Real.log (v x) = 0 := by
  classical
  have hσ : ∑ σ : K →+* ℂ, Real.log ‖σ x‖ = Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
    rw [← prod_norm_embedding, Real.log_prod]
    intro σ _
    exact norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hx)
  have hv : ∑ᶠ v : FinitePlace K, Real.log (v x) =
      -Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
    let s := (FinitePlace.hasFiniteMulSupport hx).toFinset
    have hs : (Function.mulSupport fun v : FinitePlace K => v x) ⊆ s :=
      fun _ hv => (FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr hv
    have hp := congrArg Real.log (FinitePlace.prod_eq_inv_abs_norm hx)
    rw [finprod_eq_prod_of_mulSupport_subset _ hs,
      Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne'), Rat.cast_inv,
      Rat.cast_abs, Real.log_inv] at hp
    rw [finsum_eq_sum_of_support_subset _ ((support_log_place_subset x).trans hs), hp]
  rw [hσ, hv, add_neg_cancel]

/-- For `x ≠ 0` only finitely many finite places `v` have `log |x|_v ≠ 0`. -/
theorem finite_support_log_place {x : K} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.log (v x)).Finite :=
  (FinitePlace.hasFiniteMulSupport hx).subset (support_log_place_subset x)

/-- For `z ≠ 0` only finitely many finite places `v` have `log⁺ |z|_v ≠ 0`. -/
theorem finite_support_posLog_place {z : K} (hz : z ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.posLog (v z)).Finite :=
  (FinitePlace.hasFiniteMulSupport hz).subset (support_posLog_place_subset z)

/-- The archimedean part of the height is nonnegative. -/
theorem archHeight_nonneg (z : K) : 0 ≤ archHeight z :=
  Finset.sum_nonneg fun _ _ => Real.posLog_nonneg

/-- The nonarchimedean part of the height is nonnegative. -/
theorem finHeight_nonneg (z : K) : 0 ≤ finHeight z :=
  finsum_nonneg fun _ => Real.posLog_nonneg

/-- For `z ≠ 0` the sum of `|log |σ z||` over the complex embeddings `σ` is at
most twice the sum over all places of `log⁺ |z|_v`. -/
theorem sum_abs_log_embedding_le {z : K} (hz : z ≠ 0) :
    ∑ σ : K →+* ℂ, |Real.log ‖σ z‖| ≤ 2 * heightSum z := by
  classical
  have habs : ∀ t : ℝ, |t| = 2 * max 0 t - t := by
    intro t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_nonpos h, max_eq_left h]; ring
  have h1 : ∑ σ : K →+* ℂ, |Real.log ‖σ z‖| =
      2 * archHeight z - ∑ σ : K →+* ℂ, Real.log ‖σ z‖ := by
    unfold archHeight
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => habs _
  have h2 := sum_log_embedding_add_finsum_log_place hz
  have h3 : ∑ᶠ v : FinitePlace K, Real.log (v z) ≤ finHeight z := by
    let s := (FinitePlace.hasFiniteMulSupport hz).toFinset
    have hs : (Function.mulSupport fun v : FinitePlace K => v z) ⊆ s :=
      fun _ hv => (FinitePlace.hasFiniteMulSupport hz).mem_toFinset.mpr hv
    unfold finHeight
    rw [finsum_eq_sum_of_support_subset _ ((support_log_place_subset z).trans hs),
      finsum_eq_sum_of_support_subset _ ((support_posLog_place_subset z).trans hs)]
    exact Finset.sum_le_sum fun v _ => le_max_right _ _
  have h4 := finHeight_nonneg z
  unfold heightSum
  linarith

/-! ### Alternating sums at a finite place -/

private theorem altSum_succ {R : Type*} [Ring R] (z : R) (n : ℕ) :
    altSum z (n + 1) = altSum z n + (-z) ^ n :=
  Finset.sum_range_succ _ _

private theorem place_altSum_succ_of_ne_one (v : FinitePlace K) {z : K} (hv : v z ≠ 1)
    (n : ℕ) : v (altSum z (n + 1)) = max 1 (v z) ^ n := by
  induction n with
  | zero => simp [altSum]
  | succ n ih =>
    rw [altSum_succ z (n + 1)]
    have hpow : v ((-z) ^ (n + 1)) = v z ^ (n + 1) := by rw [map_pow, map_neg_eq_map]
    rcases lt_or_gt_of_ne hv with h | h
    · have hm : max 1 (v z) = 1 := max_eq_left h.le
      rw [hm, one_pow] at ih ⊢
      have hlt : v ((-z) ^ (n + 1)) < v (altSum z (n + 1)) := by
        rw [ih, hpow]
        exact pow_lt_one₀ (apply_nonneg v z) h (Nat.succ_ne_zero n)
      rw [IsNonarchimedean.add_eq_left_of_lt (place_isNonarchimedean v) hlt, ih]
    · have hm : max 1 (v z) = v z := max_eq_right h.le
      rw [hm] at ih ⊢
      have hlt : v (altSum z (n + 1)) < v ((-z) ^ (n + 1)) := by
        rw [ih, hpow]
        exact pow_lt_pow_right₀ h (Nat.lt_succ_self n)
      rw [IsNonarchimedean.add_eq_right_of_lt (place_isNonarchimedean v) hlt, hpow]

/-- At a finite place `v` with `|z|_v ≠ 1`, the alternating sum with `p ≥ 1`
terms has absolute value `max(1, |z|_v) ^ (p - 1)`. -/
theorem place_altSum_of_ne_one (v : FinitePlace K) {z : K} (hv : v z ≠ 1) {p : ℕ}
    (hp : 0 < p) : v (altSum z p) = max 1 (v z) ^ (p - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact place_altSum_succ_of_ne_one v hv n

/-- At a finite place `v` with `|z|_v = 1`, the alternating sums have absolute
value at most one. -/
theorem place_altSum_le_one (v : FinitePlace K) {z : K} (hv : v z = 1) (p : ℕ) :
    v (altSum z p) ≤ 1 := by
  unfold altSum
  refine place_sum_le v _ _ zero_le_one fun j _ => ?_
  rw [map_pow, map_neg_eq_map, hv, one_pow]

/-- An element `x` with `|x - 1|_v < 1` has `|x|_v ≤ 1`. -/
private theorem place_le_one_of_sub_one_lt (v : FinitePlace K) {x : K}
    (hx : v (x - 1) < 1) : v x ≤ 1 := by
  have h := FinitePlace.add_le v (x - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact h.trans (max_le hx.le le_rfl)

/-- The elements `x` with `|x - 1|_v < 1` are closed under multiplication. -/
private theorem place_mul_sub_one_lt (v : FinitePlace K) {x y : K}
    (hx : v (x - 1) < 1) (hy : v (y - 1) < 1) : v (x * y - 1) < 1 := by
  have h : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [h]
  refine (FinitePlace.add_le v _ _).trans_lt (max_lt ?_ hx)
  rw [map_mul]
  calc v x * v (y - 1) ≤ 1 * v (y - 1) :=
        mul_le_mul_of_nonneg_right (place_le_one_of_sub_one_lt v hx) (apply_nonneg v _)
    _ < 1 := by rwa [one_mul]

/-- The elements `x` with `|x - 1|_v < 1` are closed under powers. -/
private theorem place_pow_sub_one_lt (v : FinitePlace K) {x : K}
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact place_mul_sub_one_lt v ih hx

/-- For `|w|_v = 1` and coprime `p`, `q`, the geometric sums of `w` with `p`
and with `q` terms cannot both have absolute value below one. -/
private theorem place_geom_sum_private (v : FinitePlace K) {w : K} (hw : v w = 1)
    {p q : ℕ} (hpq : Nat.Coprime p q) (hq : 1 < q)
    (h1 : v (∑ j ∈ Finset.range p, w ^ j) < 1)
    (h2 : v (∑ j ∈ Finset.range q, w ^ j) < 1) : False := by
  have hw1 : v (w - 1) ≤ 1 :=
    (place_sub_le v w 1).trans (max_le hw.le (map_one v).le)
  have key : ∀ n : ℕ, v (∑ j ∈ Finset.range n, w ^ j) < 1 → v (w ^ n - 1) < 1 := by
    intro n hn
    rw [← geom_sum_mul w n, map_mul]
    calc v (∑ j ∈ Finset.range n, w ^ j) * v (w - 1)
        ≤ v (∑ j ∈ Finset.range n, w ^ j) * 1 :=
          mul_le_mul_of_nonneg_left hw1 (apply_nonneg v _)
      _ < 1 := by rwa [mul_one]
  have hP := key p h1
  have hQ := key q h2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hpq hq
  have hab : p * a = q * (p * a / q) + 1 := by
    have h := Nat.div_add_mod (p * a) q
    rw [ha] at h
    exact h.symm
  generalize p * a / q = b at hab
  have hY : v (w ^ (p * a) - 1) < 1 := by
    rw [pow_mul]
    exact place_pow_sub_one_lt v hP a
  have hX : v (w ^ (q * b) - 1) < 1 := by
    rw [pow_mul]
    exact place_pow_sub_one_lt v hQ b
  have hwP : v (w - 1) < 1 := by
    have h : w - 1 = (w ^ (p * a) - 1) - w * (w ^ (q * b) - 1) := by
      rw [hab, pow_succ]
      ring
    rw [h]
    refine (place_sub_le v _ _).trans_lt (max_lt hY ?_)
    rwa [map_mul, hw, one_mul]
  have hsum : ∀ n : ℕ, v (∑ j ∈ Finset.range n, w ^ j - (n : K)) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : ∑ j ∈ Finset.range (n + 1), w ^ j - ((n + 1 : ℕ) : K) =
          (∑ j ∈ Finset.range n, w ^ j - (n : K)) + (w ^ n - 1) := by
        rw [Finset.sum_range_succ]
        push_cast
        ring
      rw [h]
      exact (FinitePlace.add_le v _ _).trans_lt (max_lt ih (place_pow_sub_one_lt v hwP n))
  have hcast : ∀ n : ℕ, v (∑ j ∈ Finset.range n, w ^ j) < 1 → v (n : K) < 1 := by
    intro n hn
    have h : (n : K) =
        ∑ j ∈ Finset.range n, w ^ j - (∑ j ∈ Finset.range n, w ^ j - (n : K)) := by
      ring
    rw [h]
    exact (place_sub_le v _ _).trans_lt (max_lt hn (hsum n))
  have hvp := hcast p h1
  have hvq := hcast q h2
  have hK : (1 : K) = (p : K) * (a : K) - (q : K) * (b : K) := by
    have h := congrArg (Nat.cast : ℕ → K) hab
    push_cast at h
    rw [h]
    ring
  have hone : v (1 : K) < 1 := by
    rw [hK]
    refine (place_sub_le v _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      calc v (p : K) * v (a : K) ≤ v (p : K) * 1 :=
            mul_le_mul_of_nonneg_left (place_natCast_le_one v a) (apply_nonneg v _)
        _ < 1 := by rwa [mul_one]
    · rw [map_mul]
      calc v (q : K) * v (b : K) ≤ v (q : K) * 1 :=
            mul_le_mul_of_nonneg_left (place_natCast_le_one v b) (apply_nonneg v _)
        _ < 1 := by rwa [mul_one]
  rw [map_one] at hone
  exact lt_irrefl _ hone

set_option linter.unusedVariables false in
/-- At a finite place `v` with `|z|_v = 1`, the alternating sums for two
distinct odd primes cannot both have absolute value below one. (The proof
does not use that the primes are odd.) -/
theorem place_altSum_private (v : FinitePlace K) {z : K} (hv : v z = 1) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (h1 : v (altSum z p) < 1) (h2 : v (altSum z q) < 1) : False :=
  place_geom_sum_private v (w := -z) (by rw [map_neg_eq_map, hv])
    ((Nat.coprime_primes hp hq).mpr hpq) hq.one_lt h1 h2

/-- The value at `z` of a polynomial `h` with integer coefficients has
absolute value at most `max(1, |z|_v) ^ deg h` at a finite place `v`. -/
theorem place_aeval_le (v : FinitePlace K) (z : K) (h : ℤ[X]) :
    v (aeval z h) ≤ max 1 (v z) ^ h.natDegree := by
  have hM : (1 : ℝ) ≤ max 1 (v z) := le_max_left _ _
  rw [aeval_eq_sum_range]
  refine place_sum_le v _ _ (by positivity) fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow, eq_intCast]
  have h2 : v z ^ i ≤ max 1 (v z) ^ h.natDegree :=
    calc v z ^ i ≤ max 1 (v z) ^ i :=
          pow_le_pow_left₀ (apply_nonneg v z) (le_max_right _ _) i
      _ ≤ max 1 (v z) ^ h.natDegree :=
          pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  calc v ((h.coeff i : ℤ) : K) * v z ^ i ≤ 1 * max 1 (v z) ^ h.natDegree :=
        mul_le_mul (place_intCast_le_one v _) h2 (by positivity) zero_le_one
    _ = max 1 (v z) ^ h.natDegree := one_mul _

set_option linter.unusedVariables false in
/-- The sum of the `p`-th column of the table used for large height: the sum
over the complex embeddings and over a finite set `F` of finite places,
containing the supports, of `log |altSum z p|_v - (p - 1) log⁺ |z|_v` equals
`-(p - 1)` times the sum over all places of `log⁺ |z|_v`. (The proof does not
use `z ≠ 0`.) -/
theorem column_sum_altSum {z : K} (hz : z ≠ 0) {p : ℕ} (hA : altSum z p ≠ 0)
    (F : Finset (FinitePlace K))
    (hF1 : (Function.support fun v : FinitePlace K => Real.log (v (altSum z p))) ⊆ F)
    (hF2 : (Function.support fun v : FinitePlace K => Real.posLog (v z)) ⊆ F) :
    ∑ σ : K →+* ℂ, (Real.log ‖σ (altSum z p)‖ - ((p : ℝ) - 1) * Real.posLog ‖σ z‖) +
      ∑ v ∈ F, (Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z)) =
      -(((p : ℝ) - 1) * heightSum z) := by
  have h1 := sum_log_embedding_add_finsum_log_place hA
  rw [finsum_eq_sum_of_support_subset _ hF1] at h1
  have h2 : finHeight z = ∑ v ∈ F, Real.posLog (v z) :=
    finsum_eq_sum_of_support_subset _ hF2
  unfold heightSum archHeight
  rw [h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination h1

end EquallySpaced
end AngularRank
