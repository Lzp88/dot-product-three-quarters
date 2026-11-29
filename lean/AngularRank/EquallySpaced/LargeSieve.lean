import AngularRank.EquallySpaced.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Norm

/-!
# Equally spaced directions: a large sieve inequality

For `δ`-separated points `u_i` of the unit circle, `δ > 0`, and coefficients
`b_j` supported on frequencies `0 ≤ j ≤ N`, where `N ≥ 1`, the sum of
`|Σ_j b_j u_i ^ j|²` over the points is at most a constant times
`(N + 1 / (N δ²) + |ι| / N) Σ |b_j|²`.

The proof goes through the dual inequality
`Σ_{j ≤ N} |Σ_i a_i u_i ^ j|² ≤ B Σ_i |a_i|²`, which is obtained from a Fejér
kernel: the sum over `j` is dominated by a sum over pairs `(b, b')` of
exponents below `2 N`, whose Gram kernel is `|Σ_{b < 2N} v ^ b|²` with
`v = u_i conj(u_{i'})`. On the diagonal this kernel is `4 N²`. For `i ≠ i'` it
is at most `4 / |u_i - u_{i'}|²`, and the sum of these numbers over the points
`u_{i'} ≠ u_i` is controlled by the separation.
-/

namespace AngularRank
namespace EquallySpaced

open Finset
open scoped ComplexConjugate

/-- For two points `(x, y)`, `(x', y')` of the unit circle with `x, x' > 3/4`
the horizontal distance is at most the vertical distance. -/
theorem largeSieve_re_sub_sq_le {x y x' y' : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (h' : x' ^ 2 + y' ^ 2 = 1) (hx : 3 / 4 < x) (hx' : 3 / 4 < x') :
    (x - x') ^ 2 ≤ (y - y') ^ 2 := by
  have hy : |y| < x := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  have hy' : |y'| < x' := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  have hs : (y + y') ^ 2 ≤ (x + x') ^ 2 := by
    apply sq_le_sq'
    · have h1 := neg_abs_le y
      have h2 := neg_abs_le y'
      linarith
    · have h1 := le_abs_self y
      have h2 := le_abs_self y'
      linarith
  have hpos : 0 < (x + x') ^ 2 := by positivity
  have hprod : (x - x') * (x + x') = -((y - y') * (y + y')) := by
    linear_combination h - h'
  have key : (x - x') ^ 2 * (x + x') ^ 2 = (y - y') ^ 2 * (y + y') ^ 2 := by
    calc (x - x') ^ 2 * (x + x') ^ 2 = ((x - x') * (x + x')) ^ 2 := by ring
      _ = ((y - y') * (y + y')) ^ 2 := by rw [hprod]; ring
      _ = (y - y') ^ 2 * (y + y') ^ 2 := by ring
  have hle : (x - x') ^ 2 * (x + x') ^ 2 ≤ (y - y') ^ 2 * (x + x') ^ 2 := by
    rw [key]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  exact le_of_mul_le_mul_right hle hpos

/-- Real and imaginary parts of a complex number of norm one. -/
theorem largeSieve_re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  nlinarith

/-- For two points of the unit circle with real part `> 3/4`, the distance is
at most `√2` times the difference of the imaginary parts. -/
theorem largeSieve_norm_sub_sq_le {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (hx : 3 / 4 < z.re) (hx' : 3 / 4 < z'.re) :
    ‖z - z'‖ ^ 2 ≤ 2 * (z.im - z'.im) ^ 2 := by
  have h := largeSieve_re_sub_sq_le (largeSieve_re_sq_add_im_sq hz)
    (largeSieve_re_sq_add_im_sq hz') hx hx'
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- Points of the unit circle in the sector `re > 3/4`, `im ≥ 0`, pairwise
`δ`-separated and at distance at least `δ` from `1`: the sum of the inverse
squares of their distances to `1` is at most `8 / δ²`. -/
theorem largeSieve_near_sum {κ : Type*} (t : Finset κ) (w : κ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ k ∈ t, ‖w k‖ = 1) (hre : ∀ k ∈ t, 3 / 4 < (w k).re)
    (him : ∀ k ∈ t, 0 ≤ (w k).im) (h1 : ∀ k ∈ t, δ ≤ ‖w k - 1‖)
    (hsep : ∀ k ∈ t, ∀ l ∈ t, k ≠ l → δ ≤ ‖w k - w l‖) :
    ∑ k ∈ t, (‖w k - 1‖ ^ 2)⁻¹ ≤ 8 / δ ^ 2 := by
  classical
  set n : κ → ℕ := fun k => ⌊2 * (w k).im / δ⌋₊ with hn
  have hy : ∀ k ∈ t, δ / 2 ≤ (w k).im := by
    intro k hk
    have h := largeSieve_norm_sub_sq_le (hw k hk) (by simp : ‖(1 : ℂ)‖ = 1) (hre k hk)
      (by norm_num)
    simp only [Complex.one_im, sub_zero] at h
    have h' : δ ^ 2 ≤ ‖w k - 1‖ ^ 2 := pow_le_pow_left₀ hδ.le (h1 k hk) 2
    have h0 := him k hk
    nlinarith
  have hfl : ∀ k ∈ t, (n k : ℝ) * δ ≤ 2 * (w k).im := by
    intro k hk
    have h0 := him k hk
    have h : (n k : ℝ) ≤ 2 * (w k).im / δ := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hδ] at h
  have hfu : ∀ k, 2 * (w k).im < ((n k : ℝ) + 1) * δ := by
    intro k
    have h : 2 * (w k).im / δ < (n k : ℝ) + 1 := Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hδ] at h
  have hn1 : ∀ k ∈ t, 1 ≤ n k := by
    intro k hk
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hδ]
    linarith [hy k hk]
  have hinj : Set.InjOn n (t : Set κ) := by
    intro k hk l hl hkl
    by_contra hne
    have hkl' : (n k : ℝ) = n l := by exact_mod_cast hkl
    have hk1 := hfu k
    have hl1 := hfu l
    have hk2 := hfl k hk
    have hl2 := hfl l hl
    rw [hkl'] at hk1 hk2
    have hsq : ((w k).im - (w l).im) ^ 2 < (δ / 2) ^ 2 := by
      apply sq_lt_sq' <;> linarith
    have h := largeSieve_norm_sub_sq_le (hw k hk) (hw l hl) (hre k hk) (hre l hl)
    have h' : δ ^ 2 ≤ ‖w k - w l‖ ^ 2 := pow_le_pow_left₀ hδ.le (hsep k hk l hl hne) 2
    nlinarith
  have hterm : ∀ k ∈ t, (‖w k - 1‖ ^ 2)⁻¹ ≤ 4 / δ ^ 2 * ((n k : ℝ) ^ 2)⁻¹ := by
    intro k hk
    have hnpos : (0 : ℝ) < n k := by exact_mod_cast hn1 k hk
    have hnle : (n k : ℝ) * δ / 2 ≤ (w k).im := by linarith [hfl k hk]
    have hlow : ((n k : ℝ) * δ / 2) ^ 2 ≤ ‖w k - 1‖ ^ 2 := by
      have h2 : ((n k : ℝ) * δ / 2) ^ 2 ≤ (w k).im ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnle 2
      have h3 : (w k).im ^ 2 ≤ ‖w k - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        nlinarith [sq_nonneg ((w k).re - 1)]
      linarith
    have hpos : 0 < ((n k : ℝ) * δ / 2) ^ 2 := by positivity
    calc (‖w k - 1‖ ^ 2)⁻¹ ≤ (((n k : ℝ) * δ / 2) ^ 2)⁻¹ := inv_anti₀ hpos hlow
      _ = 4 / δ ^ 2 * ((n k : ℝ) ^ 2)⁻¹ := by
          field_simp
          norm_num
  calc ∑ k ∈ t, (‖w k - 1‖ ^ 2)⁻¹ ≤ ∑ k ∈ t, 4 / δ ^ 2 * ((n k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = 4 / δ ^ 2 * ∑ m ∈ t.image n, ((m : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ 4 / δ ^ 2 * 2 := by
        gcongr
        calc ∑ m ∈ t.image n, ((m : ℝ) ^ 2)⁻¹
            ≤ ∑ m ∈ Finset.Ioo 0 ((t.image n).sup id + 1), ((m : ℝ) ^ 2)⁻¹ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm
                rw [Finset.mem_Ioo]
                refine ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
                exact hn1 k hk
              · intros
                positivity
          _ ≤ 2 / (((0 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 0 _
          _ = 2 := by norm_num
    _ = 8 / δ ^ 2 := by ring

/-- Points of the unit circle, pairwise `δ`-separated and at distance at least
`δ` from `1`: the sum of the inverse squares of their distances to `1` is at
most `16 / δ² + 2 · (number of points)`. -/
theorem largeSieve_neighbour_sum {κ : Type*} (s : Finset κ) (w : κ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ k ∈ s, ‖w k‖ = 1) (h1 : ∀ k ∈ s, δ ≤ ‖w k - 1‖)
    (hsep : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → δ ≤ ‖w k - w l‖) :
    ∑ k ∈ s, (‖w k - 1‖ ^ 2)⁻¹ ≤ 16 / δ ^ 2 + 2 * (s.card : ℝ) := by
  classical
  set near : Finset κ := s.filter fun k => 3 / 4 < (w k).re with hnear
  have hnear_mem : ∀ k ∈ near, k ∈ s ∧ 3 / 4 < (w k).re := by
    intro k hk
    simpa [hnear] using hk
  -- the points with nonnegative imaginary part
  have hA : ∑ k ∈ near.filter (fun k => 0 ≤ (w k).im), (‖w k - 1‖ ^ 2)⁻¹ ≤ 8 / δ ^ 2 := by
    apply largeSieve_near_sum _ w hδ
    · intro k hk
      exact hw k (hnear_mem k (Finset.mem_filter.mp hk).1).1
    · intro k hk
      exact (hnear_mem k (Finset.mem_filter.mp hk).1).2
    · intro k hk
      exact (Finset.mem_filter.mp hk).2
    · intro k hk
      exact h1 k (hnear_mem k (Finset.mem_filter.mp hk).1).1
    · intro k hk l hl hkl
      exact hsep k (hnear_mem k (Finset.mem_filter.mp hk).1).1 l
        (hnear_mem l (Finset.mem_filter.mp hl).1).1 hkl
  -- the points with negative imaginary part, after complex conjugation
  have hB : ∑ k ∈ near.filter (fun k => ¬ 0 ≤ (w k).im), (‖w k - 1‖ ^ 2)⁻¹ ≤ 8 / δ ^ 2 := by
    have hconj : ∀ z z' : ℂ, ‖conj z - conj z'‖ = ‖z - z'‖ := by
      intro z z'
      rw [← map_sub, Complex.norm_conj]
    have h := largeSieve_near_sum (near.filter fun k => ¬ 0 ≤ (w k).im) (fun k => conj (w k)) hδ
      (by
        intro k hk
        rw [Complex.norm_conj]
        exact hw k (hnear_mem k (Finset.mem_filter.mp hk).1).1)
      (by
        intro k hk
        rw [Complex.conj_re]
        exact (hnear_mem k (Finset.mem_filter.mp hk).1).2)
      (by
        intro k hk
        rw [Complex.conj_im]
        have := (Finset.mem_filter.mp hk).2
        linarith)
      (by
        intro k hk
        have := hconj (w k) 1
        rw [map_one] at this
        rw [this]
        exact h1 k (hnear_mem k (Finset.mem_filter.mp hk).1).1)
      (by
        intro k hk l hl hkl
        rw [hconj]
        exact hsep k (hnear_mem k (Finset.mem_filter.mp hk).1).1 l
          (hnear_mem l (Finset.mem_filter.mp hl).1).1 hkl)
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hconj (w k) 1
    rw [map_one] at this
    rw [this]
  -- the points with real part at most `3/4`
  have hC : ∑ k ∈ s.filter (fun k => ¬ 3 / 4 < (w k).re), (‖w k - 1‖ ^ 2)⁻¹
      ≤ 2 * (s.card : ℝ) := by
    calc ∑ k ∈ s.filter (fun k => ¬ 3 / 4 < (w k).re), (‖w k - 1‖ ^ 2)⁻¹
        ≤ ∑ _k ∈ s.filter (fun k => ¬ 3 / 4 < (w k).re), (2 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hks, hkre⟩ := Finset.mem_filter.mp hk
          have hcirc := largeSieve_re_sq_add_im_sq (hw k hks)
          have hlow : (1 / 2 : ℝ) ≤ ‖w k - 1‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.one_re, Complex.one_im]
            nlinarith
          calc (‖w k - 1‖ ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
            _ = 2 := by norm_num
      _ = 2 * ((s.filter fun k => ¬ 3 / 4 < (w k).re).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (s.card : ℝ) := by
          gcongr
          exact Finset.filter_subset _ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => 3 / 4 < (w k).re),
    ← Finset.sum_filter_add_sum_filter_not near (fun k => 0 ≤ (w k).im)]
  have h16 : 8 / δ ^ 2 + 8 / δ ^ 2 = 16 / δ ^ 2 := by ring
  linarith

/-- A geometric sum of a point `v ≠ 1` of the unit circle is at most
`2 / |v - 1|` in absolute value. -/
theorem largeSieve_norm_geom_sum_le {v : ℂ} (hv : ‖v‖ = 1) (hv1 : v ≠ 1) (n : ℕ) :
    ‖∑ b ∈ Finset.range n, v ^ b‖ ≤ 2 / ‖v - 1‖ := by
  rw [geom_sum_eq hv1, norm_div]
  gcongr
  calc ‖v ^ n - 1‖ ≤ ‖v ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, hv]
        norm_num

/-- Schur's test for a Gram matrix: if every row of the Gram matrix
`K i i' = Σ_x M i x conj(M i' x)` has absolute row sum at most `R`, then
`Σ_x |Σ_i a_i M i x|² ≤ R Σ_i |a_i|²`. -/
theorem largeSieve_gram_bound {ι β : Type*} [Fintype ι] (s : Finset β) (M : ι → β → ℂ) (R : ℝ)
    (hR : ∀ i, ∑ i', ‖∑ x ∈ s, M i x * conj (M i' x)‖ ≤ R) (a : ι → ℂ) :
    ∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 ≤ R * ∑ i, ‖a i‖ ^ 2 := by
  have hsymm : ∀ i i', ‖∑ x ∈ s, M i x * conj (M i' x)‖ = ‖∑ x ∈ s, M i' x * conj (M i x)‖ := by
    intro i i'
    rw [← Complex.norm_conj (∑ x ∈ s, M i x * conj (M i' x))]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hexp : ((∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ i', a i * conj (a i') * ∑ x ∈ s, M i x * conj (M i' x) := by
    push_cast
    calc ∑ x ∈ s, ((‖∑ i, a i * M i x‖ : ℝ) : ℂ) ^ 2
        = ∑ x ∈ s, ∑ i, ∑ i', a i * conj (a i') * (M i x * conj (M i' x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          rw [map_mul]
          ring
      _ = ∑ i, ∑ i', a i * conj (a i') * ∑ x ∈ s, M i x * conj (M i' x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.mul_sum]
  have hnonneg : 0 ≤ ∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2
      = ‖((∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ = ‖∑ i, ∑ i', a i * conj (a i') * ∑ x ∈ s, M i x * conj (M i' x)‖ := by rw [hexp]
    _ ≤ ∑ i, ∑ i', ‖a i‖ * ‖a i'‖ * ‖∑ x ∈ s, M i x * conj (M i' x)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ ∑ i, ∑ i', (‖a i‖ ^ 2 / 2 * ‖∑ x ∈ s, M i x * conj (M i' x)‖ +
          ‖a i'‖ ^ 2 / 2 * ‖∑ x ∈ s, M i' x * conj (M i x)‖) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
        rw [← hsymm i i', ← add_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [sq_nonneg (‖a i‖ - ‖a i'‖)]
    _ = (∑ i, ‖a i‖ ^ 2 / 2 * ∑ i', ‖∑ x ∈ s, M i x * conj (M i' x)‖) +
          ∑ i', ‖a i'‖ ^ 2 / 2 * ∑ i, ‖∑ x ∈ s, M i' x * conj (M i x)‖ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
    _ ≤ (∑ i, ‖a i‖ ^ 2 / 2 * R) + ∑ i', ‖a i'‖ ^ 2 / 2 * R := by
        apply add_le_add
        · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (by positivity)
        · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (by positivity)
    _ = R * ∑ i, ‖a i‖ ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- Duality for a bilinear form: a bound for the map `a ↦ (Σ_i a_i M i x)_x`
gives the same bound for the transposed map `c ↦ (Σ_x c_x M i x)_i`. -/
theorem largeSieve_duality {ι β : Type*} [Fintype ι] (s : Finset β) (M : ι → β → ℂ) {R : ℝ}
    (hR0 : 0 ≤ R)
    (hR : ∀ a : ι → ℂ, ∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 ≤ R * ∑ i, ‖a i‖ ^ 2) (c : β → ℂ) :
    ∑ i, ‖∑ x ∈ s, c x * M i x‖ ^ 2 ≤ R * ∑ x ∈ s, ‖c x‖ ^ 2 := by
  set F : ι → ℂ := fun i => ∑ x ∈ s, c x * M i x with hF
  have hX0 : 0 ≤ ∑ i, ‖F i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hXc : ((∑ i, ‖F i‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ s, c x * ∑ i, conj (F i) * M i x := by
    push_cast
    calc ∑ i, ((‖F i‖ : ℝ) : ℂ) ^ 2 = ∑ i, ∑ x ∈ s, c x * (conj (F i) * M i x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Complex.conj_mul']
          nth_rewrite 2 [hF]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ s, c x * ∑ i, conj (F i) * M i x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
  have h1 : ∑ i, ‖F i‖ ^ 2 ≤ ∑ x ∈ s, ‖c x‖ * ‖∑ i, conj (F i) * M i x‖ := by
    calc ∑ i, ‖F i‖ ^ 2 = ‖((∑ i, ‖F i‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hX0]
      _ ≤ ∑ x ∈ s, ‖c x‖ * ‖∑ i, conj (F i) * M i x‖ := by
          rw [hXc]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [norm_mul]
  have h2 : (∑ i, ‖F i‖ ^ 2) ^ 2 ≤ (∑ x ∈ s, ‖c x‖ ^ 2) * (R * ∑ i, ‖F i‖ ^ 2) := by
    calc (∑ i, ‖F i‖ ^ 2) ^ 2 ≤ (∑ x ∈ s, ‖c x‖ * ‖∑ i, conj (F i) * M i x‖) ^ 2 :=
          pow_le_pow_left₀ hX0 h1 2
      _ ≤ (∑ x ∈ s, ‖c x‖ ^ 2) * ∑ x ∈ s, ‖∑ i, conj (F i) * M i x‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x ∈ s, ‖c x‖ ^ 2) * (R * ∑ i, ‖F i‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => by positivity)
          refine (hR fun i => conj (F i)).trans (le_of_eq ?_)
          simp only [Complex.norm_conj]
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hR0 (Finset.sum_nonneg fun _ _ => by positivity)
  · have h3 : (∑ i, ‖F i‖ ^ 2) * (∑ i, ‖F i‖ ^ 2) ≤
        (R * ∑ x ∈ s, ‖c x‖ ^ 2) * ∑ i, ‖F i‖ ^ 2 := by
      calc (∑ i, ‖F i‖ ^ 2) * (∑ i, ‖F i‖ ^ 2) = (∑ i, ‖F i‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ x ∈ s, ‖c x‖ ^ 2) * (R * ∑ i, ‖F i‖ ^ 2) := h2
        _ = (R * ∑ x ∈ s, ‖c x‖ ^ 2) * ∑ i, ‖F i‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 hpos

/-- The dual large sieve inequality: for `δ`-separated points `u_i` of the
unit circle, `N Σ_{j ≤ N} |Σ_i a_i u_i ^ j|² ≤ (4 N² + 64 / δ² + 8 |ι|) Σ_i |a_i|²`. -/
theorem largeSieve_dual {ι : Type*} [Fintype ι] (u : ι → ℂ) {δ : ℝ} (N : ℕ)
    (hu : ∀ i, ‖u i‖ = 1) (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ ‖u i - u j‖)
    (a : ι → ℂ) :
    (N : ℝ) * ∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * u i ^ j‖ ^ 2 ≤
      (4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ)) * ∑ i, ‖a i‖ ^ 2 := by
  classical
  have hcu : ∀ i, conj (u i) * u i = 1 := by
    intro i
    rw [Complex.conj_mul', hu i]
    norm_num
  have huc : ∀ i, u i * conj (u i) = 1 := by
    intro i
    rw [mul_comm, hcu i]
  have hdist : ∀ i i', ‖u i * conj (u i') - 1‖ = ‖u i - u i'‖ := by
    intro i i'
    have h : u i * conj (u i') - 1 = (u i - u i') * conj (u i') := by
      rw [sub_mul, huc i']
    rw [h, norm_mul, Complex.norm_conj, hu i', mul_one]
  set M : ι → ℕ × ℕ → ℂ := fun i x => conj (u i) ^ x.1 * u i ^ x.2 with hM
  set s : Finset (ℕ × ℕ) := Finset.range (2 * N) ×ˢ Finset.range (2 * N) with hs
  -- the Gram kernel is the squared absolute value of a geometric sum
  have hK : ∀ i i', ‖∑ x ∈ s, M i x * conj (M i' x)‖ =
      ‖∑ b ∈ Finset.range (2 * N), (u i * conj (u i')) ^ b‖ ^ 2 := by
    intro i i'
    have h : ∑ x ∈ s, M i x * conj (M i' x) =
        conj (∑ b ∈ Finset.range (2 * N), (u i * conj (u i')) ^ b) *
          ∑ b ∈ Finset.range (2 * N), (u i * conj (u i')) ^ b := by
      rw [hs, Finset.sum_product, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      simp only [hM, map_mul, map_pow, Complex.conj_conj, mul_pow]
      ring
    rw [h, norm_mul, Complex.norm_conj, sq]
  have hgram : ∀ i, ∑ i', ‖∑ x ∈ s, M i x * conj (M i' x)‖ ≤
      4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ‖∑ x ∈ s, M i x * conj (M i x)‖ = 4 * (N : ℝ) ^ 2 := by
      rw [hK, huc i]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Complex.norm_natCast]
      push_cast
      ring
    have hoff : ∀ i' ∈ Finset.univ.erase i, ‖∑ x ∈ s, M i x * conj (M i' x)‖ ≤
        4 * (‖u i' * conj (u i) - 1‖ ^ 2)⁻¹ := by
      intro i' hi'
      have hne : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
      have hpos : 0 < ‖u i - u i'‖ := lt_of_lt_of_le hδ (hsep i i' hne)
      have hv1 : u i * conj (u i') ≠ 1 := by
        intro h
        have := hdist i i'
        rw [h, sub_self, norm_zero] at this
        linarith
      have hv : ‖u i * conj (u i')‖ = 1 := by
        rw [norm_mul, Complex.norm_conj, hu i, hu i', mul_one]
      have hg := largeSieve_norm_geom_sum_le hv hv1 (2 * N)
      rw [hdist i i'] at hg
      rw [hK, hdist i' i, norm_sub_rev (u i') (u i)]
      calc ‖∑ b ∈ Finset.range (2 * N), (u i * conj (u i')) ^ b‖ ^ 2
          ≤ (2 / ‖u i - u i'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
        _ = 4 * (‖u i - u i'‖ ^ 2)⁻¹ := by
            field_simp
            norm_num
    have hnb := largeSieve_neighbour_sum (Finset.univ.erase i) (fun k => u k * conj (u i)) hδ
      (by
        intro k _
        rw [norm_mul, Complex.norm_conj, hu k, hu i, mul_one])
      (by
        intro k hk
        rw [hdist k i]
        exact hsep k i (Finset.ne_of_mem_erase hk))
      (by
        intro k _ l _ hkl
        rw [← sub_mul, norm_mul, Complex.norm_conj, hu i, mul_one]
        exact hsep k l hkl)
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    calc ‖∑ x ∈ s, M i x * conj (M i x)‖ +
          ∑ i' ∈ Finset.univ.erase i, ‖∑ x ∈ s, M i x * conj (M i' x)‖
        ≤ 4 * (N : ℝ) ^ 2 + ∑ i' ∈ Finset.univ.erase i, 4 * (‖u i' * conj (u i) - 1‖ ^ 2)⁻¹ :=
          add_le_add hdiag.le (Finset.sum_le_sum hoff)
      _ = 4 * (N : ℝ) ^ 2 + 4 * ∑ i' ∈ Finset.univ.erase i, (‖u i' * conj (u i) - 1‖ ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 4 * (N : ℝ) ^ 2 + 4 * (16 / δ ^ 2 + 2 * (Fintype.card ι : ℝ)) := by
          linarith
      _ = 4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ) := by ring
  refine le_trans ?_ (largeSieve_gram_bound s M _ hgram a)
  -- the sum over the pairs dominates `N` times the sum over the differences
  have hshift : ∀ b j : ℕ, ∑ i, a i * M i (b, b + j) = ∑ i, a i * u i ^ j := by
    intro b j
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : conj (u i) ^ b * u i ^ (b + j) = u i ^ j := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hcu i, one_pow, one_mul]
    simp only [hM]
    rw [h]
  calc (N : ℝ) * ∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * u i ^ j‖ ^ 2
      = ∑ b ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * M i (b, b + j)‖ ^ 2 := by
        simp only [hshift]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ b ∈ Finset.range N, ∑ b' ∈ Finset.Ico b (b + (N + 1)), ‖∑ i, a i * M i (b, b')‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ ∑ b ∈ Finset.range N, ∑ b' ∈ Finset.range (2 * N), ‖∑ i, a i * M i (b, b')‖ ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b' hb'
          have h1 := Finset.mem_range.mp hb
          have h2 := (Finset.mem_Ico.mp hb').2
          exact Finset.mem_range.mpr (by omega)
        · intros
          positivity
    _ ≤ ∑ b ∈ Finset.range (2 * N), ∑ b' ∈ Finset.range (2 * N),
          ‖∑ i, a i * M i (b, b')‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          have h1 := Finset.mem_range.mp hb
          exact Finset.mem_range.mpr (by omega)
        · intros
          exact Finset.sum_nonneg fun _ _ => by positivity
    _ = ∑ x ∈ s, ‖∑ i, a i * M i x‖ ^ 2 := by
        rw [hs, Finset.sum_product]

/-- **Large sieve inequality.** There is an absolute constant `C > 0` such that
for `δ`-separated points `u_i` of the unit circle, `δ > 0`, an integer `N ≥ 1`
and coefficients `b_j` supported on a set `J` of frequencies in `[0, N]`,
`Σ_i |Σ_{j ∈ J} b_j u_i ^ j|² ≤ C (N + 1 / (N δ²) + |ι| / N) Σ_{j ∈ J} |b_j|²`. -/
theorem large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (u : ι → ℂ) (δ : ℝ) (J : Finset ℕ) (N : ℕ)
      (b : ℕ → ℂ), (∀ i, ‖u i‖ = 1) → 0 < δ → (∀ i j, i ≠ j → δ ≤ ‖u i - u j‖) →
      0 < N → (∀ j ∈ J, j ≤ N) →
      ∑ i, ‖∑ j ∈ J, b j * u i ^ j‖ ^ 2 ≤
        C * ((N : ℝ) + 1 / ((N : ℝ) * δ ^ 2) + (Fintype.card ι : ℝ) / N) *
          ∑ j ∈ J, ‖b j‖ ^ 2 := by
  refine ⟨64, by norm_num, ?_⟩
  intro ι _ u δ J N b hu hδ hsep hN hJ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hR0 : 0 ≤ (4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ)) / N := by positivity
  have hdual : ∀ a : ι → ℂ, ∑ j ∈ J, ‖∑ i, a i * u i ^ j‖ ^ 2 ≤
      (4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ)) / N * ∑ i, ‖a i‖ ^ 2 := by
    intro a
    have h := largeSieve_dual u N hu hδ hsep a
    have hsub : ∑ j ∈ J, ‖∑ i, a i * u i ^ j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * u i ^ j‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ j hj))
      · intros
        positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    calc (∑ j ∈ J, ‖∑ i, a i * u i ^ j‖ ^ 2) * N
        ≤ (∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * u i ^ j‖ ^ 2) * N :=
          mul_le_mul_of_nonneg_right hsub hNpos.le
      _ = N * ∑ j ∈ Finset.range (N + 1), ‖∑ i, a i * u i ^ j‖ ^ 2 := mul_comm _ _
      _ ≤ _ := h
  have h := largeSieve_duality J (fun i j => u i ^ j) hR0 hdual b
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => by positivity)
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e : (4 * (N : ℝ) ^ 2 + 64 / δ ^ 2 + 8 * (Fintype.card ι : ℝ)) / N =
      4 * (N : ℝ) + 64 * (1 / ((N : ℝ) * δ ^ 2)) + 8 * ((Fintype.card ι : ℝ) / N) := by
    field_simp
  rw [e]
  have h1 : 0 ≤ 1 / ((N : ℝ) * δ ^ 2) := by positivity
  have h2 : 0 ≤ (Fintype.card ι : ℝ) / N := by positivity
  nlinarith

end EquallySpaced
end AngularRank
