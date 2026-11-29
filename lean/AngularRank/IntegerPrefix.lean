import AngularRank.IntegerDefs
import AngularRank.Rays
import AngularRank.RankCost
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Counting integer points on the rays of a sector

Apply the rank-height estimate to each prefix of the occupancy ordering,
truncate each ray to the last occupancy, and sum the resulting harmonic bound.
-/

namespace AngularRank.Reduction

noncomputable section

/-- The chosen pin on each ray gives a bounded integer representative with the prescribed unit direction. -/
private theorem integer_pin {P : Finset Point} {d : ℕ} (R : Rays P d) {X : ℝ} (hX : 1 ≤ X)
    (hint : ∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X)
    (i : Fin d) : ∃ a b : ℤ, dirX a b = Real.cos (R.θ i) ∧ dirY a b = Real.sin (R.θ i) ∧
      0 < (a : ℝ)^2 + (b : ℝ)^2 ∧ (a : ℝ)^2 + (b : ℝ)^2 ≤ 2 * X^2 := by
  obtain ⟨a, b, hp, ha, hb⟩ := hint _ (R.pin_mem i)
  have hn : (a : ℝ)^2 + (b : ℝ)^2 = (R.s i)^2 := by
    simpa only [Rays.g, dot, hp, ← sq] using R.g_self i
  have hsqrt : Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2) = R.s i := hn ▸ Real.sqrt_sq (R.pos i).le
  have hcoord (z : ℝ) (hz : |z| ≤ X) : z^2 ≤ X^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z) (zero_le_one.trans hX)).mpr hz
  refine ⟨a, b, ?_, ?_, hn ▸ sq_pos_of_pos (R.pos i), by linarith only [hcoord _ ha, hcoord _ hb]⟩
  · rw [dirX, hsqrt, div_eq_iff (R.pos i).ne', mul_comm]
    exact (congrArg Prod.fst hp).symm
  · rw [dirY, hsqrt, div_eq_iff (R.pos i).ne', mul_comm]
    exact (congrArg Prod.snd hp).symm

/-- Freiman's rank cost for the first k+1 rays after cutting each down to the last occupancy. -/
private theorem prefix_rank_cost (hFreiman : FreimanLemma)
    {P : Finset Point} {d : ℕ} (R : Rays P d) (k : Fin d) :
    let e := Fin.castLE k.isLt
    let ρ := mulRank (cosineSet (RingHom.id ℝ) (fun i => Real.cos (R.θ (e i)))
      (fun i => Real.sin (R.θ (e i))))
    ((ρ : ℝ) + 2) * (R.A k).card ≤ 2 * (dotSet P).card := by
  classical
  let n := k.val + 1
  let e : Fin n → Fin d := Fin.castLE k.isLt
  let h := (R.A k).card
  have sub (i : Fin n) : ∃ B ⊆ R.A (e i), B.card = h :=
    Finset.exists_subset_card_eq (R.ordered (show e i ≤ k from Nat.le_of_lt_succ i.isLt))
  choose B hB hc using sub
  let g (i j : Fin n) := R.g (e i) (e j)
  let c (ij : Fin n × Fin n) := g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2)
  have cost : ((mulRank (Set.range c) : ℝ) + 2) * h ≤ 2 * (dotSet P).card :=
    dot_products_pay_for_rank hFreiman (Nat.succ_pos _) (Finset.card_pos.mpr ⟨1, R.one k⟩)
      g (fun _ _ => R.g_pos _ _) B (fun _ _ ha => R.apos _ _ (hB _ ha)) hc (dotSet P)
      (fun _ _ _ ha _ hb => R.products.mpr ⟨_, _, _, hB _ ha, _, hB _ hb, rfl⟩)
  let s := cosineSet (RingHom.id ℝ) (fun i => Real.cos (R.θ (e i))) (fun i => Real.sin (R.θ (e i)))
  have incl : s ⊆ Set.range c := by
    rintro _ ⟨i, j, _, rfl⟩
    refine ⟨(i,j), ?_⟩
    dsimp only [c, g, RingHom.id_apply]
    rw [R.g_self, R.g_self, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (R.pos _).le,
      Real.sqrt_sq (R.pos _).le, R.g_eq]
    field_simp [(R.pos (e i)).ne', (R.pos (e j)).ne']
    rfl
  let _ : Module.Finite ℚ (Submodule.span ℚ (Real.log '' Set.range c)) :=
    Module.Finite.span_of_finite ℚ ((Set.finite_range c).image _)
  have hr : (mulRank s : ℝ) ≤ mulRank (Set.range c) := by
    exact_mod_cast Submodule.finrank_mono (Submodule.span_mono (R := ℚ) (Set.image_mono incl))
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hr 2) (Nat.cast_nonneg h)).trans cost

private theorem half_le_log_two : 1/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith only [h]

variable (rankHeight : ∀ {n : ℕ} (_ : 2 ≤ n) (a b : Fin n → ℤ),
  let x i := dirX (a i) (b i)
  let y i := dirY (a i) (b i)
  BandConfiguration (RingHom.id ℝ) x y →
    (n : ℝ) * ((n : ℝ)-1) * (Real.log 3 / 2) ≤
      5 * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) *
        ∑ i, Real.log ((a i : ℝ)^2 + (b i : ℝ)^2))
include rankHeight

/-- The rank-height bound and the rank cost give a reciprocal occupancy bound.
The first ray uses just its injective set of pinned products. -/
private theorem prefix_height_cost (hFreiman : FreimanLemma)
    {P : Finset Point} {d : ℕ} (R : Rays P d) {X : ℝ} (hX : 1 ≤ X)
    (hint : ∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X)
    (k : Fin d) : ((k.val+1 : ℕ) : ℝ) * (R.A k).card ≤ 120 * (dotSet P).card * Real.log (2*X) := by
  let n := k.val+1
  let e : Fin n → Fin d := Fin.castLE k.isLt
  let h : ℝ := (R.A k).card
  let t : ℝ := (dotSet P).card
  let U := Real.log (2*X)
  have hU : 1/2 ≤ U := half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hU₀ : 0 ≤ U := by linarith
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  change (n : ℝ) * h ≤ 120*t*U
  by_cases hn : 2 ≤ n
  · choose a b ax by' hpos hmax using fun i : Fin n => integer_pin R hX hint (e i)
    let x (i : Fin n) := Real.cos (R.θ (e i))
    let y (i : Fin n) := Real.sin (R.θ (e i))
    have band : BandConfiguration (RingHom.id ℝ) x y :=
      ⟨fun i => R.band.unit (e i), fun i j hij => R.band.band _ _ ((Fin.castLE_injective k.isLt).ne hij)⟩
    have ex : (fun i => dirX (a i) (b i)) = x := funext ax
    have ey : (fun i => dirY (a i) (b i)) = y := funext by'
    let ρ : ℝ := mulRank (cosineSet (RingHom.id ℝ) x y)
    have height := rankHeight hn a b (by rwa [ex, ey])
    rw [ex, ey] at height
    change (n : ℝ) * ((n : ℝ)-1) * (Real.log 3 / 2) ≤ 5 * ρ * _ at height
    have hsum : (∑ i, Real.log ((a i : ℝ)^2 + (b i : ℝ)^2)) ≤ (n : ℝ) * (2*U) := by
      have step (i) : Real.log ((a i : ℝ)^2 + (b i : ℝ)^2) ≤ 2*U := by
        have hle : (a i : ℝ)^2 + (b i : ℝ)^2 ≤ (2*X)^2 :=
          (hmax i).trans (by nlinarith only [sq_nonneg X])
        simpa only [Real.log_pow, Nat.cast_ofNat, U] using Real.log_le_log (hpos i) hle
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have rank : ((n : ℝ)-1) * (Real.log 3 / 2) ≤ 10 * ρ * U := by
      apply (mul_le_mul_iff_right₀ hn').mp
      linarith only [height, mul_le_mul_of_nonneg_left hsum (by dsimp [ρ]; positivity : 0 ≤ 5*ρ)]
    have gap : 1/3 ≤ Real.log 3 / 2 := by
      have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at hlog
      linarith only [hlog]
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have size_bound : (n : ℝ) ≤ 60 * ρ * U := by
      linarith only [rank, mul_le_mul_of_nonneg_left gap (by linarith : 0 ≤ (n : ℝ)-1), n2]
    have pay : (ρ+2)*h ≤ 2*t := prefix_rank_cost hFreiman R k
    linarith only [mul_le_mul_of_nonneg_right size_bound hh,
      mul_le_mul_of_nonneg_right pay hU₀, mul_nonneg hh hU₀]
  · have he : n = 1 := by dsimp [n] at *; omega
    have hle : h ≤ t := by dsimp [h,t]; exact_mod_cast R.occupancy_le k
    rw [he, Nat.cast_one, one_mul]
    linarith only [hle, mul_le_mul_of_nonneg_left hU ht, ht]

/-- Sum the reciprocal bound over the nonempty sector. Its number of rays is
at most the cardinality of the original point set. -/
theorem integer_sector_sum (hFreiman : FreimanLemma)
    {P Q : Finset Point} (hQP : Q ⊆ P) {d : ℕ} (hd : 0 < d) (R : Rays Q d)
    {X : ℝ} (hX : 1 ≤ X)
    (hint : ∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X) :
    (Q.card : ℝ) ≤ 240 * (dotSet P).card * Real.log (2*X) * Real.log (2*(P.card : ℝ)) := by
  let A : ℝ := 120 * (dotSet P).card * Real.log (2*X)
  have hlog : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hstep (i : Fin d) : ((R.A i).card : ℝ) ≤ A * (((i.val+1 : ℕ) : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    have h := prefix_height_cost rankHeight hFreiman R hX (fun p hp => hint p (hQP hp)) i
    have hc : ((dotSet Q).card : ℝ) ≤ (dotSet P).card := by
      exact_mod_cast Finset.card_le_card (dotSet_mono hQP)
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hlog)
  have hh : (∑ i : Fin d, (((i.val+1 : ℕ) : ℝ))⁻¹) = (harmonic d : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (((i+1 : ℕ) : ℝ))⁻¹)]
    simp [harmonic]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)
  rw [← Finset.mul_sum, hh] at sum
  have dQ : d ≤ Q.card := by
    rw [R.total]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (show 1 ≤ (R.A i).card from Finset.card_pos.mpr ⟨1, R.one i⟩)
  have dP : (d : ℝ) ≤ P.card := by exact_mod_cast dQ.trans (Finset.card_le_card hQP)
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have lp : 0 ≤ Real.log (P.card : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ P.card from hd.trans_le (dQ.trans (Finset.card_le_card hQP))))
  have logs : 1 + Real.log d ≤ 2 * Real.log (2*(P.card : ℝ)) := by
    rw [Real.log_mul (by norm_num) (dp.trans_le dP).ne']
    linarith only [Real.log_le_log dp dP, half_le_log_two, lp]
  rw [R.total, Nat.cast_sum]
  have bound := sum.trans (mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log d).trans logs) hA)
  dsimp only [A] at bound
  linarith only [bound]

end
end AngularRank.Reduction
