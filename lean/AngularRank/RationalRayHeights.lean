import AngularRank.IntegerPoints
import AngularRank.WeightedRankCost

/-! # The height bound on rays with unrestricted radii

Each pin in the sector determines a bounded integer direction. Applying the
rank-height inequality to every prefix and summing by parts removes the
harmonic loss.
-/

namespace AngularRank.Reduction

noncomputable section

/-- A nonnegative multiple representing a nonzero pin has positive scale.
Dividing out its radius gives exactly the bounded integer unit direction. -/
private theorem bounded_direction {P : Finset Point} {d : ℕ} (R : Rays P d) {B : ℝ} (hB : 1 ≤ B)
    (hint : ∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s*(a : ℝ), s*(b : ℝ)) ∧
      |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) (i : Fin d) :
    ∃ a b : ℤ, dirX a b = Real.cos (R.θ i) ∧ dirY a b = Real.sin (R.θ i) ∧
      0 < (a : ℝ)^2 + (b : ℝ)^2 ∧ (a : ℝ)^2 + (b : ℝ)^2 ≤ 2*B^2 := by
  obtain ⟨a,b,s,hs,hp,ha,hb⟩ := hint _ (R.pin_mem i)
  let N := (a : ℝ)^2 + (b : ℝ)^2
  have he : s^2 * N = (R.s i)^2 := by
    calc
      _ = dot (R.pin i) (R.pin i) := by rw [hp]; dsimp [dot,N]; ring
      _ = _ := R.g_self i
  have hs' : 0 < s := lt_of_le_of_ne hs (by
    intro hz
    rw [← hz] at he
    simp at he
    exact (sq_pos_of_pos (R.pos i)).ne he)
  have hN : 0 < N := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hn
    rw [he] at hn'
    exact (sq_pos_of_pos (R.pos i)).not_ge hn'
  have radius_eq : s * Real.sqrt N = R.s i := by
    apply (sq_eq_sq₀ (mul_nonneg hs (Real.sqrt_nonneg N)) (R.pos i).le).mp
    rw [mul_pow, Real.sq_sqrt hN.le, he]
  have unit_eq (z c : ℝ) (hc : R.s i * c = s*z) : z / Real.sqrt N = c := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hN).ne').mpr
    apply mul_left_cancel₀ hs'.ne'
    rw [← hc, ← radius_eq]
    ring
  have coord (z : ℝ) (hz : |z| ≤ B) : z^2 ≤ B^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z) (zero_le_one.trans hB)).mpr hz
  exact ⟨a,b, unit_eq _ _ (congrArg Prod.fst hp), unit_eq _ _ (congrArg Prod.snd hp),
    hN, by linarith only [coord _ ha, coord _ hb]⟩

/-- The height inequality of each prefix, including the zero left side for a single ray. -/
private theorem prefix_height {P : Finset Point} {d : ℕ} (R : Rays P d) {B : ℝ} (hB : 1 ≤ B)
    (hint : ∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s*(a : ℝ), s*(b : ℝ)) ∧
      |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) (k : Fin d) :
    (k.val : ℝ) * (Real.log 3 / 2) ≤ 10 * R.prefixRank k * Real.log (2*B) := by
  let n := k.val+1
  have hlog : 0 ≤ Real.log (2*B) := Real.log_nonneg (by linarith)
  by_cases hn : 2 ≤ n
  · let e : Fin n → Fin d := Fin.castLE k.isLt
    choose a b hx hy hpos hmax using fun i : Fin n => bounded_direction R hB hint (e i)
    let x (i : Fin n) := Real.cos (R.θ (e i))
    let y (i : Fin n) := Real.sin (R.θ (e i))
    have band : BandConfiguration (RingHom.id ℝ) x y :=
      ⟨fun i => R.band.unit (e i), fun i j hij => R.band.band _ _ ((Fin.castLE_injective k.isLt).ne hij)⟩
    have ex : (fun i => dirX (a i) (b i)) = x := funext hx
    have ey : (fun i => dirY (a i) (b i)) = y := funext hy
    have height := rank_height_integer hn a b (by rwa [ex,ey])
    rw [ex,ey] at height
    change (n : ℝ) * ((n : ℝ) - 1) * (Real.log 3 / 2) ≤ 5 * R.prefixRank k * _ at height
    have hsum : (∑ i, Real.log ((a i : ℝ)^2 + (b i : ℝ)^2)) ≤ (n : ℝ) * (2 * Real.log (2*B)) := by
      have each (i) : Real.log ((a i : ℝ)^2 + (b i : ℝ)^2) ≤ 2 * Real.log (2*B) := by
        have bound := (hmax i).trans (show 2*B^2 ≤ (2*B)^2 by nlinarith only [sq_nonneg B])
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (hpos i) bound
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    have hn' : (n : ℝ) - 1 = k.val := by simp [n]
    rw [hn'] at height
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.succ_pos k.val) : 0 < (n : ℝ))).mp
    linarith only [height, mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (5 : ℝ)*R.prefixRank k)]
  · have hk : k.val = 0 := by dsimp [n] at hn; omega
    rw [hk, Nat.cast_zero, zero_mul]
    positivity

/-- Abel summation turns all prefix height inequalities into a single bound
for the entire sector. -/
theorem rational_direction_sector (hFreiman : FreimanLemma) {P : Finset Point} {d : ℕ}
    (hd : 0 < d) (R : Rays P d) {B : ℝ} (hB : 1 ≤ B)
    (hint : ∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s*(a : ℝ), s*(b : ℝ)) ∧
      |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) :
    (Real.log 3 / 2) * P.card ≤ 20 * (dotSet P).card * Real.log (2*B) := by
  let h (k : ℕ) : ℝ := R.occupancy k
  let drop (k : Fin d) := h k - h (k.val+1)
  let g := Real.log 3 / 2
  let U := Real.log (2*B)
  have hU : 0 ≤ U := Real.log_nonneg (by linarith)
  have gU : g ≤ U := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2^2)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2*B by linarith)
    dsimp [g,U]
    linarith only [hl,h₂]
  have hend : h d = 0 := by simp [h,Rays.occupancy]
  have abel : (∑ k : Fin d, drop k * (k.val : ℝ)) = P.card - h 0 := by
    have total : ∑ k ∈ Finset.range d, h k = (P.card : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, R.total, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [h,Rays.occupancy,i.isLt]
    have hs := Weighted.sum_drops h (fun k => (k : ℝ)-1) d hend
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub,
      mul_neg, mul_one, sub_sub_cancel] at hs
    rw [← Fin.sum_univ_eq_sum_range] at hs
    change (∑ k : Fin d, (h k - h (k.val+1)) * (k.val : ℝ)) = _
    linarith only [hs,total]
  have nonneg (k : Fin d) : 0 ≤ drop k := sub_nonneg.mpr (by
    dsimp [h]; exact_mod_cast R.occupancy_antitone (Nat.le_succ k.val))
  have height : (∑ k : Fin d, drop k * (k.val : ℝ)) * g ≤
      (∑ k : Fin d, drop k * R.prefixRank k) * (10*U) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    have hk : (k.val : ℝ) * g ≤ 10 * R.prefixRank k * U := prefix_height R hB hint k
    linarith only [mul_le_mul_of_nonneg_left hk (nonneg k)]
  rw [abel] at height
  have cost := weighted_rank_cost hFreiman hd R
  change h 0 + (1/2 : ℝ) * (∑ k : Fin d, drop k * R.prefixRank k) ≤ _ at cost
  have hzero : 0 ≤ h 0 := Nat.cast_nonneg _
  change g * P.card ≤ 20 * (dotSet P).card * U
  linarith only [height, mul_le_mul_of_nonneg_right cost hU,
    mul_le_mul_of_nonneg_right gU hzero, mul_nonneg hzero hU]

end
end AngularRank.Reduction
