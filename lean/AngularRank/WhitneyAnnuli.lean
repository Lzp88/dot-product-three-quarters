import AngularRank.WhitneyPacking

/-! # Unit log-annuli in the near-pair estimate of Lemma 6.6 -/

namespace AngularRank.Whitney
open Grid Real
open scoped Classical
noncomputable section

/-- The constant in display `near` with the paper's linear dependence on the number
of neighboring unit annuli. -/
def annulusConstant (κ : ℝ) : ℝ := (2*⌈κ⌉+3).toNat * nearConstant 1

/-- Lemma 6.6, display `near`. Group the indices by unit log-annulus, apply the
quadratic inequality to neighboring annuli, and use the unit-width packing estimate. -/
theorem annulus_pairs {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (g : Sample) (κ : ℝ) :
    nearCount z κ ≤ annulusConstant κ * S z g := by
  let logRadius (i : Fin n) := log ‖z i‖
  let r (i : Fin n) := ⌊logRadius i⌋
  let H := Finset.univ.image r
  let c (h : ℤ) : ℝ := (Finset.univ.filter fun i => r i = h).card
  let m := ⌈κ⌉+1
  let M : ℝ := (2*m+1).toNat
  let u (h k : ℤ) (x : ℝ) := if |h-k| ≤ m then x else 0
  have group (f : ℤ → ℝ) : ∑ i, f (r i) = ∑ h ∈ H, c h*f h := by
    simpa only [nsmul_eq_mul] using (Finset.sum_comp (s := Finset.univ) f r)
  have close (i j : Fin n) (h : |logRadius i-logRadius j| ≤ κ) : |r i-r j| ≤ m := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have hm : (m:ℝ) = (⌈κ⌉:ℤ)+1 := by simp [m]
    apply abs_le.mpr
    constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;>
      linarith [hm,Int.floor_le (logRadius i),Int.floor_le (logRadius j),Int.lt_floor_add_one (logRadius i),
        Int.lt_floor_add_one (logRadius j),Int.le_ceil κ]
  have hpair : nearCount z κ ≤ ∑ h ∈ H, ∑ k ∈ H, u h k (c h*c k) := by
    calc
      _ ≤ ∑ i, ∑ j, u (r i) (r j) 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : |logRadius i-logRadius j| ≤ κ
        · change (if |logRadius i-logRadius j| ≤ κ then (1:ℝ) else 0) ≤ _
          simp [u,h,close i j h]
        · change (if |logRadius i-logRadius j| ≤ κ then (1:ℝ) else 0) ≤ _
          rw [if_neg h]; unfold u; split <;> norm_num
      _ = _ := by
        rw [group (fun h => ∑ j, u h (r j) 1)]
        apply Finset.sum_congr rfl
        intro h _
        rw [group (fun k => u h k 1),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold u; split <;> simp
  have row (h : ℤ) : ∑ k ∈ H, u h k (c h^2) ≤ M*c h^2 := by
    let T := H.filter fun k => |h-k| ≤ m
    have sub : T ⊆ Finset.Icc (h-m) (h+m) := by
      intro k hk
      have hh := abs_le.mp (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr (by omega)
    have hcard := Finset.card_le_card sub
    rw [Int.card_Icc,show h+m+1-(h-m) = 2*m+1 by ring] at hcard
    change ∑ k ∈ H, (if |h-k| ≤ m then c h^2 else 0) ≤ _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ M from Nat.cast_le.mpr hcard) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := H) fun h _ => row h
  rw [← Finset.mul_sum] at hsum
  have hquad := Finset.sum_le_sum (s := H) fun h _ => Finset.sum_le_sum (s := H) fun k _ =>
    (show 2*u h k (c h*c k) ≤ u h k (c h^2) + u k h (c k^2) by
      simp only [u,abs_sub_comm k h]; split <;> nlinarith [sq_nonneg (c h-c k)])
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hquad
  rw [Finset.sum_comm (f := fun h k => u k h (c k^2))] at hquad
  have hone : ∑ h ∈ H, c h^2 ≤ nearCount z 1 := by
    simp only [sq,← group c]
    apply Finset.sum_le_sum
    intro i _
    have hc : c (r i) = ∑ j, if r j = r i then 1 else 0 := by simp [c]
    rw [hc]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : r j = r i
    · have hf : (r j:ℝ) = r i := by exact_mod_cast h
      have hh : |logRadius i-logRadius j| ≤ 1 := by
        apply abs_le.mpr
        constructor <;> linarith [Int.floor_le (logRadius i),Int.floor_le (logRadius j),
          Int.lt_floor_add_one (logRadius i),Int.lt_floor_add_one (logRadius j)]
      change _ ≤ if |logRadius i-logRadius j| ≤ 1 then (1:ℝ) else 0
      simp [h,hh]
    · rw [if_neg h]; split <;> norm_num
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have he : (2*m+1).toNat = (2*⌈κ⌉+3).toNat := by congr 1; dsimp [m]; ring
  calc
    _ ≤ M * ∑ h ∈ H, c h^2 := by linarith
    _ ≤ M * (nearConstant 1 * S z g) := mul_le_mul_of_nonneg_left (hone.trans (near_pairs z hz g 1)) hM
    _ = _ := by change _ = ((2*⌈κ⌉+3).toNat:ℝ) * nearConstant 1 * S z g; simp [M,he,mul_assoc]

end
end AngularRank.Whitney
