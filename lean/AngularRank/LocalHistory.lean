import AngularRank.LocalValuation
import AngularRank.LocalLevels

/-! # The projective tower of a family of primitive vectors, Section 5 -/

namespace AngularRank.FiniteLocal
open LocalProjective WithZero
open scoped Classical WithZero
noncomputable section
variable {L : Type*} [Field L] {n : ℕ} {ν : Valuation L ℤᵐ⁰}
variable {x y : Fin n → L} {σ : L →+* ℝ}

/-- The primitive representatives used in the normalization display of Section 5. -/
structure Family (ν : Valuation L ℤᵐ⁰) (x y : Fin n → L) where
  s : Fin n → L
  a : Fin n → Point ν.integer
  nz : ∀ i, s i ≠ 0
  hx : ∀ i, (a i).x.val = s i * x i
  hy : ∀ i, (a i).y.val = s i * y i

/-- Choose a primitive vector for every index using the fixed local uniformizer. -/
theorem exists_family (ν : Valuation L ℤᵐ⁰) (π : L) (hπ : ν π = exp (-1 : ℤ))
    (h : BandConfiguration σ x y) :
    Nonempty (Family ν x y) := by
  choose m a hx hy using fun i => primitive_power ν π hπ (x i) (y i) (h.unit i)
  have hn : π ≠ 0 := fun h => exp_ne_zero ((hπ.symm.trans (congrArg ν h)).trans (map_zero ν))
  exact ⟨⟨fun i => π ^ m i,a,fun i => pow_ne_zero _ hn,hx,hy⟩⟩

namespace Family
open Tower
variable (A : Family ν x y)
def dot (i j : Fin n) := (A.a i).dot (A.a j)
def det (i j : Fin n) := (A.a i).det (A.a j)

/-- The dot product in the first normalization identity acquires both scaling factors. -/
theorem dot_eq (i j) : (A.dot i j).val = A.s i * A.s j * cosL x y i j := by
  change (A.a i).x.val * (A.a j).x.val + (A.a i).y.val * (A.a j).y.val = _
  simp only [A.hx,A.hy,cosL]
  ring

/-- The determinant in the second normalization identity acquires both scaling factors. -/
theorem det_eq (i j) : (A.det i j).val = A.s i * A.s j * detL x y i j := by
  change (A.a i).x.val * (A.a j).y.val - (A.a i).y.val * (A.a j).x.val = _
  simp only [A.hx,A.hy,detL]
  ring

/-- The primitive squared length is the square of the uniformizer scaling factor. -/
theorem self_eq (h : BandConfiguration σ x y) (i) : (A.dot i i).val = A.s i * A.s i := by
  rw [A.dot_eq]
  have hc : cosL x y i i = 1 := by simpa [cosL,pow_two] using h.unit i
  rw [hc,mul_one]

def orderNat (a : ν.integer) := (ord ν a.val).toNat

/-- Orders of nonzero integral elements give natural-number level counts in Lemma 5.1. -/
theorem orderNat_cast (a : ν.integer) (ha : a.val ≠ 0) : ((orderNat a : ℕ) : ℤ) = ord ν a.val := by
  apply Int.toNat_of_nonneg
  apply (ord_le_iff ν ha 0).mpr
  simpa only [neg_zero,exp_zero] using (show ν a.val ≤ 1 from a.2)

private theorem le_order (a : ν.integer) (ha : a.val ≠ 0) (k : ℕ) :
    k ≤ orderNat a ↔ ν a.val ≤ exp (-(k : ℤ)) := by
  rw [← ord_le_iff ν ha, ← orderNat_cast a ha]
  exact_mod_cast Iff.rfl

def bound := Finset.univ.sup fun p : Fin n × Fin n => max (orderNat (A.dot p.1 p.2)) (orderNat (A.det p.1 p.2))

/-- The retained levels include every contributing dot and off-diagonal determinant level. -/
theorem bounds (i j) : orderNat (A.dot i j) ≤ A.bound ∧ orderNat (A.det i j) ≤ A.bound := by
  have h := Finset.le_sup (f := fun p : Fin n × Fin n => max (orderNat (A.dot p.1 p.2)) (orderNat (A.det p.1 p.2))) (Finset.mem_univ (i,j))
  exact ⟨(le_max_left ..).trans h,(le_max_right ..).trans h⟩

def tower (h : BandConfiguration σ x y) : Tower n where
  P k := Line (ν.integer ⧸ levelIdeal ν k)
  c k i := reduction ν (A.a i) k
  rot _ := twist
  inv _ := twist_involutive
  lower := by
    intro k l i j hl he
    apply (reduction_eq ..).mpr
    exact ((reduction_eq ..).mp he).trans (exp_le_exp.mpr (by omega : -(k : ℤ) ≤ -(l : ℤ)))
  lowerRot := by
    intro k l i j hl he
    apply (reduction_rot ..).mpr
    exact ((reduction_rot ..).mp he).trans (exp_le_exp.mpr (by omega : -(k : ℤ) ≤ -(l : ℤ)))
  d i := orderNat (A.dot i i)
  fixed k i := (reduction_rot ..).trans (le_order (A.dot i i)
    (by rw [A.self_eq h]; exact mul_ne_zero (A.nz i) (A.nz i)) k).symm
  height := A.bound

private theorem count_levels (a N : ℕ) (ha : a ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, bit (k ≤ a)) = (a : ℝ) := by
  have eq : (Finset.Icc 1 N).filter (· ≤ a) = Finset.Icc 1 a := by ext; simp; omega
  calc
    _ = ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ a), (1 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by by_cases h : k ≤ a <;> simp [bit,h]
    _ = _ := by simp [eq,Nat.card_Icc]

/-- The fixed depth is twice the order of the scaling factor in the normalization display. -/
theorem depth_eq (h : BandConfiguration σ x y) (i) :
    (A.tower h).depth i = 2 * (ord ν (A.s i) : ℝ) := by
  change (∑ k ∈ Finset.Icc 1 A.bound, bit (k ≤ orderNat (A.dot i i))) = _
  rw [count_levels _ _ (A.bounds i i).1]
  have hh := orderNat_cast (A.dot i i) (by rw [A.self_eq h]; exact mul_ne_zero (A.nz _) (A.nz _))
  rw [A.self_eq h,ord_mul ν (A.nz _) (A.nz _)] at hh
  exact_mod_cast (by omega : ((orderNat (A.dot i i) : ℕ) : ℤ) = 2*ord ν (A.s i))

/-- The dot and determinant counts in Lemmas 5.1 and 5.2, with the primitive
scaling separated off as in the normalization display. -/
theorem arithmetic_counts (h : BandConfiguration σ x y) {i j} (hij : i ≠ j) :
    (A.tower h).V i j = (ord ν (A.s i) : ℝ) + ord ν (A.s j) + ord ν (cosL x y i j) ∧
    (A.tower h).D i j = (ord ν (A.s i) : ℝ) + ord ν (A.s j) + ord ν (detL x y i j) := by
  have hc : (A.dot i j).val ≠ 0 := by rw [A.dot_eq]; exact mul_ne_zero (mul_ne_zero (A.nz _) (A.nz _)) (h.cos_ne_zero hij)
  have hd : (A.det i j).val ≠ 0 := by rw [A.det_eq]; exact mul_ne_zero (mul_ne_zero (A.nz _) (A.nz _)) (h.det_ne_zero hij)
  have castc := orderNat_cast _ hc
  have castd := orderNat_cast _ hd
  rw [A.dot_eq,ord_mul ν (mul_ne_zero (A.nz _) (A.nz _)) (h.cos_ne_zero hij),ord_mul ν (A.nz _) (A.nz _)] at castc
  rw [A.det_eq,ord_mul ν (mul_ne_zero (A.nz _) (A.nz _)) (h.det_ne_zero hij),ord_mul ν (A.nz _) (A.nz _)] at castd
  constructor
  · change (∑ k ∈ Finset.Icc 1 A.bound, bit (twist (reduction ν (A.a i) k) = reduction ν (A.a j) k)) = _
    calc
      _ = ∑ k ∈ Finset.Icc 1 A.bound, bit (k ≤ orderNat (A.dot i j)) :=
        Finset.sum_congr rfl fun k _ => congrArg bit (propext ((reduction_rot ..).trans (le_order _ hc k).symm))
      _ = _ := by rw [count_levels _ _ (A.bounds i j).1]; exact_mod_cast castc
  · change (∑ k ∈ Finset.Icc 1 A.bound, bit (reduction ν (A.a i) k = reduction ν (A.a j) k)) = _
    calc
      _ = ∑ k ∈ Finset.Icc 1 A.bound, bit (k ≤ orderNat (A.det i j)) :=
        Finset.sum_congr rfl fun k _ => congrArg bit (propext ((reduction_eq ..).trans (le_order _ hd k).symm))
      _ = _ := by rw [count_levels _ _ (A.bounds i j).2]; exact_mod_cast castd

end Family
end
end AngularRank.FiniteLocal
