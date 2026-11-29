import AngularRank.LocalTower

/-! # Level counts and the fixed tree in Section 5, Lemma 5.2 -/

namespace AngularRank.FiniteLocal.Tower

open scoped Classical
noncomputable section
variable {n : ℕ} (T : Tower n)

def bit (p : Prop) : ℝ := if p then 1 else 0
def fixedPart (k : ℕ) : Mat n := fun i j => bit (k ≤ T.d i ∧ T.c k i = T.c k j)
def mixedPart (k : ℕ) (i j : Fin n) := bit (T.orbit k i ∈ T.layer k ∧ j ∈ T.orbit k i)
def B : Mat n := fun i j => ∑ k ∈ T.levels, T.fixedPart k i j
def V : Mat n := fun i j => ∑ k ∈ T.levels, bit (T.rot k (T.c k i) = T.c k j)
def D : Mat n := fun i j => ∑ k ∈ T.levels, bit (T.c k i = T.c k j)
def depth (i : Fin n) := ∑ k ∈ T.levels, bit (k ≤ T.d i)
def step (k : ℕ) : Mat n := fun i j => (bit (k ≤ T.d i) + bit (k ≤ T.d j))/2 - T.fixedPart k i j
def K : Mat n := fun i j => ∑ k ∈ T.levels, T.step k i j

private theorem owner {k U i} (hu : U ∈ T.layer k) (hi : i ∈ U) : U = T.orbit k i := by
  obtain ⟨p,_,rfl⟩ := T.mem_layer.mp hu
  exact T.orbit_eq hi

/-- Being mixed is independent of the choice of occupant indexing an orbit. -/
theorem mixed_of_mem {k i} (h : T.orbit k i ∈ T.layer k) : T.mixed k i := by
  obtain ⟨p,⟨hp,j,hj⟩,he⟩ := T.mem_layer.mp h
  have hi : i ∈ T.orbit k p := he ▸ T.mem_orbit.mpr (Or.inl rfl)
  have hdi := (T.endpoints hi hp).1
  refine ⟨hdi ▸ hp, ?_⟩
  rcases T.mem_orbit.mp hi with a | a
  · exact ⟨j, a ▸ hj⟩
  · exact ⟨p, a ▸ T.inv k _⟩

/-- Lemma 5.2(iv) for any two occupants of a common node, including a root. -/
theorem common_endpoints {i j} (hc : T.forest.Common i j) :
    T.d i = T.d j ∧ T.c (T.d i) i = T.c (T.d i) j := by
  obtain ⟨U,hu,hi,hj⟩ := hc
  obtain ⟨k,_,hU⟩ := Finset.mem_biUnion.mp hu
  have eq := T.owner hU hi
  rw [eq] at hU hj
  exact T.endpoints hj (T.mixed_of_mem hU).1

/-- In each layer at most one occupied orbit contains a specified index. -/
private theorem sum_cells (k : ℕ) (s : Finset (Finset (Fin n))) (i j : Fin n)
    (ho : ∀ U ∈ s, i ∈ U → U = T.orbit k i) :
    (∑ U ∈ s, SignedForest.ind U i * SignedForest.ind U j) =
      bit (T.orbit k i ∈ s ∧ j ∈ T.orbit k i) := by
  have hi : i ∈ T.orbit k i := T.mem_orbit.mpr (Or.inl rfl)
  by_cases hs : T.orbit k i ∈ s
  · rw [Finset.sum_eq_single_of_mem (T.orbit k i) hs]
    · simp [SignedForest.ind, bit, hi, hs]
    · intro U hu h
      simp [SignedForest.ind, show i ∉ U from fun hi => h (ho U hu hi)]
  · rw [Finset.sum_eq_zero]
    · simp [bit,hs]
    · intro U hu
      simp [SignedForest.ind, show i ∉ U from fun hi => hs (ho U hu hi ▸ hu)]

/-- M counts common mixed orbits with their full level multiplicity. -/
theorem M_levels (i j : Fin n) : T.forest.M i j = ∑ k ∈ T.levels, T.mixedPart k i j := by
  rw [SignedForest.M, SignedForest.kernel_apply]
  let f (U : Finset (Fin n)) := SignedForest.ind U i * SignedForest.ind U j
  change (∑ U ∈ T.nodes, T.count U * f U) = _
  have weight U : T.count U * f U = ∑ k ∈ T.levels, if U ∈ T.layer k then f U else 0 := by
    simp [count, ← Finset.sum_filter, nsmul_eq_mul]
  simp only [weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_filter]
  have eq : T.nodes.filter (· ∈ T.layer k) = T.layer k := by
    ext U
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr ⟨k,hk,h⟩, h⟩⟩
  rw [eq]
  exact T.sum_cells k _ i j fun _ => T.owner

private theorem level_decomp (k : ℕ) (i j : Fin n) :
    bit (T.rot k (T.c k i) = T.c k j) =
      T.fixedPart k i j + (if (i ∈ T.positive ↔ j ∈ T.positive) then 0 else T.mixedPart k i j) ∧
    T.fixedPart k i j + (if (i ∈ T.positive ↔ j ∈ T.positive) then T.mixedPart k i j else 0)
      ≤ bit (T.c k i = T.c k j) := by
  by_cases hi : k ≤ T.d i
  · have hn : T.orbit k i ∉ T.layer k := fun h => (Nat.not_lt.mpr hi) (T.mixed_of_mem h).1
    simp [fixedPart,mixedPart,hi,hn,(T.fixed k i).mpr hi,bit]
  by_cases ho : j ∈ T.orbit k i
  · have hs := T.sign_eq ho (Nat.lt_of_not_ge hi)
    by_cases he : T.c k i = T.c k j
    · have hn : T.rot k (T.c k i) ≠ T.c k j := fun h => hi ((T.fixed k i).mp (h.trans he.symm))
      have hzero : bit (T.rot k (T.c k i) = T.c k j) = 0 := if_neg hn
      have hone : bit (T.c k i = T.c k j) = 1 := if_pos he
      rw [hzero,hone,if_pos (hs.mpr he),if_pos (hs.mpr he)]
      simp only [fixedPart,hi,false_and,bit,if_false,add_zero,zero_add,true_and]
      unfold mixedPart bit
      split <;> norm_num
    · have hop := (T.mem_orbit.mp ho).resolve_left he
      have hm := T.mem_layer.mpr ⟨i,⟨Nat.lt_of_not_ge hi, j, hop⟩, rfl⟩
      have ns : ¬(i ∈ T.positive ↔ j ∈ T.positive) := fun h => he (hs.mp h)
      simp [fixedPart,mixedPart,hi,hop,ho,hm,he,ns,bit]
  · have hn := not_or.mp (fun h => ho (T.mem_orbit.mpr h))
    simp [fixedPart,mixedPart,hi,ho,hn.1,hn.2,bit]

/-- Lemma 5.2(i),(ii), with the same-sign count written as M minus C. -/
theorem levels_counts (i j : Fin n) :
    T.V i j = T.B i j + T.forest.C i j ∧
    T.forest.M i j - T.forest.C i j + T.B i j ≤ T.D i j := by
  rw [T.forest.C_apply,T.M_levels]
  simp only [show T.forest.positive = T.positive from rfl]
  by_cases hs : i ∈ T.positive ↔ j ∈ T.positive
  · simp only [if_pos hs,add_zero,sub_zero]
    constructor
    · exact Finset.sum_congr rfl fun k _ => by simpa [hs] using (T.level_decomp k i j).1
    · unfold B D
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by simpa [hs,add_comm] using (T.level_decomp k i j).2
  · simp only [if_neg hs,sub_self,zero_add]
    constructor
    · unfold V B
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simpa [hs] using (T.level_decomp k i j).1
    · exact Finset.sum_le_sum fun k _ => by simpa [hs] using (T.level_decomp k i j).2

/-- The fixed-tree distance formula of Section 5 in terms of shared and individual depths. -/
theorem K_eq (i j : Fin n) : T.K i j = (T.depth i + T.depth j)/2 - T.B i j := by
  simp [K,step,depth,B,Finset.sum_sub_distrib,div_eq_mul_inv,add_mul,Finset.sum_add_distrib,Finset.sum_mul]

/-- Lemma 5.2(iii),(iv), in the distance form used in the certificate. -/
theorem K_common {i j} (h : T.forest.Common i j) : T.K i j = 0 := by
  obtain ⟨hd,he⟩ := T.common_endpoints h
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k ≤ T.d i
  · simp [step,fixedPart,bit,← hd,hki,T.lower hki he]
  · simp [step,fixedPart,bit,← hd,hki]

end
end AngularRank.FiniteLocal.Tower
