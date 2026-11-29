import AngularRank.Forest

/-! # The fixed histories and mixed orbits of Section 5 -/

namespace AngularRank.FiniteLocal

open scoped Classical
noncomputable section

/-- The reductions of Lemma 5.1. The levels used in sums are 1 through the
finite cutoff. Level zero also has a class and is used for fixed endpoints. -/
structure Tower (n : ℕ) where
  P : ℕ → Type*
  c : (k : ℕ) → Fin n → P k
  rot : (k : ℕ) → P k → P k
  inv : ∀ k, Function.Involutive (rot k)
  lower : ∀ {k l i j}, l ≤ k → c k i = c k j → c l i = c l j
  lowerRot : ∀ {k l i j}, l ≤ k → rot k (c k i) = c k j → rot l (c l i) = c l j
  d : Fin n → ℕ
  fixed : ∀ k i, rot k (c k i) = c k i ↔ k ≤ d i
  height : ℕ

namespace Tower

variable {n : ℕ} (T : Tower n)

def levels := Finset.Icc 1 T.height
def orbit (k : ℕ) (i : Fin n) :=
  Finset.univ.filter fun j => T.c k i = T.c k j ∨ T.rot k (T.c k i) = T.c k j

@[simp] theorem mem_orbit {k i j} : j ∈ T.orbit k i ↔
    T.c k i = T.c k j ∨ T.rot k (T.c k i) = T.c k j := by simp [orbit]

/-- The orbits in the mixed-orbit construction of Section 5 give a symmetric relation. -/
theorem orbit_symm {k i j} (h : j ∈ T.orbit k i) : i ∈ T.orbit k j := by
  rcases T.mem_orbit.mp h with h | h
  · exact T.mem_orbit.mpr (Or.inl h.symm)
  · exact T.mem_orbit.mpr (Or.inr (h ▸ T.inv k _))

/-- Orbits at a level in Section 5 partition the indices. -/
theorem orbit_trans {k i j l} (h : j ∈ T.orbit k i) (g : l ∈ T.orbit k j) : l ∈ T.orbit k i := by
  rcases T.mem_orbit.mp h with h | h <;> rcases T.mem_orbit.mp g with g | g
  · exact T.mem_orbit.mpr (Or.inl (h.trans g))
  · exact T.mem_orbit.mpr (Or.inr (h ▸ g))
  · exact T.mem_orbit.mpr (Or.inr (h.trans g))
  · rw [← h, T.inv k] at g
    exact T.mem_orbit.mpr (Or.inl g)

/-- Any occupant indexes the same orbit in the mixed-orbit construction. -/
theorem orbit_eq {k i j} (h : j ∈ T.orbit k i) : T.orbit k i = T.orbit k j :=
  Finset.ext fun _ => ⟨T.orbit_trans (T.orbit_symm h), T.orbit_trans h⟩

/-- An orbit at a finer level reduces into an orbit at every coarser level. -/
theorem orbit_lower {k l i} (h : l ≤ k) : T.orbit k i ⊆ T.orbit l i := by
  intro j hj
  exact T.mem_orbit.mpr ((T.mem_orbit.mp hj).imp (T.lower h) (T.lowerRot h))

/-- Fixed status agrees throughout an orbit, also after reduction. -/
theorem fixed_agree {k i j} (h : j ∈ T.orbit k i) : k ≤ T.d i ↔ k ≤ T.d j := by
  rw [← T.fixed, ← T.fixed]
  rcases T.mem_orbit.mp h with h | h
  · rw [h]
  · rw [← h, T.inv k]
    exact eq_comm

/-- Lemma 5.2(iii),(iv). Occupants of a nonfixed orbit have identical fixed endpoints. -/
theorem endpoints {k i j} (ho : j ∈ T.orbit k i) (hi : T.d i < k) :
    T.d i = T.d j ∧ T.c (T.d i) i = T.c (T.d i) j := by
  have hj : T.d j < k := by have := T.fixed_agree ho; omega
  have le₁ := (T.fixed_agree (T.orbit_lower (Nat.le_of_lt hi) ho)).mp (le_refl _)
  have le₂ := (T.fixed_agree (T.orbit_lower (Nat.le_of_lt hj) ho)).mpr (le_refl _)
  refine ⟨le_antisymm le₁ le₂, ?_⟩
  rcases T.mem_orbit.mp (T.orbit_lower hi.le ho) with h | h
  · exact h
  · rwa [(T.fixed _ i).mpr le_rfl] at h

/-- Choose one of the two classes at the first nonfixed level as positive,
using the least index in the orbit as its representative. -/
def representative (k : ℕ) (i : Fin n) := (T.orbit k i).min' ⟨i, T.mem_orbit.mpr (Or.inl rfl)⟩
def posAt (l : ℕ) (i : Fin n) := T.c l i = T.c l (T.representative l i)
def positive := Finset.univ.filter fun i => T.posAt (T.d i + 1) i

/-- At the first nonfixed level, all occupants of the same orbit use the same orientation. -/
theorem rep_eq {k i j} (h : j ∈ T.orbit k i) :
    T.representative k i = T.representative k j := by
  unfold representative
  congr 1
  exact T.orbit_eq h

/-- In a nonfixed orbit, the two classes are exactly the two signs. -/
theorem sign_eq {k i j} (ho : j ∈ T.orbit k i) (hi : T.d i < k) :
    (i ∈ T.positive ↔ j ∈ T.positive) ↔ T.c k i = T.c k j := by
  obtain ⟨hd,_⟩ := T.endpoints ho hi
  let l := T.d i + 1
  have hl : l ≤ k := hi
  have hr := T.rep_eq (T.orbit_lower hl ho)
  have pm (p) : p ∈ T.positive ↔ T.posAt (T.d p + 1) p :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [pm,pm,← hd]
  change (T.c l i = T.c l (T.representative l i) ↔ T.c l j = T.c l (T.representative l j)) ↔ _
  rw [← hr]
  rcases T.mem_orbit.mp ho with eq | opp
  · simp [T.lower hl eq, eq]
  · have neq (a) (ha : T.d i < a) (hop : T.rot a (T.c a i) = T.c a j) : T.c a i ≠ T.c a j :=
      fun h => (Nat.not_le.mpr ha) ((T.fixed a i).mp (hop.trans h.symm))
    have n₁ := neq k hi opp
    have ol := T.lowerRot hl opp
    have n₂ := neq l (Nat.lt_succ_self _) ol
    have mem : T.representative l i ∈ T.orbit l i := Finset.min'_mem _ _
    rcases T.mem_orbit.mp mem with a | b
    · simp [← a, n₁, Ne.symm n₂]
    · rw [← b, ol]
      simp [n₁,n₂]

def mixed (k : ℕ) (i : Fin n) := T.d i < k ∧ ∃ j, T.rot k (T.c k i) = T.c k j
def layer (k : ℕ) := (Finset.univ.filter (T.mixed k)).image (T.orbit k)
def nodes := T.levels.biUnion T.layer
def count (U : Finset (Fin n)) : ℝ := ((T.levels.filter (fun k => U ∈ T.layer k)).card : ℕ)

/-- Membership in the collection of mixed nodes at a specified level of Section 5. -/
theorem mem_layer {k U} : U ∈ T.layer k ↔ ∃ i, T.mixed k i ∧ T.orbit k i = U := by simp [layer]

/-- Intersecting mixed nodes at distinct levels are nested in the order of reduction. -/
theorem nested {k l i j} (h : k ≤ l) {p} (hp : p ∈ T.orbit k i) (hq : p ∈ T.orbit l j) :
    T.orbit l j ⊆ T.orbit k i := by
  have he := (T.orbit_eq hp).trans (T.orbit_eq (T.orbit_lower h hq)).symm
  exact (T.orbit_lower h).trans he.ge

/-- The mixed orbits of Section 5, with one unit of weight per occurrence. -/
def forest : SignedForest (Fin n) where
  nodes := T.nodes
  positive := T.positive
  weight := T.count
  weight_pos := by
    intro U hu
    obtain ⟨k,hk,hU⟩ := Finset.mem_biUnion.mp hu
    unfold count
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk,hU⟩⟩)
  laminar := by
    intro U hu V hv
    obtain ⟨k,_,hU⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨l,_,hV⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨i,_,rfl⟩ := T.mem_layer.mp hU
    obtain ⟨j,_,rfl⟩ := T.mem_layer.mp hV
    by_cases h : Disjoint (T.orbit k i) (T.orbit l j)
    · exact Or.inl h
    obtain ⟨p,hp,hq⟩ := Finset.not_disjoint_iff.mp h
    rcases le_total k l with hh | hh
    · exact Or.inr (Or.inr (T.nested hh hp hq))
    · exact Or.inr (Or.inl (T.nested hh hq hp))

/-- Every mixed node contains both classes and hence at least two indices. -/
theorem nodes_large {U} (h : U ∈ T.forest.nodes) : 2 ≤ U.card := by
  obtain ⟨k,_,hU⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,⟨hi,j,hj⟩,rfl⟩ := T.mem_layer.mp hU
  have hij : i ≠ j := by rintro rfl; exact (Nat.not_le.mpr hi) ((T.fixed k i).mp hj)
  exact Finset.one_lt_card.mpr ⟨i,T.mem_orbit.mpr (Or.inl rfl),j,T.mem_orbit.mpr (Or.inr hj),hij⟩

end Tower
end
end AngularRank.FiniteLocal
