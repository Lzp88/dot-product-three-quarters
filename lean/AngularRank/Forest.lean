import AngularRank.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-! # Signed forests and projection to the indices (Lemmas 3.5 and 3.6)

This module uses the matrix and matching conventions of `AngularRank.Basic`.
Both lemmas apply to arbitrary finite label sets, with the projection multiplicity
specified independently of the forest.
-/

/-! ## Signed forests and the bottom-up matching of Lemma 3.5(ii) -/

namespace AngularRank

/-- A finite laminar family with positive node weights and a specified set of positive labels. -/
structure SignedForest (X : Type*) [DecidableEq X] where
  nodes : Finset (Finset X)
  positive : Finset X
  weight : Finset X → ℝ
  weight_pos : ∀ U ∈ nodes, 0 < weight U
  laminar : ∀ U ∈ nodes, ∀ V ∈ nodes, Disjoint U V ∨ U ⊆ V ∨ V ⊆ U

namespace SignedForest

variable {X : Type*} [DecidableEq X] (F : SignedForest X)

def pos (U : Finset X) := U ∩ F.positive
def neg (U : Finset X) := U \ F.positive
def imbalance (U : Finset X) : ℝ := (F.pos U).card - ((F.neg U).card : ℝ)
def J : ℝ := ∑ U ∈ F.nodes, F.weight U * (min (F.pos U).card (F.neg U).card : ℕ)
def IsRoot (R : Finset X) := R ∈ F.nodes ∧ ∀ U ∈ F.nodes, R ⊆ U → U = R
def Common (x y : X) := ∃ U ∈ F.nodes, x ∈ U ∧ y ∈ U

/-- Edges are oriented from positive to negative, giving a unique representative per pair. -/
structure IsPairing (A : Finset (X × X)) : Prop where
  ends : ∀ e ∈ A, e.1 ∈ F.positive ∧ e.2 ∉ F.positive ∧ F.Common e.1 e.2
  first : Set.InjOn Prod.fst (A : Set (X × X))
  second : Set.InjOn Prod.snd (A : Set (X × X))

def inside (A : Finset (X × X)) (U : Finset X) := A.filter fun e => e.1 ∈ U ∧ e.2 ∈ U

/-- Enlarge any node to a root, as used in parts (ii) and (iv). -/
theorem exists_root {U : Finset X} (hU : U ∈ F.nodes) :
    ∃ R, F.IsRoot R ∧ U ⊆ R := by
  classical
  let s := F.nodes.filter (U ⊆ ·)
  have hu : U ∈ s := Finset.mem_filter.mpr ⟨hU, le_rfl⟩
  obtain ⟨R, hR, hm⟩ := s.exists_max_image Finset.card ⟨_, hu⟩
  obtain ⟨hr, ur⟩ := Finset.mem_filter.mp hR
  refine ⟨R, ⟨hr, fun V hv rv => ?_⟩, ur⟩
  exact (Finset.eq_of_subset_of_card_le rv (hm V (Finset.mem_filter.mpr ⟨hv, ur.trans rv⟩))).symm

/-- The common-root condition in Lemma 3.6 is equivalent to sharing a node. -/
theorem common_iff_exists_root {x y : X} :
    F.Common x y ↔ ∃ R, F.IsRoot R ∧ x ∈ R ∧ y ∈ R := by
  constructor
  · rintro ⟨U, hu, hx, hy⟩
    obtain ⟨R, hr, hsub⟩ := F.exists_root hu
    exact ⟨R, hr, hsub hx, hsub hy⟩
  · rintro ⟨R, hr, hx, hy⟩
    exact ⟨R, hr.1, hx, hy⟩

/-- A root contains both endpoints of an edge as soon as it contains either endpoint. -/
theorem root_ends {R : Finset X} (hr : F.IsRoot R) {x y : X} (h : F.Common x y) :
    x ∈ R ↔ y ∈ R := by
  obtain ⟨U, hu, hx, hy⟩ := h
  rcases F.laminar U hu R hr.1 with hd | hsub | hsub
  · exact iff_of_false (Finset.disjoint_left.mp hd hx) (Finset.disjoint_left.mp hd hy)
  · exact iff_of_true (hsub hx) (hsub hy)
  · simpa only [hr.2 U hu hsub] using iff_of_true hx hy

private theorem erase_count (P V : Finset X) (x : X) (hx : x ∈ P) :
    ((P.erase x) ∩ V).card + (if x ∈ V then 1 else 0) = (P ∩ V).card := by
  have he : P.erase x ∩ V = (P ∩ V).erase x := by ext; simp
  rw [he]
  by_cases h : x ∈ V
  · simpa [h] using Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx, h⟩)
  · simp [h]

/-- Match two available labels in a minimal still-mixed node. A smaller node meeting
only one endpoint is already monochromatic among its available labels. -/
private theorem pair_available (P N : Finset X) :
    ∃ A : Finset (X × X),
      (∀ e ∈ A, e.1 ∈ P ∧ e.2 ∈ N ∧ F.Common e.1 e.2) ∧
      Set.InjOn Prod.fst (A : Set (X × X)) ∧ Set.InjOn Prod.snd (A : Set (X × X)) ∧
      ∀ V ∈ F.nodes, (inside A V).card = min (P ∩ V).card (N ∩ V).card := by
  classical
  let mixed (U : Finset X) := (P ∩ U).Nonempty ∧ (N ∩ U).Nonempty
  let s := F.nodes.filter mixed
  by_cases hs : s.Nonempty
  · obtain ⟨U, hu, hmin⟩ := s.exists_min_image Finset.card hs
    obtain ⟨hun, ⟨x, hx⟩, y, hy⟩ := Finset.mem_filter.mp hu
    obtain ⟨xp, xu⟩ := Finset.mem_inter.mp hx
    obtain ⟨yn, yu⟩ := Finset.mem_inter.mp hy
    obtain ⟨A, ha, hf, hg, counts⟩ := pair_available (P.erase x) (N.erase y)
    have hxf (e) (he : e ∈ A) : e.1 ≠ x := (Finset.mem_erase.mp (ha e he).1).1
    have hyg (e) (he : e ∈ A) : e.2 ≠ y := (Finset.mem_erase.mp (ha e he).2.1).1
    have hnew : (x,y) ∉ A := fun h => hxf _ h rfl
    refine ⟨insert (x,y) A, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact ⟨xp, yn, U, hun, xu, yu⟩
      · exact ⟨Finset.mem_of_mem_erase (ha e h).1, Finset.mem_of_mem_erase (ha e h).2.1, (ha e h).2.2⟩
    · intro a ha' b hb' hab
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      <;> rcases Finset.mem_insert.mp hb' with rfl | hb'
      · rfl
      · exact (hxf _ hb' hab.symm).elim
      · exact (hxf _ ha' hab).elim
      · exact hf ha' hb' hab
    · intro a ha' b hb' hab
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      <;> rcases Finset.mem_insert.mp hb' with rfl | hb'
      · rfl
      · exact (hyg _ hb' hab.symm).elim
      · exact (hyg _ ha' hab).elim
      · exact hg ha' hb' hab
    · intro V hv
      have lock (hm : mixed V) : x ∈ V ↔ y ∈ V := by
        rcases F.laminar U hun V hv with hd | huv | hvu
        · exact iff_of_false (Finset.disjoint_left.mp hd xu) (Finset.disjoint_left.mp hd yu)
        · exact iff_of_true (huv xu) (huv yu)
        · have eq := Finset.eq_of_subset_of_card_le hvu (hmin V (Finset.mem_filter.mpr ⟨hv, hm⟩))
          simpa [eq] using iff_of_true xu yu
      have hc := counts V hv
      have h₁ := erase_count P V x xp
      have h₂ := erase_count N V y yn
      have hzero : ¬mixed V → (P ∩ V).card = 0 ∨ (N ∩ V).card = 0 := by
        simp only [mixed, ← Finset.card_pos]
        omega
      by_cases vx : x ∈ V <;> by_cases vy : y ∈ V
      all_goals simp [inside, Finset.filter_insert, vx, vy, inside, hnew] at hc ⊢
      all_goals simp [vx, vy] at h₁ h₂
      all_goals
        first
        | omega
        | have := hzero (fun hm => vy ((lock hm).mp vx)); omega
        | have := hzero (fun hm => vx ((lock hm).mpr vy)); omega
  · refine ⟨∅, by simp, by simp, by simp, fun V hv => ?_⟩
    have h : ¬mixed V := fun hm => hs ⟨V, Finset.mem_filter.mpr ⟨hv, hm⟩⟩
    simp only [mixed, ← Finset.card_pos] at h
    simp only [inside, Finset.filter_empty, Finset.card_empty]
    omega
termination_by P.card
decreasing_by exact Finset.card_erase_lt_of_mem xp

/-- The simultaneous internal pairing counts in Lemma 3.5(ii). -/
theorem exists_pairing [Fintype X] :
    ∃ A, F.IsPairing A ∧ ∀ U ∈ F.nodes, (inside A U).card = min (F.pos U).card (F.neg U).card := by
  classical
  obtain ⟨A, h, hf, hg, hc⟩ := F.pair_available F.positive F.positiveᶜ
  refine ⟨A, ⟨fun e he => ⟨(h e he).1, Finset.mem_compl.mp (h e he).2.1, (h e he).2.2⟩, hf, hg⟩, ?_⟩
  intro U hu
  simpa [pos, neg, Finset.sdiff_eq_inter_compl, Finset.inter_comm] using hc U hu

end SignedForest
end AngularRank

/-! ## Lemma 3.5, the matrices, matching and balanced witness of a signed forest -/

namespace AngularRank.SignedForest

noncomputable section

variable {X : Type*} [DecidableEq X] [Fintype X] (F : SignedForest X)

def ind (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 else 0
def sign (x : X) : ℝ := if x ∈ F.positive then 1 else -1
def signedInd (U : Finset X) (x : X) := F.sign x * ind U x
def kernel (f g : Finset X → X → ℝ) : Matrix X X ℝ :=
  ∑ U ∈ F.nodes, F.weight U • Matrix.vecMulVec (f U) (g U)
def M := F.kernel ind ind
def Q := F.kernel F.signedInd F.signedInd
def C := F.kernel (ind ∘ F.pos) (ind ∘ F.neg) + F.kernel (ind ∘ F.neg) (ind ∘ F.pos)

def mass (B : Matrix X X ℝ) := ∑ x, ∑ y, B x y
def test (B : Matrix X X ℝ) (v : X → ℝ) := ∑ x, ∑ y, (v x * v y) * B x y
def witness (A : Finset (X × X)) (x : X) := ind (A.image Prod.fst) x - ind (A.image Prod.snd) x

omit [Fintype X] in
theorem kernel_apply (f g : Finset X → X → ℝ) (x y : X) :
    F.kernel f g x y = ∑ U ∈ F.nodes, F.weight U * (f U x * g U y) := by
  simp [kernel, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

private theorem ind_sum (U : Finset X) : ∑ x, ind U x = (U.card : ℝ) := by
  simp [ind]

omit [Fintype X] in
private theorem signed_sub (U : Finset X) (x : X) :
    F.signedInd U x = ind (F.pos U) x - ind (F.neg U) x := by
  by_cases hu : x ∈ U <;> by_cases hp : x ∈ F.positive <;> simp [signedInd, ind, sign, pos, neg, hu, hp]

private theorem sum_signed (U : Finset X) : ∑ x, F.signedInd U x = F.imbalance U := by
  simp only [signed_sub, Finset.sum_sub_distrib, ind_sum, imbalance]

private theorem kernel_test (f g : Finset X → X → ℝ) (v : X → ℝ) :
    test (F.kernel f g) v = ∑ U ∈ F.nodes, F.weight U *
      ((∑ x, v x * f U x) * ∑ y, v y * g U y) := by
  unfold test
  simp only [kernel_apply, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ U ∈ F.nodes, ∑ y, v x * v y * (F.weight U * (f U x * g U y)) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      simp only [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]

private theorem kernel_mass (f g : Finset X → X → ℝ) :
    mass (F.kernel f g) = ∑ U ∈ F.nodes, F.weight U * ((∑ x, f U x) * ∑ y, g U y) := by
  simpa [test, mass] using F.kernel_test f g (fun _ => 1)

theorem gram_psd (f : Finset X → X → ℝ) : (F.kernel f f).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro U hu
  exact (by simpa using Matrix.posSemidef_vecMulVec_star_self (f U) :
    (Matrix.vecMulVec (f U) (f U)).PosSemidef).smul (F.weight_pos U hu).le

/-- Both Gram matrices preceding Lemma 3.5 are positive semidefinite. -/
theorem matrices_posSemidef : F.M.PosSemidef ∧ F.Q.PosSemidef :=
  ⟨F.gram_psd ind, F.gram_psd F.signedInd⟩

omit [Fintype X] in
/-- Entrywise sign conjugation in the definition of the signed forest matrix. -/
theorem Q_apply (x y : X) : F.Q x y = F.sign x * F.M x y * F.sign y := by
  simp only [Q, M, kernel_apply, signedInd, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trace_Q : F.Q.trace = ∑ U ∈ F.nodes, F.weight U * U.card := by
  unfold Q kernel
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun U _ => congrArg (F.weight U * ·) ?_
  change ∑ x, F.signedInd U x * F.signedInd U x = _
  rw [← ind_sum U]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hu : x ∈ U <;> by_cases hp : x ∈ F.positive <;> simp [signedInd, sign, ind, hu, hp]

theorem mass_Q : mass F.Q = ∑ U ∈ F.nodes, F.weight U * F.imbalance U ^ 2 := by
  simp [Q, kernel_mass, sum_signed, pow_two]

theorem mass_C : mass F.C = 2 * ∑ U ∈ F.nodes, F.weight U * (F.pos U).card * (F.neg U).card := by
  have add (B D : Matrix X X ℝ) : mass (B+D) = mass B + mass D := by simp [mass, Finset.sum_add_distrib]
  rw [C, add, kernel_mass, kernel_mass, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  simp only [Function.comp_apply, ind_sum]
  ring

omit [Fintype X] in
/-- The opposite-sign part of M in the definition preceding Lemma 3.5. -/
theorem C_apply (x y : X) : F.C x y =
    if (x ∈ F.positive ↔ y ∈ F.positive) then 0 else F.M x y := by
  rw [C, Matrix.add_apply, kernel_apply, kernel_apply, ← Finset.sum_add_distrib]
  by_cases hx : x ∈ F.positive <;> by_cases hy : y ∈ F.positive <;>
    simp [M, kernel_apply, pos, neg, ind, hx, hy]

omit [Fintype X] in
/-- The opposite-sign part preceding Lemma 3.5 vanishes on the diagonal. -/
theorem C_diag (x : X) : F.C x x = 0 := by simp [F.C_apply]

omit [Fintype X] in
/-- The opposite-sign part preceding Lemma 3.5 is entrywise nonnegative. -/
theorem C_nonneg (x y : X) : 0 ≤ F.C x y := by
  rw [F.C_apply]
  split
  · exact le_rfl
  · rw [M, kernel_apply]
    apply Finset.sum_nonneg
    intro U hu
    have hi (z : X) : 0 ≤ ind U z := by unfold ind; split <;> norm_num
    exact mul_nonneg (F.weight_pos U hu).le (mul_nonneg (hi x) (hi y))

omit [Fintype X] in
theorem C_pos {x y : X} (hx : x ∈ F.positive) (hy : y ∉ F.positive) (hc : F.Common x y) :
    0 < F.C x y := by
  classical
  obtain ⟨U, hu, hux, huy⟩ := hc
  rw [F.C_apply, if_neg (by simp [hx, hy]), M, kernel_apply]
  refine Finset.sum_pos' ?_ ⟨U, hu, ?_⟩
  · intro V hV
    have hi (z : X) : 0 ≤ ind V z := by unfold ind; split <;> norm_num
    exact mul_nonneg (F.weight_pos _ hV).le (mul_nonneg (hi x) (hi y))
  · simpa [ind, hux, huy] using F.weight_pos U hu

omit [Fintype X] in
private theorem pairing_weight {A : Finset (X × X)} (ha : F.IsPairing A)
    (hc : ∀ U ∈ F.nodes, (inside A U).card = min (F.pos U).card (F.neg U).card) :
    ∑ e ∈ A, F.C e.1 e.2 = F.J := by
  classical
  calc
    _ = ∑ e ∈ A, ∑ U ∈ F.nodes, if e.1 ∈ U ∧ e.2 ∈ U then F.weight U else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hp, hn, _⟩ := ha.ends e he
      rw [F.C_apply, if_neg (by simp [hp, hn]), M, kernel_apply]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases a : e.1 ∈ U <;> by_cases b : e.2 ∈ U <;> simp [ind, a, b]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U hu
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← hc U hu]
      rfl

private theorem node_ineq (a b : ℕ) (hk : 2 ≤ a+b) :
    (a : ℝ) + b ≤ 1/2 * ((a : ℝ)-b)^2 + 5/2 * (min a b : ℕ) := by
  suffices h : ∀ a b : ℕ, a ≤ b → 2 ≤ a+b →
      (a : ℝ) + b ≤ 1/2 * ((a : ℝ)-b)^2 + 5/2 * a by
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab] using h a b hab hk
    · rw [min_eq_right hba]
      linarith only [h b a hba (by omega)]
  intro a b hab hk
  by_cases ha : a = 0
  · subst a
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α := ℝ) b)]
  · have hp : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    nlinarith [sq_nonneg ((b : ℝ) - a - 1)]

omit [Fintype X] in
theorem large_nodes :
    (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * U.card) ≤
      1/2 * (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * F.imbalance U ^ 2) + 5/2 * F.J := by
  classical
  unfold J
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U hu => ?_
  split_ifs with h
  · have hc : (F.pos U).card + (F.neg U).card = U.card := Finset.card_inter_add_card_sdiff _ _
    have hh := mul_le_mul_of_nonneg_left (node_ineq _ _ (hc ▸ h)) (F.weight_pos U hu).le
    rw [← hc, Nat.cast_add]
    dsimp only [imbalance]
    linarith only [hh]
  · have hw := (F.weight_pos U hu).le
    positivity

private theorem ind_product (U V : Finset X) :
    ∑ x, ind U x * ind V x = ((U ∩ V).card : ℝ) := by
  rw [← ind_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ U <;> by_cases k : x ∈ V <;> simp [ind, h, k]

omit [Fintype X] in
theorem witness_abs (A : Finset (X × X)) (x : X) : |witness A x| ≤ 1 := by
  unfold witness ind
  split_ifs <;> norm_num

omit [Fintype X] in
private theorem witness_sum_on (A : Finset (X × X)) (U : Finset X) :
    ∑ x ∈ U, witness A x = (((A.image Prod.fst ∩ U).card : ℝ) - (A.image Prod.snd ∩ U).card) := by
  have aux (S : Finset X) : ∑ x ∈ U, ind S x = ((S ∩ U).card : ℝ) := by
    simp [ind, Finset.inter_comm]
  simp [witness, Finset.sum_sub_distrib, aux]

omit [Fintype X] in
private theorem endpoint_count {A : Finset (X × X)} (f : X × X → X)
    (hf : Set.InjOn f (A : Set (X × X))) (U : Finset X) :
    (A.image f ∩ U).card = (A.filter fun e => f e ∈ U).card := by
  have eq : A.image f ∩ U = (A.filter fun e => f e ∈ U).image f := by
    ext x; simp; aesop
  rw [eq, Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ _))]

omit [Fintype X] in
theorem witness_root {A : Finset (X × X)} (ha : F.IsPairing A) {R : Finset X} (hr : F.IsRoot R) :
    ∑ x ∈ R, witness A x = 0 := by
  rw [witness_sum_on, endpoint_count _ ha.first, endpoint_count _ ha.second]
  have eq : A.filter (fun e => e.1 ∈ R) = A.filter (fun e => e.2 ∈ R) :=
    Finset.filter_congr fun e he => F.root_ends hr (ha.ends e he).2.2
  simp [eq]

theorem witness_sum {A : Finset (X × X)} (ha : F.IsPairing A) : ∑ x, witness A x = 0 := by
  rw [witness_sum_on, Finset.inter_univ, Finset.inter_univ, Finset.card_image_of_injOn ha.first,
    Finset.card_image_of_injOn ha.second, sub_self]

private theorem witness_test {A : Finset (X × X)} (ha : F.IsPairing A)
    (hc : ∀ U ∈ F.nodes, (inside A U).card = min (F.pos U).card (F.neg U).card) :
    mass F.C / 2 - mass F.Q / 4 ≤ -test F.C (witness A) := by
  have no_cross (U : Finset X) :
      A.image Prod.snd ∩ F.pos U = ∅ ∧ A.image Prod.fst ∩ F.neg U = ∅ := by
    constructor <;> apply Finset.eq_empty_iff_forall_notMem.mpr
    · intro x hx
      obtain ⟨hy, h⟩ := Finset.mem_inter.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact (ha.ends e he).2.1 (Finset.mem_inter.mp h).2
    · intro x hx
      obtain ⟨hy, h⟩ := Finset.mem_inter.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_sdiff.mp h).2 (ha.ends e he).1
  have pairing (V : Finset X) :
      ∑ x, witness A x * ind V x = ((A.image Prod.fst ∩ V).card : ℝ) - (A.image Prod.snd ∩ V).card := by
    simp only [witness, sub_mul, Finset.sum_sub_distrib, ind_product]
  have add (B D : Matrix X X ℝ) : test (B+D) (witness A) = test B (witness A) + test D (witness A) := by
    simp [test, mul_add, Finset.sum_add_distrib]
  rw [mass_C, mass_Q, C, add, kernel_test, kernel_test]
  simp only [Function.comp_apply, pairing, fun U => (no_cross U).1, fun U => (no_cross U).2,
    Finset.card_empty, Nat.cast_zero, sub_zero, zero_sub]
  have node (U : Finset X) (hu : U ∈ F.nodes) :
      let a : ℝ := (F.pos U).card
      let b : ℝ := (F.neg U).card
      let p : ℝ := (A.image Prod.fst ∩ F.pos U).card
      let q : ℝ := (A.image Prod.snd ∩ F.neg U).card
      a*b - (a-b)^2/4 ≤ 2*p*q := by
    dsimp only
    have sub₁ : inside A U ⊆ A.filter (fun e => e.1 ∈ F.pos U) := by
      intro e he
      obtain ⟨he, hx, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨he, Finset.mem_inter.mpr ⟨hx, (ha.ends e he).1⟩⟩
    have sub₂ : inside A U ⊆ A.filter (fun e => e.2 ∈ F.neg U) := by
      intro e he
      obtain ⟨he, _, hy⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hy, (ha.ends e he).2.1⟩⟩
    have hp := Finset.card_le_card sub₁
    have hq := Finset.card_le_card sub₂
    rw [hc U hu, ← endpoint_count _ ha.first] at hp
    rw [hc U hu, ← endpoint_count _ ha.second] at hq
    have hm := Nat.mul_le_mul hp hq
    have hreal := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at hreal
    rcases le_total ((F.pos U).card : ℝ) (F.neg U).card with hab | hba
    · rw [min_eq_left hab] at hreal
      nlinarith only [hreal, sq_nonneg (3*((F.pos U).card : ℝ) - (F.neg U).card)]
    · rw [min_eq_right hba] at hreal
      nlinarith only [hreal, sq_nonneg (3*((F.neg U).card : ℝ) - (F.pos U).card)]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun U hu => ?_
  dsimp only [imbalance]
  linarith only [mul_le_mul_of_nonneg_left (node U hu) (F.weight_pos U hu).le]

/-- Lemma 3.5 (i)–(iv). The oriented pairing defines the balanced witness in the last four clauses. -/
theorem signed_forests :
    F.Q.trace = ∑ U ∈ F.nodes, F.weight U * U.card ∧
    mass F.Q = ∑ U ∈ F.nodes, F.weight U * F.imbalance U ^ 2 ∧
    mass F.C = 2 * ∑ U ∈ F.nodes, F.weight U * (F.pos U).card * (F.neg U).card ∧
    ∃ A : Finset (X × X), F.IsPairing A ∧
      (∀ U ∈ F.nodes, (inside A U).card = min (F.pos U).card (F.neg U).card) ∧
      (∑ e ∈ A, F.C e.1 e.2) = F.J ∧
      (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * U.card) ≤
        1/2 * (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * F.imbalance U ^ 2) + 5/2 * F.J ∧
      (∀ R, F.IsRoot R → ∑ x ∈ R, witness A x = 0) ∧ (∑ x, witness A x) = 0 ∧
      (∀ x, |witness A x| ≤ 1) ∧ mass F.C / 2 - mass F.Q / 4 ≤ -test F.C (witness A) := by
  obtain ⟨A, ha, hc⟩ := F.exists_pairing
  exact ⟨F.trace_Q, F.mass_Q, F.mass_C, A, ha, hc, F.pairing_weight ha hc, F.large_nodes,
    fun _ => F.witness_root ha, F.witness_sum ha, witness_abs A, F.witness_test ha hc⟩

end
end AngularRank.SignedForest

/-! ## Finite random priorities in the trace part of Lemma 3.6

An outcome is a permutation of the edges followed by a fixed numbering. Swapping
two edges gives a bijection between the orders in which either is first in a
given neighborhood. All averages are finite sums.
-/

namespace AngularRank.ForestPriorities

open scoped Classical
noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

private def priority (o : Equiv.Perm E) (x : E) := Fintype.equivFin E (o x)
private def First (s : Finset E) (o : Equiv.Perm E) (x : E) := ∀ y ∈ s, priority o x ≤ priority o y
private def wins (s : Finset E) (x : E) := Finset.univ.filter (fun o => First s o x)

omit [DecidableEq E] in
private theorem first_unique {s : Finset E} {o : Equiv.Perm E} {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hf : First s o x) (hg : First s o y) : x = y :=
  o.injective ((Fintype.equivFin E).injective (le_antisymm (hf y hy) (hg x hx)))

/-- Counting first positions by swapping two candidates in a uniform permutation. -/
private theorem wins_card {s : Finset E} {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (wins s x).card = (wins s y).card := by
  let t := Equiv.swap x y
  have hm (z : E) (hz : z ∈ s) : t z ∈ s := by
    by_cases h : z = x
    · simpa [t, h] using hy
    by_cases h' : z = y
    · simpa [t, h'] using hx
    simpa [t, Equiv.swap_apply_of_ne_of_ne h h'] using hz
  have hxy (o : Equiv.Perm E) (h : First s o x) : First s (t.trans o) y := by
    intro z hz
    simpa [priority, t] using h (t z) (hm z hz)
  have hyx (o : Equiv.Perm E) (h : First s o y) : First s (t.trans o) x := by
    intro z hz
    simpa [priority, t] using h (t z) (hm z hz)
  apply Finset.card_bij' (fun o _ => t.trans o) (fun o _ => t.trans o)
  · exact fun o ho => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy o (Finset.mem_filter.mp ho).2⟩
  · exact fun o ho => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx o (Finset.mem_filter.mp ho).2⟩
  all_goals intro o _; ext z; simp [t]

private theorem count_first {s : Finset E} {x : E} (hx : x ∈ s) :
    s.card * (wins s x).card = Fintype.card (Equiv.Perm E) := by
  have one (o : Equiv.Perm E) : (s.filter (First s o)).card = 1 := by
    obtain ⟨a, ha, hm⟩ := s.exists_min_image (priority o) ⟨x, hx⟩
    apply Finset.card_eq_one.mpr
    exact ⟨a, Finset.ext fun b => by
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => first_unique h.1 ha h.2 hm, fun h => h ▸ ⟨ha, hm⟩⟩⟩
  calc
    _ = ∑ y ∈ s, (wins s y).card := by
      rw [Finset.sum_congr rfl (fun y hy => wins_card hy hx)]
      simp
    _ = ∑ o : Equiv.Perm E, (s.filter (First s o)).card := by
      simp only [wins, Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [one]

/-- Finite-order averaging in Lemma 3.6. Each edge competes with at most D−1 others. -/
theorem sum_le_of_priorities (neighbors : E → Finset E) (weight : E → ℝ) (D : ℕ) (B : ℝ)
    (hself : ∀ e, e ∈ neighbors e) (hcard : ∀ e, (neighbors e).card ≤ D)
    (hw : ∀ e, 0 ≤ weight e)
    (hkeep : ∀ p : E → Fin (Fintype.card E), Function.Injective p →
      (∑ e : E with ∀ d ∈ neighbors e, p e ≤ p d, weight e) ≤ B) :
    ∑ e, weight e ≤ D * B := by
  let orders := Fintype.card (Equiv.Perm E)
  have ho : 0 < (orders : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ ho).mp
  calc
    _ = ∑ e, (orders : ℝ) * weight e := Finset.mul_sum ..
    _ ≤ ∑ e, (D : ℝ) * ((wins (neighbors e) e).card * weight e) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hn := (count_first (hself e)).symm.le.trans (Nat.mul_le_mul_right _ (hcard e))
      have hr : (orders : ℝ) ≤ (D : ℝ) * (wins (neighbors e) e).card := by exact_mod_cast hn
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr (hw e)
    _ = (D : ℝ) * ∑ o : Equiv.Perm E, ∑ e : E with First (neighbors e) o e, weight e := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [wins, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ D * (∑ _ : Equiv.Perm E, B) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun o _ => by
        refine le_trans (le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))) (hkeep (priority o)
          ((Fintype.equivFin E).injective.comp o.injective))
        ext e
        constructor <;> intro he <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (Nat.cast_nonneg _)
    _ = _ := by simp [orders]; ring

end
end AngularRank.ForestPriorities

/-! ## The matching projected to the index set in Lemma 3.6 -/

namespace AngularRank.SignedForest

open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X] {n : ℕ} (F : SignedForest X)

/-- The priority argument in the proof of the first inequality of Lemma 3.6. -/
theorem projected_matching {A : Finset (X × X)} (ha : F.IsPairing A) (π : X → Fin n)
    (m : ℕ) (hm : 1 ≤ m) (hfiber : ∀ i, (Finset.univ.filter fun x => π x = i).card ≤ m)
    (W : Mat n) (hsym : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hdom : ∀ x y, F.Common x y → ¬(x ∈ F.positive ↔ y ∈ F.positive) → F.C x y ≤ W (π x) (π y)) :
    (∑ e ∈ A, F.C e.1 e.2) ≤ (2 * (m : ℝ) - 1) * matchingMax (fun i j => |W i j|) := by
  classical
  let a (e : ↥A) := π e.val.1
  let b (e : ↥A) := π e.val.2
  let w (e : ↥A) := F.C e.val.1 e.val.2
  have posw (e : ↥A) : 0 < w e :=
    F.C_pos (ha.ends _ e.2).1 (ha.ends _ e.2).2.1 (ha.ends _ e.2).2.2
  have bound (e : ↥A) : w e ≤ W (a e) (b e) := hdom _ _ (ha.ends _ e.2).2.2
    (fun h => (ha.ends _ e.2).2.1 (h.mp (ha.ends _ e.2).1))
  have distinct (e : ↥A) : a e ≠ b e := by
    intro h
    have ht := (posw e).trans_le (bound e)
    simp [h, hdiag] at ht
  let incident (i : Fin n) := Finset.univ.filter fun e : ↥A => a e = i ∨ b e = i
  have degree (i : Fin n) : (incident i).card ≤ m := by
    let label (e : ↥A) := if a e = i then e.val.1 else e.val.2
    apply le_trans _ (hfiber i)
    apply Finset.card_le_card_of_injOn label
    · intro e he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp he).2 with h | h
      · rw [show label e = e.val.1 by simp [label, h]]
        exact h
      · by_cases h' : a e = i
        · rw [show label e = e.val.1 by simp [label, h']]
          exact h'
        · rw [show label e = e.val.2 by simp [label, h']]
          exact h
    · intro e he f hf h
      apply Subtype.ext
      dsimp only [label] at h
      split at h <;> split at h
      · exact ha.first e.2 f.2 h
      · exact ((ha.ends _ f.2).2.1 (h ▸ (ha.ends _ e.2).1)).elim
      · exact ((ha.ends _ e.2).2.1 (h.symm ▸ (ha.ends _ f.2).1)).elim
      · exact ha.second e.2 f.2 h
  let nbr (e : ↥A) := incident (a e) ∪ incident (b e)
  have self (e : ↥A) : e ∈ nbr e := by simp [nbr, incident]
  have size (e : ↥A) : (nbr e).card ≤ 2*m-1 := by
    have h := Finset.card_union_add_card_inter (incident (a e)) (incident (b e))
    have hn : 0 < (incident (a e) ∩ incident (b e)).card :=
      Finset.card_pos.mpr ⟨e, by simp [incident]⟩
    dsimp only [nbr]
    have := degree (a e)
    have := degree (b e)
    omega
  have hkeep (p : ↥A → Fin (Fintype.card ↥A)) (hp : Function.Injective p) :
      (∑ e : ↥A with ∀ d ∈ nbr e, p e ≤ p d, w e) ≤ matchingMax (fun i j => |W i j|) := by
    let kept := Finset.univ.filter fun e : ↥A => ∀ d ∈ nbr e, p e ≤ p d
    let edge (e : ↥A) := (min (a e) (b e), max (a e) (b e))
    have touch (e : ↥A) (i) : (edge e).1 = i ∨ (edge e).2 = i ↔ e ∈ incident i := by
      by_cases hab : a e ≤ b e
      · simp [edge, incident, min_eq_left hab, max_eq_right hab]
      · simp [edge, incident, min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab), or_comm]
    have neighbor {i} {e f : ↥A} (he : e ∈ incident i) (hf : f ∈ incident i) : f ∈ nbr e := by
      rcases (Finset.mem_filter.mp he).2 with h | h
      · exact Finset.mem_union_left _ (h ▸ hf)
      · exact Finset.mem_union_right _ (h ▸ hf)
    have unique {e f : ↥A} (he : e ∈ kept) (hf : f ∈ kept) {i} (ei : e ∈ incident i) (fi : f ∈ incident i) :
        e = f := hp (le_antisymm ((Finset.mem_filter.mp he).2 f (neighbor ei fi))
          ((Finset.mem_filter.mp hf).2 e (neighbor fi ei)))
    have hinj : Set.InjOn edge (kept : Set ↥A) := by
      intro e he f hf h
      exact unique he hf ((touch e (edge e).1).mp (Or.inl rfl))
        ((touch f (edge e).1).mp (Or.inl (congrArg Prod.fst h.symm)))
    have matchProj : IsMatching (kept.image edge) := by
      constructor
      · intro z hz
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
        exact lt_of_le_of_ne (min_le_max ..) (fun h => distinct e (by
          by_cases hab : a e ≤ b e <;> simp_all [edge, min_def, max_def]))
      · intro i
        apply Finset.card_le_one_iff.mpr
        intro z z' hz hz'
        obtain ⟨hmem, hi⟩ := Finset.mem_filter.mp hz
        obtain ⟨hmem', hi'⟩ := Finset.mem_filter.mp hz'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem'
        exact congrArg edge (unique he hf ((touch e i).mp hi) ((touch f i).mp hi'))
    calc
      _ ≤ ∑ e ∈ kept, |W (edge e).1 (edge e).2| := by
        refine Finset.sum_le_sum fun e _ => (bound e).trans ?_
        by_cases hab : a e ≤ b e
        · simpa [edge, min_eq_left hab, max_eq_right hab] using le_abs_self (W (a e) (b e))
        · simpa [edge, min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab), ← hsym (a e) (b e)]
            using le_abs_self (W (a e) (b e))
      _ = ∑ z ∈ kept.image edge, |W z.1 z.2| := by rw [Finset.sum_image hinj]
      _ ≤ _ := matchingSum_le_matchingMax (fun i j => |W i j|) matchProj
  have result := ForestPriorities.sum_le_of_priorities nbr w (2*m-1) _ self size (fun e => (posw e).le) hkeep
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one] at result
  rw [← Finset.sum_coe_sort A (fun e => F.C e.1 e.2)]
  exact result

end
end AngularRank.SignedForest

/-! ## Independent root signs in the mass estimate of Lemma 3.6 -/

namespace AngularRank.SignedForest

open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] (F : SignedForest X)

def rootOf (x : X) : Option (Finset X) :=
  if h : ∃ R, F.IsRoot R ∧ x ∈ R then some h.choose else none

theorem rootOf_eq_some {x : X} {R : Finset X} :
    F.rootOf x = some R ↔ F.IsRoot R ∧ x ∈ R := by
  unfold rootOf
  split
  next h =>
    rw [Option.some.injEq]
    obtain ⟨hs, hx⟩ := h.choose_spec
    constructor
    · rintro rfl
      exact ⟨hs, hx⟩
    · rintro ⟨hr, hy⟩
      rcases F.laminar _ hs.1 _ hr.1 with hd | h₁ | h₂
      · exact (Finset.disjoint_left.mp hd hx hy).elim
      · exact (hs.2 _ hr.1 h₁).symm
      · exact hr.2 _ hs.1 h₂
  next h => simp only [reduceCtorEq, false_iff]; exact fun hh => h ⟨R, hh⟩

theorem common_root {x y : X} (h : F.Common x y) : F.rootOf x = F.rootOf y := by
  obtain ⟨U, hu, hx, hy⟩ := h
  obtain ⟨R, hr, hsub⟩ := F.exists_root hu
  exact (F.rootOf_eq_some.mpr ⟨hr, hsub hx⟩).trans (F.rootOf_eq_some.mpr ⟨hr, hsub hy⟩).symm

private theorem witness_outside {A : Finset (X × X)} (ha : F.IsPairing A) {x : X}
    (hx : F.rootOf x = none) : witness A x = 0 := by
  have absent {y z : X} (hc : F.Common y z) : y ≠ x ∧ z ≠ x := by
    obtain ⟨U, hu, hy, hz⟩ := hc
    obtain ⟨R, hr, hsub⟩ := F.exists_root hu
    exact ⟨fun he => by have := F.rootOf_eq_some.mpr ⟨hr, hsub hy⟩; simp_all,
      fun he => by have := F.rootOf_eq_some.mpr ⟨hr, hsub hz⟩; simp_all⟩
  have hf : x ∉ A.image Prod.fst := by
    rintro h
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
    exact (absent (ha.ends _ he).2.2).1 eq
  have hg : x ∉ A.image Prod.snd := by
    rintro h
    obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
    exact (absent (ha.ends _ he).2.2).2 eq
  simp [witness, ind, hf, hg]

variable [Fintype X]

theorem signed_sum_zero {A : Finset (X × X)} (ha : F.IsPairing A) (s : Option (Finset X) → ℝ) :
    ∑ x, s (F.rootOf x) * witness A x = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ F.rootOf]
  apply Finset.sum_eq_zero
  intro r _
  calc
    _ = s r * ∑ x with F.rootOf x = r, witness A x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = 0 := by
      apply mul_eq_zero_of_right
      cases r with
      | none => exact Finset.sum_eq_zero fun x hx => F.witness_outside ha (Finset.mem_filter.mp hx).2
      | some R =>
        by_cases hr : F.IsRoot R
        · have eq : Finset.univ.filter (fun x => F.rootOf x = some R) = R := by ext; simp [rootOf_eq_some, hr]
          rw [eq]; exact F.witness_root ha hr
        · simp [rootOf_eq_some, hr]

def spin (b : Bool) : ℝ := if b then 1 else -1

private theorem spin_product {T : Type*} [DecidableEq T] [Fintype T] (i j : T) :
    (∑ s : T → Bool, spin (s i) * spin (s j)) = if i = j then (Fintype.card (T → Bool) : ℝ) else 0 := by
  classical
  by_cases he : i = j
  · subst j
    have sq (b) : spin b * spin b = 1 := by cases b <;> norm_num [spin]
    simp [sq]
  · let flip (s : T → Bool) (k : T) := if k = i then !(s k) else s k
    have invol : Function.Involutive flip := fun s => by funext k; by_cases hk : k = i <;> simp [flip, hk]
    have neg (s : T → Bool) : spin (flip s i) * spin (flip s j) = -(spin (s i) * spin (s j)) := by
      cases hi : s i <;> cases hj : s j <;> simp [flip, Ne.symm he, hi, hj, spin]
    have h := Equiv.sum_comp invol.toPerm (fun s => spin (s i) * spin (s j))
    change (∑ s, spin (flip s i) * spin (flip s j)) = _ at h
    simp only [neg, Finset.sum_neg_distrib] at h
    rw [if_neg he]
    linarith

omit [DecidableEq X] in
/-- The finite average over all root-sign assignments kills the cross-root terms in Lemma 3.6. -/
theorem root_sign_average {T : Type*} [DecidableEq T] [Fintype T] (r : X → T) (b : X → X → ℝ)
    (B : ℝ) (h : ∀ s : T → Bool, (∑ x, ∑ y, (spin (s (r x)) * spin (s (r y))) * b x y) ≤ B) :
    (∑ x, ∑ y, if r x = r y then b x y else 0) ≤ B := by
  have hc : 0 < (Fintype.card (T → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = ∑ x, ∑ y, ∑ s : T → Bool, (spin (s (r x)) * spin (s (r y))) * b x y := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, spin_product]
      split_ifs <;> simp
    _ = ∑ s : T → Bool, ∑ x, ∑ y, (spin (s (r x)) * spin (s (r y))) * b x y := by
      calc
        _ = ∑ x, ∑ s : T → Bool, ∑ y, (spin (s (r x)) * spin (s (r y))) * b x y :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ _ : T → Bool, B := Finset.sum_le_sum fun s _ => h s
    _ = _ := by simp

def H {n : ℕ} (π : X → Fin n) (W : Mat n) :=
  ∑ x, ∑ y, if F.Common x y ∧ (x ∈ F.positive ↔ y ∈ F.positive) then max (W (π x) (π y)) 0 else 0

/-- The termwise comparison inside a root in the last paragraph of Lemma 3.6. -/
theorem compare_root_terms {n : ℕ} (π : X → Fin n) (W : Mat n)
    (hdom : ∀ x y, F.Common x y → ¬(x ∈ F.positive ↔ y ∈ F.positive) → F.C x y ≤ W (π x) (π y))
    {A : Finset (X × X)} (ha : F.IsPairing A) :
    -test F.C (witness A) - F.H π W ≤
      ∑ x, ∑ y, if F.rootOf x = F.rootOf y then -(witness A x * witness A y) * W (π x) (π y) else 0 := by
  have wf (x : X) : (x ∈ F.positive → witness A x = 0 ∨ witness A x = 1) ∧
      (x ∉ F.positive → witness A x = 0 ∨ witness A x = -1) := by
    have hf : x ∈ A.image Prod.fst → x ∈ F.positive := by
      rintro h; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact (ha.ends e he).1
    have hg : x ∈ A.image Prod.snd → x ∉ F.positive := by
      rintro h; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact (ha.ends e he).2.1
    unfold witness ind
    split_ifs <;> simp_all
  unfold test H
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hc : F.Common x y
  · rw [if_pos (F.common_root hc)]
    by_cases hs : x ∈ F.positive ↔ y ∈ F.positive
    · rw [if_pos ⟨hc, hs⟩, F.C_apply, if_pos hs]
      by_cases hx : x ∈ F.positive
      · rcases (wf x).1 hx with h | h <;> rcases (wf y).1 (hs.mp hx) with k | k <;> simp [h,k]
      · rcases (wf x).2 hx with h | h <;> rcases (wf y).2 (fun h => hx (hs.mpr h)) with k | k <;>
          simp [h,k]
    · rw [if_neg (fun h => hs h.2), sub_zero, ← neg_mul]
      apply mul_le_mul_of_nonneg_left (hdom x y hc hs)
      by_cases hx : x ∈ F.positive
      · have hy : y ∉ F.positive := fun h => hs (iff_of_true hx h)
        rcases (wf x).1 hx with h | h <;> rcases (wf y).2 hy with k | k <;> simp [h,k]
      · have hy : y ∈ F.positive := by by_contra h; exact hs (iff_of_false hx h)
        rcases (wf x).2 hx with h | h <;> rcases (wf y).1 hy with k | k <;> simp [h,k]
  · have hm : F.M x y = 0 := by
      rw [M, kernel_apply]
      apply Finset.sum_eq_zero
      intro U hu
      by_cases hx : x ∈ U
      · have hy : y ∉ U := fun hy => hc ⟨U, hu, hx, hy⟩
        simp [ind, hy]
      · simp [ind, hx]
    simp only [hc, false_and, if_false, F.C_apply, hm, ite_self, mul_zero, neg_zero, sub_zero]
    split_ifs with he
    · cases hr : F.rootOf x with
      | none => simp [F.witness_outside ha hr]
      | some R =>
        have hx := F.rootOf_eq_some.mp hr
        have hy := F.rootOf_eq_some.mp (he ▸ hr : F.rootOf y = some R)
        exact (hc ⟨R, hx.1.1, hx.2, hy.2⟩).elim
    · exact le_rfl

end
end AngularRank.SignedForest

/-! ## Lemma 3.6, projection from the signed labels to the indices -/

namespace AngularRank.SignedForest

open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X] {n : ℕ} (F : SignedForest X)

private def push (π : X → Fin n) (v : X → ℝ) (i : Fin n) :=
  ∑ x with π x = i, v x

omit [DecidableEq X] in
/-- Expanding the fiber sums in the projected test of Lemma 3.6. -/
private theorem push_sum (π : X → Fin n) (v : X → ℝ) (f : Fin n → ℝ) :
    ∑ i, push π v i * f i = ∑ x, v x * f (π x) := by
  rw [← Finset.sum_fiberwise Finset.univ π (fun x => v x * f (π x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

omit [DecidableEq X] in
private theorem quad_push (π : X → Fin n) (v : X → ℝ) (W : Mat n) :
    quad W (push π v) = ∑ x, ∑ y, (v x * v y) * W (π x) (π y) := by
  rw [quad_eq_sum]
  simp only [mul_assoc, ← Finset.mul_sum, push_sum]

/-- All sign assignments yield admissible tests after normalization by the fiber bound. -/
private theorem sign_test (π : X → Fin n) (m : ℕ) (hm : 1 ≤ m)
    (hfiber : ∀ i, (Finset.univ.filter fun x => π x = i).card ≤ m)
    (W : Mat n) {A : Finset (X × X)} (ha : F.IsPairing A) (s : Option (Finset X) → Bool) :
    (∑ x, ∑ y, (spin (s (F.rootOf x)) * spin (s (F.rootOf y))) *
      (-(witness A x * witness A y) * W (π x) (π y))) ≤ (m : ℝ)^2 * zValue W := by
  let t (x : X) := spin (s (F.rootOf x)) * witness A x
  let u := push π t
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz : (∑ i, u i / m) = 0 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [show ∑ i, u i = ∑ x, t x from Finset.sum_fiberwise _ _ _]
    exact mul_eq_zero_of_left (F.signed_sum_zero ha (spin ∘ s)) _
  have hb (i) : |u i / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hm', div_le_one hm']
    calc
      _ ≤ ∑ x with π x = i, |t x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x with π x = i, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        dsimp only [t]
        rw [abs_mul]
        cases h : s (F.rootOf x) <;> simpa [spin] using witness_abs A x
      _ ≤ _ := by simpa using (show ((Finset.univ.filter fun x => π x = i).card : ℝ) ≤ m by exact_mod_cast hfiber i)
  have htest := mul_le_mul_of_nonneg_left (neg_quad_le_zValue W hz hb) (sq_nonneg (m : ℝ))
  have scale : (m : ℝ)^2 * quad W (fun i => u i / m) = quad W u := by
    simp only [quad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [mul_neg, scale] at htest
  change -(quad W (push π t)) ≤ _ at htest
  simpa only [quad_push, ← Finset.sum_neg_distrib, t, mul_neg, neg_mul, mul_assoc,
    mul_left_comm, mul_comm] using htest

/-- Lemma 3.6. A common node is equivalent to a common root. H sums over ordered
same-sign pairs in a common root, including diagonal terms. -/
theorem projection (_hn : 2 ≤ n) (π : X → Fin n) (m : ℕ) (hm : 1 ≤ m)
    (hfiber : ∀ i, (Finset.univ.filter fun x => π x = i).card ≤ m)
    (W : Mat n) (hsymm : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (hdom : ∀ x y, F.Common x y → ¬(x ∈ F.positive ↔ y ∈ F.positive) → F.C x y ≤ W (π x) (π y)) :
    (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * U.card) ≤
      1/2 * (∑ U ∈ F.nodes with 2 ≤ U.card, F.weight U * F.imbalance U ^ 2) +
      5/2 * (2 * (m : ℝ) - 1) * matchingMax (fun i j => |W i j|) ∧
    mass F.C ≤ 2 * (m : ℝ)^2 * zValue W + 1/2 * mass F.Q + 2 * F.H π W := by
  obtain ⟨_, _, _, A, ha, _, hJ, hlarge, _, _, _, htest⟩ := F.signed_forests
  have hmatch := F.projected_matching ha π m hm hfiber W hsymm hdiag hdom
  rw [hJ] at hmatch
  constructor
  · linarith only [hlarge, hmatch]
  · have hmean := root_sign_average F.rootOf
      (fun x y => -(witness A x * witness A y) * W (π x) (π y)) _
      (F.sign_test π m hm hfiber W ha)
    have hterms := (F.compare_root_terms π W hdom ha).trans hmean
    linarith only [htest, hterms]

end
end AngularRank.SignedForest
