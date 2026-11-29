import AngularRank.GridPlane

/-! # The Whitney cells of Section 6.3 -/

namespace AngularRank.Whitney

open Grid Real Set MeasureTheory
noncomputable section

/-- Section 6.3 uses a single phase and a single rotated nested grid. -/
abbrev Sample := ℝ × Outcome

/-- The admissibility ratio of Section 6.3. -/
def a : ℝ := 1 / 100

/-- The lower Whitney constant in display `root`. -/
def b : ℝ := a / (2 + 2 * √2 * a)

/-- The weight of each geometric node in Section 6.3. -/
def w : ℝ := log 2

/-- Section 6.3 fixes a positive admissibility ratio. -/
theorem a_pos : 0 < a := by norm_num [a]
/-- The lower size constant in display `root` is positive. -/
theorem b_pos : 0 < b := by unfold b a; positivity
/-- The node weight of Section 6.3 is positive. -/
theorem w_pos : 0 < w := Real.log_pos (by norm_num)

/-- The side and label at level `k` of the sample used in Section 6.3. -/
abbrev s (g : Sample) (k : ℤ) := side g.1 k
/-- The label of the realized square used throughout Section 6.3. -/
abbrev lab (g : Sample) (k : ℤ) := gridLabel g.1 g.2 k

/-- Every level in display `depth` has positive side. -/
theorem side_pos (g : Sample) (k : ℤ) : 0 < s g k := by unfold s side; positivity

/-- In display `depth`, successive log-side lengths form an arithmetic progression. -/
theorem log_side (g : Sample) (k : ℤ) : log (s g k) = g.1 + k * w := by
  rw [s, side, log_mul (exp_ne_zero _) (zpow_ne_zero _ (by norm_num)), log_exp, log_zpow]
  rfl

/-- The parent square in display `root` has twice the side of its child. -/
theorem side_succ (g : Sample) (k : ℤ) : s g (k+1) = 2 * s g k := by
  simp [s, side, zpow_add₀]; ring

/-- The largest dyadic level whose side is at most a prescribed positive radius. -/
def below (g : Sample) (R : ℝ) : ℤ := ⌊(log R - g.1) / w⌋

/-- A cutoff on the side in Section 6.3 is an inclusive cutoff on its integer level. -/
theorem side_le_iff {g : Sample} {R : ℝ} (hR : 0 < R) {k : ℤ} :
    s g k ≤ R ↔ k ≤ below g R := by
  rw [← log_le_log_iff (side_pos g k) hR, log_side, below, Int.le_floor, le_div_iff₀ w_pos]
  constructor <;> intro h <;> linarith

/-- A lower bound on the side gives a lower level bound in the finite forest of Section 6.3. -/
theorem below_le_of_le_side {g : Sample} {R : ℝ} (hR : 0 < R) {k : ℤ} (h : R ≤ s g k) :
    below g R ≤ k := by
  have hh := log_le_log hR h
  rw [log_side] at hh
  have h' : (log R - g.1) / w ≤ k := (div_le_iff₀ w_pos).mpr (by linarith)
  exact_mod_cast (Int.floor_le _).trans h'

/-- The last dyadic side below a cutoff is more than half that cutoff, as used for annular packing. -/
theorem below_bounds (g : Sample) {R : ℝ} (hR : 0 < R) :
    s g (below g R) ≤ R ∧ R < 2 * s g (below g R) := by
  refine ⟨(side_le_iff hR).mpr le_rfl, ?_⟩
  rw [← side_succ, lt_iff_not_ge, side_le_iff hR]
  omega

/-- Side lengths increase with the level in the nested grid of Section 6.3. -/
theorem side_mono (g : Sample) : Monotone (s g) := by
  intro k l h
  rw [← log_le_log_iff (side_pos g k) (side_pos g l), log_side, log_side]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) w_pos.le) _

/-- Multiplication by this unit complex number gives the coordinates of the rotated axes. -/
def rotation (g : Sample) : ℂ := ⟨cos (g.2.1 * (2 * π)), sin (g.2.1 * (2 * π))⟩

/-- The rotation in Section 6.1 preserves radius in the Whitney geometry. -/
theorem norm_rotation (g : Sample) : ‖rotation g‖ = 1 := by
  have h := Real.sin_sq_add_cos_sq (g.2.1 * (2*π))
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp [rotation]
  nlinarith

/-- The two floor coordinates for the rotated Whitney squares of Section 6.3. -/
theorem lab_axes (g : Sample) (k : ℤ) (z : ℂ) :
    lab g k z = (cell (s g k) (shift g.2.2.1 k) ((rotation g)*z).re,
      cell (s g k) (shift g.2.2.2 k) ((rotation g)*z).im) := by
  simp [lab, gridLabel, label, sampleAt, coords, rotation, Complex.mul_re, Complex.mul_im,
    mul_comm, add_comm]

/-- Half-open coordinate bounds for the square with the specified integer label. -/
theorem cell_eq_iff {d u x : ℝ} (hd : 0 < d) (l : ℤ) :
    cell d u x = l ↔ d * (l + u) ≤ x ∧ x < d * (l + u + 1) := by
  rw [cell, Int.floor_eq_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · rw [mul_comm, ← le_div_iff₀ hd]; linarith
    · rw [mul_comm, ← div_lt_iff₀ hd]; linarith
  · rintro ⟨h₁,h₂⟩
    rw [mul_comm, ← le_div_iff₀ hd] at h₁
    rw [mul_comm, ← div_lt_iff₀ hd] at h₂
    constructor <;> linarith

/-- Each coordinate difference used in the Section 6.3 diameter bound is at most the side. -/
private theorem coord_diff {d u x y : ℝ} (hd : 0 < d) (h : cell d u x = cell d u y) :
    |x - y| ≤ d := by
  have hx := (cell_eq_iff hd _).mp h
  have hy := (cell_eq_iff hd _).mp (rfl : cell d u y = _)
  apply abs_le.mpr
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

/-- Section 6.3, the Euclidean diameter bound for a common square. -/
theorem diameter {g : Sample} {k : ℤ} {x y : ℂ} (h : lab g k x = lab g k y) :
    ‖x - y‖ ≤ √2 * s g k := by
  rw [lab_axes, lab_axes, Prod.mk.injEq] at h
  have h₁ := sq_le_sq' (abs_le.mp (coord_diff (side_pos g k) h.1)).1 (abs_le.mp (coord_diff (side_pos g k) h.1)).2
  have h₂ := sq_le_sq' (abs_le.mp (coord_diff (side_pos g k) h.2)).1 (abs_le.mp (coord_diff (side_pos g k) h.2)).2
  have he := Complex.sq_norm (rotation g * (x-y))
  rw [norm_mul, norm_rotation, one_mul, mul_sub, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (side_pos g k).le)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- Section 6.3, admissibility of the cell of `x`, expressed by its distance inequality
at every point of the half-open square. -/
def Admissible (g : Sample) (k : ℤ) (x : ℂ) :=
  ∀ y, lab g k y = lab g k x → s g k ≤ a * ‖y‖

/-- Admissibility in Section 6.3 depends only on the square containing the point. -/
theorem adm_congr {g : Sample} {k : ℤ} {x y : ℂ} (h : lab g k x = lab g k y) :
    Admissible g k x ↔ Admissible g k y := by simp only [Admissible, h]

/-- Section 6.3 observes that every subcell of an admissible cell is admissible. -/
theorem adm_down {g : Sample} {k l : ℤ} {x : ℂ} (h : Admissible g l x) (hkl : k ≤ l) :
    Admissible g k x :=
  fun y hy => (side_mono g hkl).trans (h y (nested_cells _ _ hkl hy))

/-- The diameter argument for display `root` gives an explicit sufficient condition for admissibility. -/
theorem adm_small {g : Sample} {k : ℤ} {x : ℂ}
    (h : s g k * (1 + √2*a) ≤ a * ‖x‖) : Admissible g k x := by
  intro y hy
  have ht := norm_le_norm_sub_add x y
  have hd := diameter hy.symm
  nlinarith [mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left hd _)) a_pos.le]

/-- The maximal admissible level of the Whitney cell at a nonzero point. -/
def rootLevel (g : Sample) (x : ℂ) := sSup {k : ℤ | Admissible g k x}

/-- The maximal admissible cell of a nonzero point in Section 6.3 exists and is greatest by level. -/
theorem root_spec (g : Sample) {x : ℂ} (hx : x ≠ 0) :
    IsGreatest {k : ℤ | Admissible g k x} (rootLevel g x) := by
  have hp := norm_pos_iff.mpr hx
  have hden : 0 < 1 + √2*a := by positivity [a_pos]
  have hr := div_pos (mul_pos a_pos hp) hden
  have hn : ({k : ℤ | Admissible g k x}).Nonempty :=
    ⟨below g _, adm_small ((le_div_iff₀ hden).mp (below_bounds g hr).1)⟩
  have hb : BddAbove {k : ℤ | Admissible g k x} :=
    ⟨below g (a * ‖x‖), fun k hk => (side_le_iff (mul_pos a_pos hp)).mp (hk x rfl)⟩
  exact ⟨Int.csSup_mem hn hb, fun _ hk => le_csSup hb hk⟩

/-- The admissible cells through a point in Section 6.3 are exactly the levels up to its root. -/
theorem adm_iff {g : Sample} {k : ℤ} {x : ℂ} (hx : x ≠ 0) :
    Admissible g k x ↔ k ≤ rootLevel g x :=
  ⟨fun h => (root_spec g hx).2 h, adm_down (root_spec g hx).1⟩

/-- The two inequalities in display `root` for every sample. -/
theorem root_bounds (g : Sample) {x : ℂ} (hx : x ≠ 0) :
    b * ‖x‖ < s g (rootLevel g x) ∧ s g (rootLevel g x) ≤ a * ‖x‖ := by
  have hp : ¬Admissible g (rootLevel g x + 1) x := by rw [adm_iff hx]; omega
  have h := lt_of_not_ge (mt adm_small hp)
  rw [side_succ] at h
  refine ⟨?_, (root_spec g hx).1 x rfl⟩
  unfold b
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity [a_pos])]
  linarith only [h]

/-- An admissible Whitney cell cannot contain both signed copies of a nonzero point. -/
theorem no_antipodes {g : Sample} {k : ℤ} {x : ℂ} (h : Admissible g k x) :
    lab g k x ≠ lab g k (-x) := by
  intro he
  have hd := diameter he
  rw [sub_neg_eq_add, ← two_mul, norm_mul] at hd
  norm_num at hd
  have h₁ := h x rfl
  have h₂ : √2 ≤ (2:ℝ) := by norm_num
  have hs := side_pos g k
  unfold a at h₁
  nlinarith [mul_le_mul_of_nonneg_right h₂ hs.le]

end
end AngularRank.Whitney
