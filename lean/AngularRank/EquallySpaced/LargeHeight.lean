import AngularRank.EquallySpaced.MatrixPivot
import AngularRank.EquallySpaced.RootProximity
import AngularRank.EquallySpaced.PlaceTools

/-!
# Equally spaced directions: large height

Let `D ≥ 4` and let `z` be a nonzero element of a number field such that
`1 + z ≠ 0` and `1 + z ^ p ≠ 0` for the primes `p` between `D / 2` and `D`.
Write `A_p = altSum z p`, so that `(1 + z) * A_p = 1 + z ^ p`. If the height of
`z` is large compared with `log (2D) / D`, the normalized table with entries
`log |A_p|_v - (p - 1) log⁺ |z|_v` at the finite places `v` and
`log |σ(A_p)| - (p - 1) log⁺ |σ(z)|` at the complex embeddings `σ`, for these
primes `p`, has rank at least half the number of these primes. Only finitely
many finite places give a nonzero row. The unnormalized logarithms in a column
sum to zero by the product formula, so column `p` of the normalized table has
sum `-(p - 1)` times the height sum of `z`, which is very negative, and the
negative mass sits in entries that are private to the column.
-/

namespace AngularRank
namespace EquallySpaced

/-- A ring homomorphism commutes with the alternating sums. -/
theorem map_altSum {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (w : R) (p : ℕ) :
    f (altSum w p) = altSum (f w) p := by
  simp [altSum, map_sum, map_pow, map_neg]

/-- The normalized archimedean entry `log |A_p(x)| - (p - 1) log⁺ |x|` is the
logarithm of the alternating sum at the reflected point. -/
theorem log_norm_altSum_sub_eq_reflect {x : ℂ} (hx : x ≠ 0) {p : ℕ} (hp : 0 < p)
    (hA : altSum x p ≠ 0) :
    Real.log ‖altSum x p‖ - ((p : ℝ) - 1) * Real.posLog ‖x‖ =
      Real.log ‖altSum (reflect x) p‖ := by
  have hm : (0 : ℝ) < max 1 ‖x‖ := lt_max_of_lt_left one_pos
  rw [norm_altSum_reflect hx p, Real.log_div (norm_ne_zero_iff.mpr hA) (pow_pos hm _).ne',
    Real.log_pow, Real.posLog_eq_log_max_one (norm_nonneg x), Nat.cast_sub hp, Nat.cast_one]

section NumberField

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- At a finite place where `|z|_v ≠ 1` the normalized entry vanishes. -/
theorem log_place_altSum_sub_of_ne_one (v : FinitePlace K) {z : K} (hv : v z ≠ 1) {p : ℕ}
    (hp : 0 < p) :
    Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z) = 0 := by
  rw [place_altSum_of_ne_one v hv hp, Real.log_pow,
    Real.posLog_eq_log_max_one (apply_nonneg v z), Nat.cast_sub hp, Nat.cast_one, sub_self]

/-- At a finite place where `|z|_v = 1` the normalized entry is `log |A_p|_v`. -/
theorem log_place_altSum_sub_of_eq_one (v : FinitePlace K) {z : K} (hv : v z = 1) (p : ℕ) :
    Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z) =
      Real.log (v (altSum z p)) := by
  rw [hv, Real.posLog_one, mul_zero, sub_zero]

/-- The rank bound for large height, for an arbitrary finite set `P` of odd
primes between `D / 2` and `D`. -/
theorem large_height_rank_of_primes {z : K} (hz : z ≠ 0) (hz1 : 1 + z ≠ 0) {D : ℕ}
    (hD : 4 ≤ D) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hne2 : ∀ p ∈ P, p ≠ 2) (hlt : ∀ p ∈ P, p < D)
    (hgt : ∀ p ∈ P, D < 2 * p) (hnv : ∀ p ∈ P, 1 + z ^ p ≠ 0)
    (hΛ : 61 * (Module.finrank ℚ K : ℝ) * Real.log (2 * D) / D < heightSum z) :
    ∃ (R : Type) (_ : Fintype R) (φ : R → K → ℝ) (u v : R → ℝ), (∀ r, IsLogHom (φ r)) ∧
      (P.card : ℝ) / 2 ≤ ((placeMatrix z P φ u v).rank : ℝ) := by
  classical
  have hodd : ∀ p ∈ P, Odd p := fun p hp => (hprime p hp).odd_of_ne_two (hne2 p hp)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hprime p hp).pos
  have hmul : ∀ p ∈ P, (1 + z) * altSum z p = 1 + z ^ p := fun p hp =>
    one_add_mul_altSum_of_odd z (hodd p hp)
  have hA : ∀ p ∈ P, altSum z p ≠ 0 := by
    intro p hp h0
    have h := hmul p hp
    rw [h0, mul_zero] at h
    exact hnv p hp h.symm
  -- the finite set of finite places which matter
  have hfin : (Function.support (fun v : FinitePlace K => Real.posLog (v z)) ∪
      ⋃ p ∈ (P : Set ℕ),
        Function.support (fun v : FinitePlace K => Real.log (v (altSum z p)))).Finite :=
    (finite_support_posLog_place hz).union
      (Set.Finite.biUnion P.finite_toSet fun p hp => finite_support_log_place (hA p hp))
  obtain ⟨F, hF⟩ : ∃ F : Finset (FinitePlace K),
      (Function.support (fun v : FinitePlace K => Real.posLog (v z)) ⊆ F) ∧
      ∀ p ∈ P, Function.support (fun v : FinitePlace K => Real.log (v (altSum z p))) ⊆ F := by
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · intro v hv
      rw [Set.Finite.coe_toFinset]
      exact Or.inl hv
    · intro p hp v hv
      rw [Set.Finite.coe_toFinset]
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hp) hv)
  obtain ⟨hF2, hF1⟩ := hF
  -- the two blocks of the normalized table: complex embeddings and finite places in `F`
  let Ha : Matrix (K →+* ℂ) P ℝ := Matrix.of fun σ p =>
    Real.log ‖σ (altSum z (p : ℕ))‖ - (((p : ℕ) : ℝ) - 1) * Real.posLog ‖σ z‖
  let Hf : Matrix F P ℝ := Matrix.of fun v p =>
    Real.log ((v : FinitePlace K) (altSum z (p : ℕ))) -
      (((p : ℕ) : ℝ) - 1) * Real.posLog ((v : FinitePlace K) z)
  let φ : (K →+* ℂ) ⊕ F → K → ℝ :=
    Sum.elim (fun σ x => Real.log ‖σ x‖) (fun v x => Real.log ((v : FinitePlace K) x))
  let κ : (K →+* ℂ) ⊕ F → ℝ :=
    Sum.elim (fun σ => Real.posLog ‖σ z‖) (fun v => Real.posLog ((v : FinitePlace K) z))
  have hφ : ∀ r, IsLogHom (φ r) := by
    rintro (σ | v) a b ha hb
    · show Real.log ‖σ (a * b)‖ = Real.log ‖σ a‖ + Real.log ‖σ b‖
      rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ha))
        (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hb))]
    · show Real.log ((v : FinitePlace K) (a * b)) =
        Real.log ((v : FinitePlace K) a) + Real.log ((v : FinitePlace K) b)
      rw [map_mul, Real.log_mul (FinitePlace.pos_iff.mpr ha).ne' (FinitePlace.pos_iff.mpr hb).ne']
  have hmat : placeMatrix z P φ (fun r => κ r - φ r (1 + z)) (fun r => -κ r) =
      Matrix.fromRows Ha Hf := by
    ext r ⟨p, hp⟩
    have h1 : φ r (1 + z ^ p) = φ r (1 + z) + φ r (altSum z p) := by
      rw [← hmul p hp]
      exact hφ r _ _ hz1 (hA p hp)
    rcases r with σ | v
    · show φ (Sum.inl σ) (1 + z ^ p) + (κ (Sum.inl σ) - φ (Sum.inl σ) (1 + z)) +
          (p : ℝ) * -κ (Sum.inl σ) =
        Real.log ‖σ (altSum z p)‖ - ((p : ℝ) - 1) * Real.posLog ‖σ z‖
      rw [h1]
      show Real.log ‖σ (1 + z)‖ + Real.log ‖σ (altSum z p)‖ +
          (Real.posLog ‖σ z‖ - Real.log ‖σ (1 + z)‖) + (p : ℝ) * -Real.posLog ‖σ z‖ =
        Real.log ‖σ (altSum z p)‖ - ((p : ℝ) - 1) * Real.posLog ‖σ z‖
      ring
    · show φ (Sum.inr v) (1 + z ^ p) + (κ (Sum.inr v) - φ (Sum.inr v) (1 + z)) +
          (p : ℝ) * -κ (Sum.inr v) =
        Real.log ((v : FinitePlace K) (altSum z p)) -
          ((p : ℝ) - 1) * Real.posLog ((v : FinitePlace K) z)
      rw [h1]
      show Real.log ((v : FinitePlace K) (1 + z)) + Real.log ((v : FinitePlace K) (altSum z p)) +
          (Real.posLog ((v : FinitePlace K) z) - Real.log ((v : FinitePlace K) (1 + z))) +
          (p : ℝ) * -Real.posLog ((v : FinitePlace K) z) =
        Real.log ((v : FinitePlace K) (altSum z p)) -
          ((p : ℝ) - 1) * Real.posLog ((v : FinitePlace K) z)
      ring
  refine ⟨(K →+* ℂ) ⊕ F, inferInstance, φ, fun r => κ r - φ r (1 + z), fun r => -κ r, hφ, ?_⟩
  rw [hmat]
  -- numerical facts
  have hD4 : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hlog : 0 < Real.log (2 * (D : ℝ)) := Real.log_pos (by linarith)
  have hE : Real.log (8 * (D : ℝ) ^ 3) = 3 * Real.log (2 * (D : ℝ)) := by
    have h8 : 8 * (D : ℝ) ^ 3 = (2 * (D : ℝ)) ^ 3 := by ring
    rw [h8, Real.log_pow]
    norm_num
  have hΛ0 : 0 < heightSum z := lt_of_le_of_lt (by positivity) hΛ
  have hΛ' : 61 * (Module.finrank ℚ K : ℝ) * Real.log (2 * D) < D * heightSum z := by
    rw [div_lt_iff₀ hDpos] at hΛ
    linarith
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := NumberField.Embeddings.card K ℂ
  -- the archimedean entries
  have hσz : ∀ σ : K →+* ℂ, σ z ≠ 0 := fun σ => (map_ne_zero σ).mpr hz
  have hσA : ∀ σ : K →+* ℂ, ∀ p ∈ P, altSum (σ z) p ≠ 0 := by
    intro σ p hp
    rw [← map_altSum]
    exact (map_ne_zero σ).mpr (hA p hp)
  have hHa : ∀ (σ : K →+* ℂ) (p : P), Ha σ p = Real.log ‖altSum (reflect (σ z)) (p : ℕ)‖ := by
    rintro σ ⟨p, hp⟩
    show Real.log ‖σ (altSum z p)‖ - ((p : ℝ) - 1) * Real.posLog ‖σ z‖ = _
    rw [map_altSum]
    exact log_norm_altSum_sub_eq_reflect (hσz σ) (hpos p hp) (hσA σ p hp)
  have h := rank_fromRows_ge_half Ha Hf (Real.log (8 * (D : ℝ) ^ 3))
    ((D : ℝ) / 4 * heightSum z) (by rw [hE]; positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [Fintype.card_coe] at h
  · -- `5 |A| E ≤ M`
    rw [hcard, hE]
    nlinarith [mul_nonneg hd0 hlog.le]
  · -- archimedean entries are at most `E`
    rintro σ ⟨p, hp⟩
    rw [hHa]
    exact log_norm_altSum_le (norm_reflect_le_one (hσz σ)) (hlt p hp)
  · -- at most one very negative archimedean entry in a row
    rintro σ ⟨p, hp⟩ ⟨q, hq⟩ h1 h2
    rw [hHa] at h1 h2
    exact Subtype.ext (altSum_exceptional_unique (norm_reflect_le_one (hσz σ)) (hprime p hp)
      (hprime q hq) (hne2 p hp) (hne2 q hq) (hlt p hp) (hlt q hq) h1 h2)
  · -- finite entries are nonpositive
    rintro ⟨v, hv⟩ ⟨p, hp⟩
    show Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z) ≤ 0
    by_cases h1 : v z = 1
    · rw [log_place_altSum_sub_of_eq_one v h1]
      exact Real.log_nonpos (apply_nonneg v _) (place_altSum_le_one v h1 p)
    · rw [log_place_altSum_sub_of_ne_one v h1 (hpos p hp)]
  · -- at most one nonzero finite entry in a row
    rintro ⟨v, hv⟩ ⟨p, hp⟩ ⟨q, hq⟩ h1 h2
    change Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z) ≠ 0 at h1
    change Real.log (v (altSum z q)) - ((q : ℝ) - 1) * Real.posLog (v z) ≠ 0 at h2
    by_cases hv1 : v z = 1
    · rw [log_place_altSum_sub_of_eq_one v hv1] at h1 h2
      have key : ∀ r ∈ P, Real.log (v (altSum z r)) ≠ 0 → v (altSum z r) < 1 := by
        intro r hr hne
        refine lt_of_le_of_ne (place_altSum_le_one v hv1 r) fun h => hne ?_
        rw [h, Real.log_one]
      by_contra hpq
      exact place_altSum_private v hv1 (hprime p hp) (hprime q hq) (hne2 p hp) (hne2 q hq)
        (fun h => hpq (Subtype.ext h)) (key p hp h1) (key q hq h2)
    · exact absurd (log_place_altSum_sub_of_ne_one v hv1 (hpos p hp)) h1
  · -- column sums
    rintro ⟨p, hp⟩
    have hcol := column_sum_altSum hz (hA p hp) F (hF1 p hp) hF2
    have hsumF : ∑ f : F, Hf f ⟨p, hp⟩ = ∑ v ∈ F,
        (Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z)) :=
      Finset.sum_coe_sort F fun v =>
        Real.log (v (altSum z p)) - ((p : ℝ) - 1) * Real.posLog (v z)
    have hsumA : ∑ a, Ha a ⟨p, hp⟩ = ∑ σ : K →+* ℂ,
        (Real.log ‖σ (altSum z p)‖ - ((p : ℝ) - 1) * Real.posLog ‖σ z‖) := rfl
    rw [hsumF, hsumA, hcol]
    have hp2 : (D : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast hgt p hp
    nlinarith

end NumberField

/-- Let `D ≥ 4` and let `z` be a nonzero element of a number field of degree `d`
with `1 + z ≠ 0` and `1 + z ^ p ≠ 0` for the primes `p` between `D / 2` and `D`,
whose height sum exceeds `61 d log (2D) / D`. Then there are finitely many
log-homomorphisms `φ_r` and real vectors `u`, `v` such that the table with
entries `φ_r (1 + z ^ p) + u_r + p v_r`, for these primes `p`, has rank at least
half the number of these primes. In the proof the rows are the complex
embeddings and finitely many finite places, and the entries are
`log |A_p|_v - (p - 1) log⁺ |z|_v` with `A_p = altSum z p`. -/
theorem large_height_rank {K : Type} [Field K] [NumberField K] {z : K} (hz : z ≠ 0)
    (hz1 : 1 + z ≠ 0) {D : ℕ} (hD : 4 ≤ D) (hnv : ∀ p ∈ dyadicPrimes D, 1 + z ^ p ≠ 0)
    (hΛ : 61 * (Module.finrank ℚ K : ℝ) * Real.log (2 * D) / D < heightSum z) :
    ∃ (R : Type) (_ : Fintype R) (φ : R → K → ℝ) (u v : R → ℝ), (∀ r, IsLogHom (φ r)) ∧
      ((dyadicPrimes D).card : ℝ) / 2 ≤
        ((placeMatrix z (dyadicPrimes D) φ u v).rank : ℝ) :=
  large_height_rank_of_primes hz hz1 hD (dyadicPrimes D)
    (fun _ hp => (mem_dyadicPrimes.mp hp).2.1)
    (fun _ hp => ne_two_of_mem_dyadicPrimes hD hp)
    (fun _ hp => (mem_dyadicPrimes.mp hp).1)
    (fun _ hp => (mem_dyadicPrimes.mp hp).2.2) hnv hΛ

end EquallySpaced
end AngularRank
