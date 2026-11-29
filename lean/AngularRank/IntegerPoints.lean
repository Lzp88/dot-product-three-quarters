import AngularRank.IntegerDefs
import AngularRank.IntegerPrefix
import AngularRank.IntegerRank
import AngularRank.RationalCoordinates

/-!
# Integer directions and integer points

Section 8 of the paper. For directions of integer vectors the second budget of Proposition 3.4 can be
replaced by the heights of the vectors: the negative part of the local matrix
at a prime is bounded by the valuations of the norms, and a matching uses
every vector once. This gives a bound that is linear in the rank, with the
logarithms of the norms as the price, and a nearly linear lower bound for the
number of dot products of integer points of bounded size.
-/

namespace AngularRank

noncomputable section

/-- **Theorem 1.4 (rank and height).** Let `(a_i, b_i)`, `i < n`, be
`n ≥ 2` integer vectors whose unit directions are in the band (so they are
nonzero and pairwise non-parallel), and let `ρ` be the multiplicative rank of
their pairwise cosines. Then
`n (n − 1) (log 3)/2 ≤ 5 ρ Σ_i log (a_i² + b_i²)`. -/
theorem rank_height_integer {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℤ)
    (hconf : BandConfiguration (RingHom.id ℝ)
      (fun i => dirX (a i) (b i)) (fun i => dirY (a i) (b i))) :
    (n : ℝ) * ((n : ℝ) - 1) * (Real.log 3 / 2) ≤
      5 * (mulRank (cosineSet (RingHom.id ℝ)
        (fun i => dirX (a i) (b i)) (fun i => dirY (a i) (b i))) : ℝ) *
        ∑ i, Real.log ((a i : ℝ) ^ 2 + (b i : ℝ) ^ 2) := by
  let N (i : Fin n) := a i ^ 2 + b i ^ 2
  have hab (i) : a i ≠ 0 ∨ b i ≠ 0 := by
    by_contra! hz
    simpa [dirX, dirY, hz.1, hz.2] using hconf.unit i
  have hN (i) : 0 < N i := by
    rcases hab i with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have castN i : (N i : ℝ) = (a i : ℝ)^2 + (b i : ℝ)^2 := by simp [N]
  have slope (i) := And.intro (hab i) (show (b i : ℝ) * dirX (a i) (b i) =
      (a i : ℝ) * dirY (a i) (b i) by dsimp [dirX, dirY]; ring)
  obtain ⟨K, _, hK, X, Y, conf, sets, signs, hr, hb⟩ :=
    TotallyReal.rational_field _ _ hconf (fun i => ⟨a i, b i, slope i⟩)
  let _ : NumberField K := hK
  let φ := Complex.ofRealHom.comp K.val.toRingHom
  have square (u : K) (z : ℝ) (he : φ u = (z : ℂ) ∨ φ u = -(z : ℂ)) : (u : ℝ)^2 = z^2 := by
    have hc : ((u : ℝ) : ℂ)^2 = (z : ℂ)^2 := by
      change (φ u)^2 = _
      rcases he with he | he <;> simp [he]
    exact_mod_cast hc
  have clear_denom (i) (k : ℤ) : (N i : ℝ) * ((k : ℝ) / Real.sqrt (N i : ℝ))^2 = (k : ℝ)^2 := by
    have hp : 0 < (N i : ℝ) := by exact_mod_cast hN i
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp
  have hx i : (N i : K) * (X i)^2 = (a i : K)^2 := by
    apply K.val.injective
    simp only [map_mul, map_pow, map_intCast]
    change (N i : ℝ) * (X i : ℝ)^2 = (a i : ℝ)^2
    rw [square (X i) _ ((signs φ i).imp And.left And.left)]
    simpa only [dirX, ← castN] using clear_denom i (a i)
  have hy i : (N i : K) * (Y i)^2 = (b i : K)^2 := by
    apply K.val.injective
    simp only [map_mul, map_pow, map_intCast]
    change (N i : ℝ) * (Y i : ℝ)^2 = (b i : ℝ)^2
    rw [square (Y i) _ ((signs φ i).imp And.right And.right)]
    simpa only [dirY, ← castN] using clear_denom i (b i)
  simpa only [sets, castN] using IntegerHeight.field_bound hn conf hr hb N a b hN hx hy

/-- **Integer points, with two logarithms.** A weaker form of Theorem 1.3,
proved first (see `RationalDirections.lean` for the theorem itself). Assume
Freiman's lemma.
There is `c > 0` such that every finite set `P` of at least two points of
`ℤ²` whose coordinates are at most `X` in absolute value has at least
`c |P| / (log (2X) · log (2|P|))` dot products. -/
theorem distinct_dot_products_integer (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (X : ℝ), 2 ≤ P.card → 1 ≤ X →
      (∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X) →
      c * (P.card : ℝ) ≤
        ((dotSet P).card : ℝ) * Real.log (2 * X) * Real.log (2 * (P.card : ℝ)) := by
  refine ⟨1/5760, by norm_num, ?_⟩
  intro P X hP hX hint
  obtain ⟨Q, _, hQP, hz, hne, hsize, harc⟩ := Reduction.exists_sector P hP
  obtain ⟨d, hd, ⟨R⟩⟩ := Reduction.exists_rays hne hz harc
  have hsector := Reduction.integer_sector_sum @rank_height_integer hFreiman hQP hd R hX hint
  have hcard : (P.card : ℝ) ≤ 24 * Q.card := by exact_mod_cast hsize
  linarith only [hcard, hsector]

end

end AngularRank
