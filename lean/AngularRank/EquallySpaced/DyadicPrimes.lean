import AngularRank.EquallySpaced.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Equally spaced directions: primes in a dyadic interval

For all sufficiently large `m`, the number of primes `p` with `m / 2 < p < m`
is at least a constant times `m / log m`.

The proof is Erdős's proof of Bertrand's postulate, kept quantitative: for
`n ≥ 4` the central binomial coefficient `C(2n, n)` exceeds `4 ^ n / n`, while
for `n ≥ 1` its prime factors up to `2n / 3` contribute at most
`(2n) ^ √(2n) * 4 ^ (2n / 3)`, for `n > 2` there are none in `(2n / 3, n]`, and
each prime in `(n, 2n]` contributes at most `2n`. For `m ≥ 4` the primes in
`(⌊m / 2⌋, 2 ⌊m / 2⌋]` lie strictly between `m / 2` and `m`.
-/

namespace AngularRank
namespace EquallySpaced

/-- The primes `p` with `n < p ≤ 2n`. -/
def upperPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n)).filter Nat.Prime

theorem mem_upperPrimes {n p : ℕ} :
    p ∈ upperPrimes n ↔ (n < p ∧ p ≤ 2 * n) ∧ p.Prime := by
  simp [upperPrimes]

/-- The part of the central binomial coefficient supported on the primes up to
`2n / 3` is at most `(2n) ^ √(2n) * 4 ^ (2n / 3)`. -/
theorem prod_pow_factorization_centralBinom_small_le (n : ℕ) (n_pos : 0 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := by omega
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  change ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- For `n > 2`, the part of the central binomial coefficient supported on the
primes above `2n / 3` is at most `2n` to the power of the number of primes in
`(n, 2n]`. -/
theorem prod_pow_factorization_centralBinom_large_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (Nat.centralBinom n).factorization p ≤
      (2 * n) ^ (upperPrimes n).card := by
  have hsub : upperPrimes n ⊆ Finset.Ico (2 * n / 3 + 1) (2 * n + 1) := by
    intro p hp
    rw [mem_upperPrimes] at hp
    rw [Finset.mem_Ico]
    omega
  rw [← Finset.prod_subset hsub]
  · exact Finset.prod_le_pow_card _ _ _ fun p _ =>
      Nat.pow_factorization_choose_le (by omega)
  · intro p hp hpn
    rw [Finset.mem_Ico] at hp
    by_cases hprime : p.Prime
    · have hle : p ≤ n := by
        by_contra hlt
        exact hpn (mem_upperPrimes.mpr ⟨⟨by omega, by omega⟩, hprime⟩)
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle (by omega),
        pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprime, pow_zero]

/-- For `n > 2`, the central binomial coefficient is at most
`(2n) ^ √(2n) * 4 ^ (2n / 3) * (2n) ^ π`, where `π` is the number of primes in
`(n, 2n]`. -/
theorem centralBinom_le_mul_pow_card_upperPrimes (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (upperPrimes n).card := by
  rw [← n.prod_pow_factorization_centralBinom,
    ← Finset.prod_range_mul_prod_Ico _ (by omega : 2 * n / 3 + 1 ≤ 2 * n + 1)]
  exact Nat.mul_le_mul (prod_pow_factorization_centralBinom_small_le n (by omega))
    (prod_pow_factorization_centralBinom_large_le n n_large)

/-- Logarithmic form of the lower bound for the number `π` of primes in
`(n, 2n]`: for `n ≥ 4`, `(n / 3) log 4 - (√(2n) + 1) log (2n) < π log (2n)`. -/
theorem log_four_sub_lt_card_upperPrimes_mul_log (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) / 3 * Real.log 4 - ((Nat.sqrt (2 * n) : ℝ) + 1) * Real.log (2 * n) <
      ((upperPrimes n).card : ℝ) * Real.log (2 * n) := by
  have h1 : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ (upperPrimes n).card) :=
    (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
      (Nat.mul_le_mul_left _ (centralBinom_le_mul_pow_card_upperPrimes n (by omega)))
  have h2 : (4 : ℝ) ^ n < (n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * (n : ℝ)) ^ (upperPrimes n).card) := by
    exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at h3
  have h4 : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have : ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at this
    exact this
  have h5 : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  have h6 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h4 h6]

/-- For large `n`, `(√(2n) + 1) log (2n) ≤ n / 12`. -/
theorem exists_sqrt_mul_log_le :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((Nat.sqrt (2 * n) : ℝ) + 1) * Real.log (2 * n) ≤ (n : ℝ) / 12 := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := 1 / 2304) (by norm_num)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp h
  refine ⟨max ⌈a⌉₊ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hna : a ≤ (n : ℝ) :=
    (Nat.le_ceil a).trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hlog := ha (2 * n) (by linarith)
  simp only [Real.norm_eq_abs, id] at hlog
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hlog
  have hs : ((Nat.sqrt (2 * n) : ℕ) : ℝ) * (Nat.sqrt (2 * n) : ℕ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le (2 * n)
  have hs1 : (1 : ℝ) ≤ (Nat.sqrt (2 * n) : ℕ) := by
    exact_mod_cast (Nat.sqrt_pos.mpr (by omega) : 0 < Nat.sqrt (2 * n))
  have hL : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * (n : ℝ)) = L at hlog hL ⊢
  generalize ((Nat.sqrt (2 * n) : ℕ) : ℝ) = s at hs hs1 ⊢
  have hsq : ((s + 1) * L) ^ 2 ≤ ((n : ℝ) / 12) ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ 4 * (2 * (n : ℝ)) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * s + 1) (by linarith : (0 : ℝ) ≤ s - 1)]
    calc ((s + 1) * L) ^ 2 = (s + 1) ^ 2 * L ^ 2 := by ring
      _ ≤ (4 * (2 * (n : ℝ))) * (1 / 2304 * (2 * (n : ℝ))) := by gcongr
      _ = ((n : ℝ) / 12) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- For `m ≥ 4`, the primes in `(⌊m / 2⌋, 2 ⌊m / 2⌋]` lie strictly between
`m / 2` and `m`. -/
theorem upperPrimes_subset_dyadicPrimes {m : ℕ} (hm : 4 ≤ m) :
    upperPrimes (m / 2) ⊆ dyadicPrimes m := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, hpp⟩ := mem_upperPrimes.mp hp
  rw [mem_dyadicPrimes]
  refine ⟨?_, hpp, by omega⟩
  rcases Nat.lt_or_ge p m with h | h
  · exact h
  · exfalso
    have hpe : p = 2 * (m / 2) := by omega
    have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp ⟨m / 2, hpe⟩
    omega

/-- **Primes in a dyadic interval.** There is a constant `c > 0` such that for
all large `m` the number of primes `p` with `m / 2 < p < m` is at least
`c * m / log m`. -/
theorem exists_card_dyadicPrimes_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      c * (m : ℝ) / Real.log m ≤ ((dyadicPrimes m).card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_sqrt_mul_log_le
  refine ⟨1 / 18, by norm_num, 2 * n₀ + 8, fun m hm => ?_⟩
  have hn4 : 4 ≤ m / 2 := by omega
  have hcard : ((upperPrimes (m / 2)).card : ℝ) ≤ ((dyadicPrimes m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (upperPrimes_subset_dyadicPrimes (by omega))
  have hlog := log_four_sub_lt_card_upperPrimes_mul_log (m / 2) hn4
  have hev := hn₀ (m / 2) (by omega)
  have hlog4 : (3 : ℝ) / 4 ≤ Real.log 4 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at this
    linarith
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hLm : 0 < Real.log m := Real.log_pos hm1
  have hn0 : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 2)
  have h2n : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  have hL : Real.log (2 * ((m / 2 : ℕ) : ℝ)) ≤ Real.log m :=
    Real.log_le_log (by positivity) h2n
  have hL0 : 0 ≤ Real.log (2 * ((m / 2 : ℕ) : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m / 2)
    linarith
  have h1 : ((m / 2 : ℕ) : ℝ) / 6 ≤
      ((upperPrimes (m / 2)).card : ℝ) * Real.log (2 * ((m / 2 : ℕ) : ℝ)) := by
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hlog4)]
  have h3 : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (m / 2))
  rw [div_le_iff₀ hLm]
  calc 1 / 18 * (m : ℝ) ≤ ((m / 2 : ℕ) : ℝ) / 6 := by linarith
    _ ≤ ((upperPrimes (m / 2)).card : ℝ) * Real.log (2 * ((m / 2 : ℕ) : ℝ)) := h1
    _ ≤ ((dyadicPrimes m).card : ℝ) * Real.log m := by gcongr

end EquallySpaced
end AngularRank
