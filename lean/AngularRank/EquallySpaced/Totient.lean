import AngularRank.EquallySpaced.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Equally spaced directions: a lower bound for Euler's function

`N ≤ φ(N) (1 + log₂ N)`: the `i`-th prime divisor of `N` is at least `i + 1`,
and `N` has at most `log₂ N` prime divisors.
-/

namespace AngularRank
namespace EquallySpaced

/-- For a finite set `s` of natural numbers `≥ 2`, the product of the elements
of `s` is at most `|s| + 1` times the product of their predecessors. -/
theorem prod_le_card_succ_mul_prod_pred (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have h2a : 2 ≤ a := hs a (Finset.mem_insert_self a s)
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a := fun p hp =>
        Finset.mem_Ico.mpr ⟨hs' p hp, ha p hp⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h
      omega
    have ih' := ih hs'
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (b + 1) * ∏ p ∈ s, p
        ≤ (b + 1) * ((s.card + 1) * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul_left _ ih'
      _ = ((b + 1) * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ ((s.card + 1 + 1) * b) * ∏ p ∈ s, (p - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (s.card + 1 + 1) * (b * ∏ p ∈ s, (p - 1)) := by ring

/-- A natural number `N` is at most `φ(N)` times one more than the number of
its prime divisors. -/
theorem le_totient_mul_card_primeFactors_succ (N : ℕ) :
    N ≤ N.totient * (N.primeFactors.card + 1) := by
  have hprime : ∀ p ∈ N.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hA := prod_le_card_succ_mul_prod_pred N.primeFactors hprime
  have hpos : 0 < ∏ p ∈ N.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := hprime p hp; omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc N * ∏ p ∈ N.primeFactors, (p - 1)
      = N.totient * ∏ p ∈ N.primeFactors, p := (Nat.totient_mul_prod_primeFactors N).symm
    _ ≤ N.totient * ((N.primeFactors.card + 1) * ∏ p ∈ N.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hA
    _ = N.totient * (N.primeFactors.card + 1) * ∏ p ∈ N.primeFactors, (p - 1) := by ring

/-- A positive integer `N` with `ω` distinct prime divisors is at least `2 ^ ω`. -/
theorem two_pow_card_primeFactors_le (N : ℕ) (hN : 0 < N) :
    2 ^ N.primeFactors.card ≤ N := by
  have hprime : ∀ p ∈ N.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ hprime
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)

/-- A lower bound for Euler's function: `N ≤ φ(N) (1 + log₂ N)` for every
positive integer `N`. -/
theorem le_totient_mul (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ≤ (N.totient : ℝ) * (1 + Real.logb 2 N) := by
  have hlog : (N.primeFactors.card : ℝ) ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hN), Real.rpow_natCast]
    exact_mod_cast two_pow_card_primeFactors_le N hN
  calc (N : ℝ) ≤ (N.totient : ℝ) * ((N.primeFactors.card : ℝ) + 1) := by
        exact_mod_cast le_totient_mul_card_primeFactors_succ N
    _ ≤ (N.totient : ℝ) * (1 + Real.logb 2 N) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end EquallySpaced
end AngularRank
