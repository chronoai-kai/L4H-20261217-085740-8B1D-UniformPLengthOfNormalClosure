import Target
import Mathlib.Tactic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Algebra

namespace PLengthNormEstimate

/-- A chain shorter than the order of the original cyclic group has a nonempty short
subchain when one takes the step defining the subgroup of prime order. -/
theorem exists_short_stride_chain (p stride size : ℕ)
    (primeSize : 2 ≤ p) (stridePositive : 0 < stride)
    (sizePositive : 0 < size) (short : size < p * stride) :
    ∃ residue count : ℕ, residue < stride ∧ 0 < count ∧ count < p ∧
      ∀ k : ℕ, residue + k * stride < size ↔ k < count := by
  by_cases first : size ≤ stride
  · refine ⟨size - 1, 1, by omega, by omega, by omega, ?_⟩
    intro k
    constructor
    · intro within
      by_contra! hk
      have step := Nat.mul_le_mul_right stride hk
      rw [one_mul] at step
      omega
    · intro within
      have zero : k = 0 := by omega
      simp [zero]
      omega
  · have larger : stride ≤ size := by omega
    have divPositive : 0 < size / stride := Nat.div_pos larger stridePositive
    have divShort : size / stride < p := (Nat.div_lt_iff_lt_mul stridePositive).2 short
    refine ⟨stride - 1, size / stride, by omega, divPositive, divShort, ?_⟩
    intro k
    have bound : k + 1 ≤ size / stride ↔ (k + 1) * stride ≤ size :=
      Nat.le_div_iff_mul_le stridePositive
    rw [Nat.add_mul, one_mul] at bound
    omega

/-- Arithmetic at the final step of the cyclic norm estimate. The total dimension is the
sum of its full-block contribution and the contribution of the short blocks. -/
theorem cyclic_norm_dimension_bound (n rank shortBlocks dimension fixed : ℕ)
    (shortBlockBound : shortBlocks ^ 2 ≤ fixed)
    (dimensionBound : dimension ≤ n * rank + (n - 1) * shortBlocks) :
    dimension ≤ n * rank + (n - 1) * Nat.sqrt fixed := by
  have root : shortBlocks ≤ Nat.sqrt fixed := (Nat.le_sqrt).2 (by simpa [pow_two] using shortBlockBound)
  exact dimensionBound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (n - 1) root) (n * rank))


/-- The norm polynomial for a cyclic group of prime-power order. Evaluation is valid even
when the cyclic operator acts on a space with a nontrivial kernel in the group action. -/
theorem cyclic_norm_prime_power {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (p e : ℕ) [Fact p.Prime] [CharP K p] (g : R) :
    ∑ i ∈ Finset.range (p ^ e), g ^ i = (g - 1) ^ (p ^ e - 1) := by
  let X : Polynomial K := Polynomial.X
  have prime : p.Prime := Fact.out
  have exponentPositive : 0 < p ^ e := pow_pos prime.pos _
  have nonzero : X - 1 ≠ 0 := by
    intro eq
    have h : Polynomial.X = (1 : Polynomial K) := sub_eq_zero.mp eq
    have coeff := congrArg (fun f : Polynomial K => f.coeff 1) h
    norm_num [Polynomial.coeff_one] at coeff
  have identity : ∑ i ∈ Finset.range (p ^ e), X ^ i = (X - 1) ^ (p ^ e - 1) := by
    apply mul_right_cancel₀ nonzero
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel exponentPositive]
    rw [sub_pow_char_pow, one_pow]
  have evaluated := congrArg (Polynomial.aeval g : Polynomial K →ₐ[K] R) identity
  simpa [X] using evaluated

end PLengthNormEstimate

#print axioms PLengthNormEstimate.exists_short_stride_chain
#print axioms PLengthNormEstimate.cyclic_norm_dimension_bound

#print axioms PLengthNormEstimate.cyclic_norm_prime_power
