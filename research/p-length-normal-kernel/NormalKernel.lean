import Target

namespace PLengthNormalKernel

variable {H : Type} [Group H]

private theorem one_step (p : ℕ)
    (indexOk : Nat.Coprime (Nat.card H) p ∨ ∃ j : ℕ, Nat.card H = p ^ j) :
    pLengthAtMost p 1 H := by
  classical
  by_cases trivial : (⊥ : Subgroup H) = ⊤
  · refine ⟨0, fun _ => ⊤, rfl, trivial.symm, ?_, by simp⟩
    exact fun i hi => (Nat.not_lt_zero i hi).elim
  · let N : ℕ → Subgroup H := fun i => if i = 0 then ⊤ else ⊥
    refine ⟨1, N, by simp [N], by simp [N], ?_, ?_⟩
    · intro i hi
      have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      simp only [N, zero_add, ite_eq_left rfl, Nat.one_ne_zero, ite_false]
      refine ⟨lt_of_le_of_ne bot_le trivial, inferInstance, ?_⟩
      rw [Subgroup.relIndex_top_right, Subgroup.index_bot]
      exact indexOk
    · calc
        ((Finset.range 1).filter (fun i => p ∣ (N (i+1)).relIndex (N i))).card
          ≤ (Finset.range 1).card := Finset.card_filter_le _ _
        _ = 1 := Finset.card_range _

/-- A normal subgroup of order prime to p and p-power index supplies a chain
with at most one p-factor, including either degenerate case. -/
theorem length_one_of_normal_kernel (p : ℕ) [Fact p.Prime] (R : Subgroup H) [R.Normal]
    (coprime : Nat.Coprime (Nat.card R) p) (powerIndex : ∃ j : ℕ, R.index = p ^ j) :
    pLengthAtMost p 1 H := by
  classical
  by_cases zero : R = ⊥
  · apply one_step p
    exact Or.inr (by simpa [zero] using powerIndex)
  by_cases all : R = ⊤
  · apply one_step p
    exact Or.inl (by simpa [all, Subgroup.card_top] using coprime)
  let N : ℕ → Subgroup H := fun i => if i = 0 then ⊤ else if i = 1 then R else ⊥
  have atZero : N 0 = ⊤ := by simp [N]
  have atOne : N 1 = R := by simp [N]
  have atTwo : N 2 = ⊥ := by simp [N]
  have secondIndex : (N 2).relIndex (N 1) = Nat.card R := by
    rw [atOne, atTwo, Subgroup.relIndex_bot_left]
  refine ⟨2, N, atZero, atTwo, ?_, ?_⟩
  · intro i hi
    have position : i = 0 ∨ i = 1 := by omega
    rcases position with rfl | rfl
    · rw [atZero, show 0 + 1 = 1 by rfl, atOne]
      refine ⟨lt_of_le_of_ne le_top all, inferInstance, Or.inr ?_⟩
      rwa [Subgroup.relIndex_top_right]
    · rw [atOne, show 1 + 1 = 2 by rfl, atTwo]
      refine ⟨lt_of_le_of_ne bot_le (Ne.symm zero), inferInstance, Or.inl ?_⟩
      rwa [Subgroup.relIndex_bot_left]
  · have subset :
        (Finset.range 2).filter (fun i => p ∣ (N (i+1)).relIndex (N i)) ⊆ ({0} : Finset ℕ) := by
      intro i hi
      obtain ⟨hrange, divides⟩ := Finset.mem_filter.mp hi
      have position : i = 0 ∨ i = 1 := by
        have lt := Finset.mem_range.mp hrange
        omega
      rcases position with rfl | rfl
      · simp
      · rw [show 1 + 1 = 2 by rfl, secondIndex] at divides
        have gcdDiv := Nat.dvd_gcd divides (dvd_refl p)
        rw [coprime.gcd_eq_one] at gcdDiv
        exact ((Fact.out : p.Prime).not_dvd_one gcdDiv).elim
    exact (Finset.card_le_card subset).trans (by simp)

/-- The same bound holds in each subgroup of a group with such a kernel. -/
theorem subgroup_length_one (p : ℕ) [Fact p.Prime] (R K : Subgroup H) [R.Normal]
    (coprime : Nat.Coprime (Nat.card R) p) (powerIndex : ∃ j : ℕ, R.index = p ^ j) :
    pLengthAtMost p 1 K := by
  let J := R.subgroupOf K
  have : J.Normal := inferInstance
  have cardDiv : Nat.card J ∣ Nat.card R := by
    have eq : Nat.card J = Nat.card (R ⊓ K : Subgroup H) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).toEquiv |>.trans
        (by rw [Subgroup.subgroupOf_map_subtype])
    rw [eq]
    exact Subgroup.card_dvd_of_le inf_le_left
  have indexDiv : J.index ∣ R.index := Subgroup.relIndex_dvd_index_of_normal R K
  obtain ⟨j, hj⟩ := powerIndex
  rw [hj] at indexDiv
  obtain ⟨k, _, hpow⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp indexDiv
  exact length_one_of_normal_kernel p J (coprime.coprime_dvd_left cardDiv) ⟨k, hpow⟩

end PLengthNormalKernel

#print axioms PLengthNormalKernel.subgroup_length_one
