import Target
import Mathlib

/-!
A subgroup inherits the same p-length bound in the exact convention of the frozen target.
The restriction can create repeated terms. They must be removed because the target uses
a strictly descending series.

Motivation:
https://github.com/lean4human/L4H-20261217-085740-8B1D-UniformPLengthOfNormalClosure/issues/2#issuecomment-7928106722
-/

namespace KourovkaPLength

variable {G : Type} [Group G]

private def allowedStep (p : ℕ) (lower upper : Subgroup G) : Prop :=
  lower ≤ upper ∧ (lower.subgroupOf upper).Normal ∧
    (Nat.Coprime (lower.relIndex upper) p ∨ ∃ j : ℕ, lower.relIndex upper = p ^ j)

private noncomputable def countedLayers (p : ℕ) (series : ℕ → Subgroup G) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => p ∣ (series (i + 1)).relIndex (series i)).card

private theorem countedLayers_succ (p : ℕ) (series : ℕ → Subgroup G) (n : ℕ) :
    countedLayers p series (n + 1) = countedLayers p (fun i => series (i + 1)) n +
      (if p ∣ (series 1).relIndex (series 0) then 1 else 0) := by
  classical
  simpa only [countedLayers, Nat.count_eq_card_filter_range] using
    Nat.count_succ' (fun i => p ∣ (series (i + 1)).relIndex (series i)) n

private theorem strictify (p : ℕ) (prime : p.Prime) (n : ℕ)
    (series : ℕ → Subgroup G) (steps : ∀ i < n, allowedStep p (series (i + 1)) (series i)) :
    ∃ (m : ℕ) (strict : ℕ → Subgroup G), strict 0 = series 0 ∧ strict m = series n ∧
      (∀ i < m, strict (i + 1) < strict i ∧ allowedStep p (strict (i + 1)) (strict i)) ∧
      countedLayers p strict m = countedLayers p series n := by
  induction n generalizing series with
  | zero =>
    exact ⟨0, series, rfl, rfl, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨m, tail, start, finish, tailSteps, tailCount⟩ :=
      ih (fun i => series (i + 1)) (fun i hi => steps (i + 1) (by omega))
    have first := steps 0 (by omega)
    by_cases same : series 1 = series 0
    · refine ⟨m, tail, start.trans same, finish, tailSteps, ?_⟩
      rw [tailCount, countedLayers_succ, same, Subgroup.relIndex_self]
      simp [prime.not_dvd_one]
    · let strict : ℕ → Subgroup G
        | 0 => series 0
        | i + 1 => tail i
      refine ⟨m + 1, strict, rfl, finish, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          change tail 0 < series 0 ∧ allowedStep p (tail 0) (series 0)
          rw [start]
          exact ⟨lt_of_le_of_ne first.1 same, first⟩
        | succ i => exact tailSteps i (by omega)
      · rw [countedLayers_succ p strict, countedLayers_succ p series]
        change countedLayers p tail m + (if p ∣ (tail 0).relIndex (series 0) then 1 else 0) = _
        rw [start, tailCount]

private theorem relIndex_restricted_dvd {lower upper : Subgroup G}
    (normal : (lower.subgroupOf upper).Normal) (K : Subgroup G) :
    (lower.subgroupOf K).relIndex (upper.subgroupOf K) ∣ lower.relIndex upper := by
  rw [Subgroup.subgroupOf, Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype]
  rw [← Subgroup.relIndex_subgroupOf (show upper ⊓ K ≤ upper from inf_le_left)]
  have eq : (upper ⊓ K).subgroupOf upper = K.subgroupOf upper := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  rw [eq]
  let _ : (lower.subgroupOf upper).Normal := normal
  exact Subgroup.relIndex_dvd_index_of_normal (lower.subgroupOf upper) (K.subgroupOf upper)

private theorem restrict_allowedStep {p : ℕ} (prime : p.Prime) (K : Subgroup G)
    {lower upper : Subgroup G} (step : allowedStep p lower upper) :
    allowedStep p (lower.subgroupOf K) (upper.subgroupOf K) := by
  obtain ⟨le, normal, kind⟩ := step
  refine ⟨Subgroup.comap_mono le, ?_, ?_⟩
  · constructor
    intro x hx g
    let x' : upper := ⟨x.val, le hx⟩
    let g' : upper := ⟨g.val.val, g.property⟩
    exact normal.conj_mem x' hx g'
  · have divides := relIndex_restricted_dvd normal K
    rcases kind with coprime | ⟨j, eq⟩
    · exact Or.inl (coprime.coprime_dvd_left divides)
    · rw [eq] at divides
      obtain ⟨k, _, power⟩ := (Nat.dvd_prime_pow prime).mp divides
      exact Or.inr ⟨k, power⟩

/-- A subgroup contained in the top term of a bounded series inherits that bound.
This also applies to a truncated upper series that begins below the ambient group. -/
theorem pLengthAtMost_of_contained_series {p b n : ℕ} (prime : p.Prime)
    (K : Subgroup G) (series : ℕ → Subgroup G) (contained : K ≤ series 0)
    (finish : series n = ⊥)
    (steps : ∀ i < n, series (i + 1) < series i ∧
      ((series (i + 1)).subgroupOf (series i)).Normal ∧
      (Nat.Coprime ((series (i + 1)).relIndex (series i)) p ∨
        ∃ j : ℕ, (series (i + 1)).relIndex (series i) = p ^ j))
    (count : ((Finset.range n).filter fun i => p ∣ (series (i + 1)).relIndex (series i)).card ≤ b) :
    pLengthAtMost p b K := by
  classical
  let restriction (i : ℕ) := (series i).subgroupOf K
  have valid (i : ℕ) (hi : i < n) : allowedStep p (series (i + 1)) (series i) := by
    obtain ⟨less, normal, kind⟩ := steps i hi
    exact ⟨less.le, normal, kind⟩
  have restrictCount : countedLayers p restriction n ≤ countedLayers p series n := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨inRange, divides⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨inRange,
      divides.trans (relIndex_restricted_dvd
        (valid i (Finset.mem_range.mp inRange)).2.1 K)⟩
  obtain ⟨m, strict, first, last, strictSteps, strictCount⟩ :=
    strictify p prime n restriction (fun i hi => restrict_allowedStep prime K (valid i hi))
  refine ⟨m, strict, ?_, ?_, ?_, ?_⟩
  · rw [first]
    exact Subgroup.subgroupOf_eq_top.mpr contained
  · rw [last]
    simp [restriction, finish]
  · intro i hi
    exact ⟨(strictSteps i hi).1, (strictSteps i hi).2.2⟩
  · change countedLayers p strict m ≤ b
    rw [strictCount]
    exact restrictCount.trans count

/-- Restrict a p-soluble series and remove duplicate subgroup intersections. -/
theorem pLengthAtMost_subgroup {p b : ℕ} (prime : p.Prime) (K : Subgroup G)
    (hasSeries : pLengthAtMost p b G) : pLengthAtMost p b K := by
  obtain ⟨_, series, start, finish, steps, count⟩ := hasSeries
  exact pLengthAtMost_of_contained_series prime K series (start ▸ le_top) finish steps count

#print axioms pLengthAtMost_of_contained_series
#print axioms pLengthAtMost_subgroup

end KourovkaPLength
