import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index

def pLengthAtMost (p b : ℕ) (H : Type) [Group H] : Prop :=
  ∃ (n : ℕ) (N : ℕ → Subgroup H), N 0 = ⊤ ∧ N n = ⊥ ∧
    (∀ i < n, N (i + 1) < N i ∧ ((N (i + 1)).subgroupOf (N i)).Normal ∧
      (Nat.Coprime ((N (i + 1)).relIndex (N i)) p ∨
       ∃ j : ℕ, (N (i + 1)).relIndex (N i) = p ^ j)) ∧
    ((Finset.range n).filter fun i => p ∣ (N (i + 1)).relIndex (N i)).card ≤ b

def closureBound (p e b : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ n, pLengthAtMost p n G) →
    ∀ (P : Sylow p G) (A : Subgroup P), A.Normal →
      Monoid.exponent A = p ^ e →
      pLengthAtMost p b (Subgroup.normalClosure ((P : Subgroup G).subtype '' (A : Set P)))

def wishpool_target_prop : Prop :=
  ∀ e : ℕ, ∃ b : ℕ, ∀ p : ℕ, p.Prime → closureBound p e b