/-
Copyright 2026 The Kourovka 17.118 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
The statement pattern is adapted from the Formal Conjectures Authors (2026).
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup

/-!
# Kourovka 17.118 under a nilpotency class bound

The zeroth lower central term is the whole group. Vanishing of term c means
class at most c. The p-th power identity allows the trivial subgroup.
These four statements are the comparison targets. The proofs are in Solution.
-/

public section

namespace Kourovka17118

/-- The bound for an arbitrary class cap, including zero. -/
theorem kourovka_17_118_upper :
    ∀ (p : ℕ), p.Prime → ∀ (c : ℕ) (G : Type) (_ : Group G), Finite G → IsPGroup p G →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥ →
      (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
        ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ c := by
  sorry

/-- In the witness, the intersection of all qualifying index-p subgroups is
the greatest characteristic subgroup satisfying the power law. Its index is
exactly p^p. The lower central term just before the vanishing term is nontrivial. -/
theorem kourovka_17_118_extremal :
    ∀ (p : ℕ), p.Prime →
      ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ ∧
        (⊤ : Subgroup G).lowerCentralSeries (p - 1) ≠ ⊥ ∧
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) ∧
        ∃ L : Subgroup G, L = sInf {H : Subgroup G | H.index = p ∧ ∀ x ∈ H, x ^ p = 1} ∧
          L.Characteristic ∧ (∀ x ∈ L, x ^ p = 1) ∧ L.index = p ^ p ∧
          ∀ K : Subgroup G, K.Characteristic → (∀ x ∈ K, x ^ p = 1) → K ≤ L := by
  sorry

/-- One example for every prime forces the matching lower bound. -/
theorem kourovka_17_118_lower :
    ∀ (p : ℕ), p.Prime →
      ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ ∧
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) ∧
        ∀ K : Subgroup G, K.Characteristic → (∀ x ∈ K, x ^ p = 1) → p ^ p ≤ K.index := by
  sorry

/-- For class at most p, p^p is the least uniform index bound. -/
theorem kourovka_17_118_optimal :
    ∀ (p : ℕ), p.Prime →
      IsLeast {b : ℕ | ∀ (G : Type) (_ : Group G), Finite G → IsPGroup p G →
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ →
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
          ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ b} (p ^ p) := by
  sorry

end Kourovka17118
