/-
Copyright 2026 The Kourovka 17.118 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
The statement pattern is adapted from the Formal Conjectures Authors (2026).
-/
module

public import Kourovka17118.Rotation
public import Kourovka17118.Unitriangular

/-!
# Kourovka 17.118 with a bound on the nilpotency class

In Mathlib the zeroth lower central term is the full group. Thus the vanishing
of term `c` means class at most `c`. The unrestricted question is left open.
-/

public section

namespace Kourovka17118

/-- The bound for an arbitrary class cap, including zero. -/
theorem kourovka_17_118_upper :
    ∀ (p : ℕ), p.Prime → ∀ (c : ℕ) (G : Type) (_ : Group G), Finite G → IsPGroup p G →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥ →
      (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
        ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ c := by
  intro p hp c G inst hfin hG hc hH
  exact upper p hp c G hG hc hH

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
  intro p hp
  obtain ⟨U, instU, finU, hU, hcU, f, hf, hpow⟩ := unitriangular p hp
  obtain ⟨G, instG, finG, hG, hc, hH, hi, hmax⟩ :=
    Rotation.lower_of_coordinates hp hU hcU f hf hpow
  refine ⟨G, instG, finG, hG, hc, ?_, hH, powerCore p G, rfl,
    powerCore_characteristic p G, ?_, hi, hmax⟩
  · intro hsmall
    obtain ⟨K, hK, hk, hu⟩ := upper p hp (p - 1) G hG hsmall hH
    have h := (Subgroup.index_antitone (hmax K hK hk)).trans hu
    rw [hi] at h
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hp.pos Nat.one_pos)).not_ge h
  · obtain ⟨H, hh⟩ := hH
    exact fun x hx => hh.2 x (powerCore_le hh hx)

/-- One example for every prime forces the matching lower bound. -/
theorem kourovka_17_118_lower :
    ∀ (p : ℕ), p.Prime →
      ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ ∧
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) ∧
        ∀ K : Subgroup G, K.Characteristic → (∀ x ∈ K, x ^ p = 1) → p ^ p ≤ K.index := by
  intro p hp
  obtain ⟨G, inst, fin, hG, hc, _, hH, L, _, _, _, hi, hmax⟩ :=
    kourovka_17_118_extremal p hp
  refine ⟨G, inst, fin, hG, hc, hH, fun K hK hk => ?_⟩
  exact hi ▸ Subgroup.index_antitone (hmax K hK hk)

/-- For class at most p, p^p is the least uniform index bound. -/
theorem kourovka_17_118_optimal :
    ∀ (p : ℕ), p.Prime →
      IsLeast {b : ℕ | ∀ (G : Type) (_ : Group G), Finite G → IsPGroup p G →
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ →
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
          ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ b} (p ^ p) := by
  intro p hp
  refine ⟨kourovka_17_118_upper p hp p, ?_⟩
  intro b hb
  obtain ⟨G, inst, fin, hG, hc, hH, hmin⟩ := kourovka_17_118_lower p hp
  obtain ⟨K, hK, hk, hi⟩ := hb G inst fin hG hc hH
  exact (hmin K hK hk).trans hi

end Kourovka17118
