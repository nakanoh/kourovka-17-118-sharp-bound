/-
Copyright 2026 The Kourovka 17.118 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Kourovka17118.Cube

/-!
# Kourovka 17.118, the upper bound

Intersect the index-`p` subgroups satisfying the power identity. A greedy
selection argument reduces large index to a factorization with all proper
ordered subproducts in at least one selected subgroup each.
-/

@[expose] public section

namespace Kourovka17118

variable {p : ℕ} {G : Type} [Group G]

/-- The intersection of all subgroups of index `p` satisfying the power identity. -/
def powerCore (p : ℕ) (G : Type) [Group G] : Subgroup G :=
  sInf {H : Subgroup G | H.index = p ∧ ∀ x ∈ H, x ^ p = 1}

theorem powerCore_le {H : Subgroup G} (hH : H.index = p ∧ ∀ x ∈ H, x ^ p = 1) :
    powerCore p G ≤ H :=
  sInf_le hH

theorem powerCore_characteristic (p : ℕ) (G : Type) [Group G] :
    (powerCore p G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  apply Subgroup.mem_comap.mpr
  apply Subgroup.mem_sInf.mpr
  intro H hH
  have h' : (H.comap e.toMonoidHom).index = p :=
    (H.index_comap_of_surjective e.surjective).trans hH.1
  refine powerCore_le (H := H.comap e.toMonoidHom) ⟨h', ?_⟩ hx
  intro z hz
  apply e.injective
  rw [map_pow, map_one]
  exact hH.2 _ hz

private theorem inf_cons {n : ℕ} (H : Subgroup G) (F : Fin n → Subgroup G) :
    (⨅ i, (Fin.cons H F : Fin (n + 1) → Subgroup G) i) = H ⊓ ⨅ i, F i := by
  ext x
  simp only [Subgroup.mem_iInf, Subgroup.mem_inf, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- At each strict intersection the index grows by exactly `p`. -/
private theorem select_subgroups [Finite G] [Group.IsNilpotent G] (hp : p.Prime)
    (c : ℕ) (hlarge : p ^ c < (powerCore p G).index) (n : ℕ) (hn : n ≤ c + 1) :
    ∃ F : Fin n → Subgroup G,
      (∀ i, (F i).index = p ∧ ∀ x ∈ F i, x ^ p = 1) ∧ (⨅ i, F i).index = p ^ n := by
  induction n with
  | zero => exact ⟨fun _ => ⊤, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨F, hF, hind⟩ := ih (Nat.le_of_succ_le hn)
    let K := ⨅ i, F i
    have hnot : ¬K ≤ powerCore p G := by
      intro hle
      have h₁ : (powerCore p G).index ≤ p ^ n := (Subgroup.index_antitone hle).trans_eq hind
      exact hlarge.not_ge (h₁.trans (Nat.pow_le_pow_right hp.pos (Nat.le_of_succ_le_succ hn)))
    have hex : ∃ H : Subgroup G, (H.index = p ∧ ∀ x ∈ H, x ^ p = 1) ∧ ¬K ≤ H := by
      by_contra h
      apply hnot
      exact le_sInf fun H hH => by_contra fun hn' => h ⟨H, hH, hn'⟩
    obtain ⟨H, hH, hne⟩ := hex
    have hmax : IsCoatom H := Subgroup.isCoatom_of_index_prime (hH.1.symm ▸ hp)
    have hnorm : H.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hmax
    have hdiv : H.relIndex K ∣ p := hH.1 ▸ H.relIndex_dvd_index_of_normal K
    have hr : H.relIndex K = p :=
      ((Nat.dvd_prime hp).mp hdiv).resolve_left (mt Subgroup.relIndex_eq_one.mp hne)
    refine ⟨Fin.cons H F, ?_, ?_⟩
    · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hH hF
    · rw [inf_cons, Subgroup.index_inf, hr, hind, pow_succ']

/-- The intersection omitting one constraint supplements that constraint. -/
private theorem axes [Finite G] [Group.IsNilpotent G] (hp : p.Prime) {n : ℕ}
    (H : Fin n → Subgroup G) (hH : ∀ i, (H i).index = p)
    (hind : (⨅ i, H i).index = p ^ n) :
    ∃ L : Fin n → Subgroup G, (∀ i j, i ≠ j → L i ≤ H j) ∧
      ∀ i (g : G), ∃ a ∈ H i, ∃ b ∈ L i, a * b = g := by
  let L (i : Fin n) := ⨅ j : {j : Fin n // j ≠ i}, H j.val
  have hL : ∀ i j, i ≠ j → L i ≤ H j := fun i j hij =>
    iInf_le (fun j : {j : Fin n // j ≠ i} => H j.val) ⟨j, Ne.symm hij⟩
  refine ⟨L, hL, ?_⟩
  intro i g
  have hcard : Fintype.card {j : Fin n // j ≠ i} < n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
  have hsmall : (L i).index < p ^ n := by
    apply lt_of_le_of_lt (Subgroup.index_iInf_le (fun j : {j : Fin n // j ≠ i} => H j.val))
    simpa only [hH, Finset.prod_const, Finset.card_univ] using Nat.pow_lt_pow_right hp.one_lt hcard
  have hne : ¬L i ≤ H i := by
    intro hl
    have hle : L i ≤ ⨅ j, H j := by
      apply le_iInf
      intro j
      by_cases hij : i = j
      · exact hij ▸ hl
      · exact hL i j hij
    exact hsmall.not_ge (hind ▸ Subgroup.index_antitone hle)
  have hmax : IsCoatom (H i) := Subgroup.isCoatom_of_index_prime ((hH i).symm ▸ hp)
  have hnorm : (H i).Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom _ Group.normalizerCondition_of_isNilpotent hmax
  have htop : H i ⊔ L i = ⊤ :=
    hmax.2 _ (lt_iff_le_not_ge.mpr ⟨le_sup_left, fun h => hne (le_sup_right.trans h)⟩)
  apply Subgroup.mem_sup_of_normal_left.mp
  rw [htop]
  exact Subgroup.mem_top g

/-- Split a target element from right to left. The residual factor belongs to
every selected subgroup and can be absorbed into the first coordinate. -/
private theorem split_factors {n : ℕ} (H L : Fin n → Subgroup G)
    (hL : ∀ i j, i ≠ j → L i ≤ H j)
    (hs : ∀ i (g : G), ∃ a ∈ H i, ∃ b ∈ L i, a * b = g) (y : G) :
    ∃ a : G, (∀ i, a ∈ H i) ∧ ∃ x : Fin n → G, (∀ i, x i ∈ L i) ∧
      a * (List.ofFn x).prod = y := by
  induction n with
  | zero => exact ⟨y, by simp, fun _ => 1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, x, hx, hy⟩ := ih (fun i => H i.succ) (fun i => L i.succ)
      (fun i j hij => hL _ _ ((Fin.succ_injective n).ne hij)) (fun i => hs i.succ)
    obtain ⟨a, ha, b, hb, hab⟩ := hs 0 g
    refine ⟨a, Fin.forall_fin_succ.mpr ⟨ha, ?_⟩, Fin.cons b x, ?_, ?_⟩
    · intro i
      apply ((H i.succ).mul_mem_cancel_right (hL 0 i.succ (Ne.symm i.succ_ne_zero) hb)).mp
      rw [hab]
      exact hg i
    · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using And.intro hb hx
    · rw [List.ofFn_cons, List.prod_cons, ← mul_assoc, hab]
      exact hy

private theorem factorization [Finite G] [Group.IsNilpotent G] (hp : p.Prime) {c : ℕ}
    (H : Fin (c + 1) → Subgroup G) (hH : ∀ i, (H i).index = p)
    (hind : (⨅ i, H i).index = p ^ (c + 1)) (y : G) :
    ∃ x : Fin (c + 1) → G, (List.ofFn x).prod = y ∧
      ∀ i j, i ≠ j → x i ∈ H j := by
  obtain ⟨L, hL, hs⟩ := axes hp H hH hind
  obtain ⟨a, ha, x, hx, hy⟩ := split_factors H L hL hs y
  refine ⟨Fin.cons (a * x 0) (fun i : Fin c => x i.succ), ?_, ?_⟩
  · rw [List.ofFn_succ, List.prod_cons] at hy
    rw [List.ofFn_cons, List.prod_cons, mul_assoc]
    exact hy
  · rw [Fin.forall_fin_succ]
    constructor
    · intro j hj
      rw [Fin.cons_zero]
      exact (H j).mul_mem (ha j) (hL 0 j hj (hx 0))
    · intro i j hij
      rw [Fin.cons_succ]
      exact hL i.succ j hij (hx i.succ)

private theorem proper_products {n : ℕ} (H : Fin n → Subgroup G)
    (hH : ∀ i, ∀ x ∈ H i, x ^ p = 1) (x : Fin n → G)
    (hx : ∀ i j, i ≠ j → x i ∈ H j) (s : Finset (Fin n)) (hs : s ≠ Finset.univ) :
    (List.ofFn fun i : Fin n => if i ∈ s then x i else 1).prod ^ p = 1 := by
  obtain ⟨j, _, hj⟩ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ s)).mp
      (lt_of_le_of_ne (Finset.subset_univ s) hs)
  apply hH j
  apply (H j).list_prod_mem
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  split
  · rename_i hi
    exact hx i j (fun hij => hj (hij ▸ hi))
  · exact (H j).one_mem

/-- If the power identity fails on the whole group, the intersection itself
has index at most `p ^ c` for a group of class at most `c`. -/
theorem powerCore_index_le (p : ℕ) (hp : p.Prime) (c : ℕ) (G : Type) [Group G] [Finite G]
    (hG : IsPGroup p G) (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (hy : ∃ y : G, y ^ p ≠ 1) : (powerCore p G).index ≤ p ^ c := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨y, hy⟩ := hy
  apply le_of_not_gt
  intro hlarge
  obtain ⟨H, hH, hind⟩ := select_subgroups hp c hlarge (c + 1) le_rfl
  obtain ⟨x, heq, hx⟩ := factorization hp H (fun i => (hH i).1) hind y
  apply hy
  rw [← heq]
  exact cube c hc p x (proper_products H (fun i => (hH i).2) x hx)

/-- Kourovka 17.118 under the extra assumption that the nilpotency class is
at most `c`. The characteristic subgroup has index at most `p ^ c`. -/
theorem upper (p : ℕ) (hp : p.Prime) (c : ℕ) (G : Type) [Group G] [Finite G]
    (hG : IsPGroup p G) (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (h : ∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ c := by
  by_cases hall : ∀ x : G, x ^ p = 1
  · refine ⟨⊤, inferInstance, fun x _ => hall x, ?_⟩
    rw [Subgroup.index_top]
    exact Nat.one_le_pow c p hp.pos
  obtain ⟨H, hH⟩ := h
  exact ⟨powerCore p G, powerCore_characteristic p G,
    fun x hx => hH.2 x (powerCore_le hH hx),
    powerCore_index_le p hp c G hG hc (not_forall.mp hall)⟩

end Kourovka17118
