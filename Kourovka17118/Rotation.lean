/-
Copyright 2026 The Kourovka 17.118 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kourovka17118.Upper
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic

/-!
# The cyclic fibre product for Problem 17.118

The first superdiagonal is modelled by a multiplicatively tagged vector.
We impose a relation between the first superdiagonals of all components.
Translation of the components then acts on this subgroup by automorphisms.
-/

set_option autoImplicit false

namespace Kourovka17118

open Subgroup Multiplicative

namespace Rotation

variable {p : ℕ} [NeZero p] {U : Type} [Group U]

private abbrev V (p : ℕ) := Multiplicative (Fin p → ZMod p)

private def fibre (f : U →* V p) : Subgroup (Fin p → U) where
  carrier := {u | ∀ i j, (f (u i)).toAdd j = (f (u 0)).toAdd (i + j)}
  one_mem' := by intro i j; simp
  mul_mem' := by
    intro u w hu hw i j
    simp only [Pi.mul_apply, map_mul, toAdd_mul, Pi.add_apply, hu i j, hw i j]
  inv_mem' := by
    intro u hu i j
    simp only [Pi.inv_apply, map_inv, toAdd_inv, Pi.neg_apply, hu i j]

variable (f : U →* V p)
private def headVec : fibre f →* V p :=
  f.comp ((Pi.evalMonoidHom (fun _ : Fin p => U) 0).comp (fibre f).subtype)

private theorem headVec_surjective (hf : Function.Surjective f) :
    Function.Surjective (headVec f) := by
  intro v
  choose u hu using fun i : Fin p => hf (ofAdd fun j => v.toAdd (i + j))
  have huv (i j : Fin p) : (f (u i)).toAdd j = v.toAdd (i + j) := by rw [hu]; rfl
  have h : u ∈ fibre f := by
    intro i j
    simp only [huv, zero_add]
  refine ⟨⟨u, h⟩, ?_⟩
  change f (u 0) = v
  apply toAdd.injective
  funext j
  rw [huv, zero_add]

private def turn (i : Fin p) (u : fibre f) : fibre f :=
  ⟨fun j => u.val (i + j), by
    intro j k
    change (f (u.val (i + j))).toAdd k = (f (u.val (i + 0))).toAdd (j + k)
    rw [add_zero, u.property (i+j) k, u.property i (j+k), add_assoc]⟩

private def rotate (i : Fin p) : MulAut (fibre f) where
  toFun := turn f i
  invFun := turn f (-i)
  left_inv x := Subtype.ext (funext fun j => by
    change x.val (i + (-i + j)) = x.val j
    rw [add_neg_cancel_left])
  right_inv x := Subtype.ext (funext fun j => by
    change x.val (-i + (i + j)) = x.val j
    rw [neg_add_cancel_left])
  map_mul' _ _ := rfl

private def shift (i : Fin p) (v : V p) : V p :=
  ofAdd (fun j => v.toAdd (i + j))

private theorem head_rotate (i : Fin p) (x : fibre f) :
    headVec f (rotate f i x) = shift i (headVec f x) := by
  apply toAdd.injective
  funext j
  change (f (x.val (i + 0))).toAdd j = (f (x.val 0)).toAdd (i + j)
  rw [add_zero, x.property i j]

private theorem shift_mem (K : Subgroup (fibre f)) (hK : K.Characteristic)
    (i : Fin p) (v : V p) (hv : v ∈ K.map (headVec f)) :
    shift i v ∈ K.map (headVec f) := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hv
  exact Subgroup.mem_map.mpr ⟨rotate f i x, characteristic_iff_le_comap.mp hK _ hx,
    head_rotate f i x⟩

@[instance_reducible] private def action (K : Subgroup (fibre f)) (hK : K.Characteristic) :
    MulAction (Multiplicative (Fin p)) (K.map (headVec f)) where
  smul i v := ⟨shift i.toAdd v.val, shift_mem f K hK i.toAdd v.val v.property⟩
  one_smul v := by
    apply Subtype.ext
    apply toAdd.injective
    funext j
    exact congrArg v.val.toAdd (zero_add j)
  mul_smul i k v := by
    apply Subtype.ext
    apply toAdd.injective
    funext j
    exact congrArg v.val.toAdd (by rw [toAdd_mul, add_comm i.toAdd k.toAdd, add_assoc])

private theorem fibre_class (hc : (⊤ : Subgroup U).lowerCentralSeries p = ⊥) :
    (⊤ : Subgroup (fibre f)).lowerCentralSeries p = ⊥ := by
  apply (map_eq_bot_iff_of_injective _ (fibre f).subtype_injective).mp
  rw [top_subtype_lowerCentralSeries]
  refine eq_bot_iff.mpr ((lowerCentralSeries_mono p (show fibre f ≤ ⊤ from le_top)).trans ?_)
  exact (top_lowerCentralSeries_pi_le (Gs := fun _ : Fin p => U) p).trans
    (le_of_eq ((pi_eq_bot_iff _).mpr fun _ => hc))

private theorem vec_card :
    Nat.card (V p) = p ^ p := by
  rw [Nat.card_congr (toAdd : V p ≃ (Fin p → ZMod p)), Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem coord_card : Nat.card (Multiplicative (ZMod p)) = p := by
  rw [Nat.card_congr toAdd, Nat.card_eq_fintype_card, ZMod.card]

private def firstCoord : V p →* Multiplicative (ZMod p) where
  toFun v := ofAdd (v.toAdd 0)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem fibre_hyp (hf : Function.Surjective f)
    (hpow : ∀ u : U, u ^ p = 1 ↔ ∃ i, (f u).toAdd i = 0) :
    ∃ H : Subgroup (fibre f), H.index = p ∧ ∀ x ∈ H, x ^ p = 1 := by
  let g : fibre f →* Multiplicative (ZMod p) := firstCoord.comp (headVec f)
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := headVec_surjective f hf (ofAdd fun _ => a.toAdd)
    exact ⟨x, by change firstCoord (headVec f x) = a; rw [hx]; rfl⟩
  refine ⟨g.ker, ?_, ?_⟩
  · rw [index_ker, MonoidHom.range_eq_top.mpr hg, card_top, coord_card]
  · intro x hx
    have h0 : (f (x.val 0)).toAdd 0 = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
    apply Subtype.ext
    funext i
    change (x.val ^ p) i = 1
    rw [Pi.pow_apply]
    exact (hpow _).mpr ⟨-i, by rw [x.property i (-i), add_neg_cancel, h0]⟩

omit [NeZero p] in
private theorem product_pGroup [Finite U] [Fact p.Prime] (hU : IsPGroup p U) :
    IsPGroup p (Fin p → U) := by
  obtain ⟨n, hn⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hU
  exact isPGroup_iff_exists_pow_pow_eq_one.mpr
    ⟨n, fun u => funext fun i => by rw [Pi.pow_apply, hn]; rfl⟩

private theorem fibre_le [Finite U] [Fact p.Prime] (hU : IsPGroup p U)
    (hpow : ∀ u : U, u ^ p = 1 ↔ ∃ i, (f u).toAdd i = 0)
    (K : Subgroup (fibre f)) (hK : K.Characteristic) (hk : ∀ x ∈ K, x ^ p = 1) :
    K ≤ (headVec f).ker := by
  -- A nontrivial image has a nonidentity fixed point under translation.
  let B := K.map (headVec f)
  let := action f K hK
  have hZ : IsPGroup p (Multiplicative (Fin p)) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_congr toAdd, Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
  have hpG := product_pGroup hU
  have hpB : IsPGroup p B := ((hpG.to_subgroup _).to_subgroup K).map (headVec f)
  intro x hx
  apply MonoidHom.mem_ker.mpr
  by_contra hne
  have hv : headVec f x ∈ B := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  have hd : p ∣ Nat.card B := by
    rcases hpB.card_eq_or_dvd with h | h
    · have hsub := (Nat.card_eq_one_iff_unique.mp h).1
      exact (hne (congrArg Subtype.val (hsub.elim (⟨_, hv⟩ : B) 1))).elim
    · exact h
  have h1 : (1 : B) ∈ MulAction.fixedPoints (Multiplicative (Fin p)) B := by
    exact MulAction.mem_fixedPoints.mpr fun _ => Subtype.ext rfl
  obtain ⟨v, hfix, hn⟩ := hZ.exists_fixed_point_of_prime_dvd_card_of_fixed_point B hd h1
  -- Such a point is constant. The power condition forces one coordinate to vanish.
  have heq (i : Fin p) : v.val.toAdd i = v.val.toAdd 0 := by
    have eq := (MulAction.mem_fixedPoints.mp hfix) (ofAdd i)
    have e := congrArg (fun z : B => z.val.toAdd 0) eq
    change v.val.toAdd (i + 0) = v.val.toAdd 0 at e
    rwa [add_zero] at e
  obtain ⟨y, hy, hyv⟩ := Subgroup.mem_map.mp v.property
  have hy0 : y.val 0 ^ p = 1 := by
    have hy' := congrArg (fun z : fibre f => z.val 0) (hk y hy)
    change (y.val ^ p) 0 = 1 at hy'
    rwa [Pi.pow_apply] at hy'
  obtain ⟨j, hj⟩ := (hpow _).mp hy0
  change (headVec f y).toAdd j = 0 at hj
  rw [hyv, heq] at hj
  apply hn
  apply Subtype.ext
  apply toAdd.injective
  funext i
  exact ((heq i).trans hj).symm

omit [NeZero p] in
/-- Cyclically glue together copies of a group detected by its first superdiagonal. -/
public theorem lower_of_coordinates (hp : p.Prime) [Finite U] (hU : IsPGroup p U)
    (hc : (⊤ : Subgroup U).lowerCentralSeries p = ⊥)
    (f : U →* Multiplicative (Fin p → ZMod p)) (hf : Function.Surjective f)
    (hpow : ∀ u : U, u ^ p = 1 ↔ ∃ i, (f u).toAdd i = 0) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
      (⊤ : Subgroup G).lowerCentralSeries p = ⊥ ∧
      (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) ∧
      (powerCore p G).index = p ^ p ∧
      ∀ K : Subgroup G, K.Characteristic → (∀ x ∈ K, x ^ p = 1) → K ≤ powerCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpG := product_pGroup hU
  have hG : IsPGroup p (fibre f) := hpG.to_subgroup _
  have hclass := fibre_class f hc
  have hH := fibre_hyp f hf hpow
  refine ⟨fibre f, inferInstance, inferInstance, hG, hclass, hH, ?_⟩
  have hidx : (headVec f).ker.index = p ^ p := by
    rw [index_ker, MonoidHom.range_eq_top.mpr (headVec_surjective f hf), card_top, vec_card]
  have hbad : ∃ y : fibre f, y ^ p ≠ 1 := by
    by_contra! he
    have h := index_antitone (fibre_le f hU hpow ⊤ inferInstance (fun x _ => he x))
    rw [hidx, index_top] at h
    exact (Nat.one_lt_pow hp.ne_zero hp.one_lt).not_ge h
  -- The power core lies in the kernel. The upper bound excludes strict inclusion.
  have hle : powerCore p (fibre f) ≤ (headVec f).ker := by
    obtain ⟨H, hh⟩ := hH
    exact fibre_le f hU hpow _ (powerCore_characteristic _ _)
      (fun x hx => hh.2 x (powerCore_le hh hx))
  have heq : powerCore p (fibre f) = (headVec f).ker := by
    apply hle.eq_of_not_lt
    intro hlt
    have hlt' := index_strictAnti hlt
    rw [hidx] at hlt'
    exact hlt'.not_ge (powerCore_index_le p hp p _ hG hclass hbad)
  rw [heq]
  exact ⟨hidx, fibre_le f hU hpow⟩

end Rotation

end Kourovka17118
