/-
Copyright 2026 The Kourovka 17.118 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Tactic.NoncommRing

/-!
# The unitriangular group for the lower bound in Kourovka 17.118

The filtration records the first superdiagonal on which a matrix can be
nonzero.  Its multiplicativity controls both the lower central series and
the single entry which can survive in the p-th power of a strictly upper
triangular matrix.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka17118
namespace UT

variable {p : ℕ}

abbrev Mat (p : ℕ) := Matrix (Fin (p+1)) (Fin (p+1)) (ZMod p)

/-- The entries strictly below the n-th superdiagonal vanish. -/
def Depth (n : ℕ) (A : Mat p) : Prop :=
  ∀ i j, j.val < i.val + n → A i j = 0

namespace Depth

variable {m n : ℕ} {A B : Mat p}

theorem zero (n : ℕ) : Depth n (0 : Mat p) :=
  fun _ _ _ => rfl

theorem one : Depth 0 (1 : Mat p) := by
  intro i j h
  rw [Matrix.one_apply, ite_eq_right]
  intro he
  subst j
  omega

theorem mono (ha : Depth m A) (h : n ≤ m) : Depth n A :=
  fun i j hij => ha i j (by omega)

theorem add (ha : Depth n A) (hb : Depth n B) : Depth n (A + B) := by
  intro i j hij
  rw [Matrix.add_apply, ha i j hij, hb i j hij, zero_add]

theorem sub (ha : Depth n A) (hb : Depth n B) : Depth n (A - B) := by
  intro i j hij
  rw [Matrix.sub_apply, ha i j hij, hb i j hij, sub_zero]

theorem mul (ha : Depth m A) (hb : Depth n B) : Depth (m + n) (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : k.val < i.val + m
  · rw [ha i k hik, zero_mul]
  · rw [hb k j (by omega), mul_zero]

theorem pow (ha : Depth 1 A) (n : ℕ) : Depth n (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem eq_zero (ha : Depth n A) (h : p < n) : A = 0 :=
  Matrix.ext fun i j => ha i j (by omega)

theorem mul_sub_one (ha : Depth n (A - 1)) (hb : Depth n (B - 1)) :
    Depth n (A * B - 1) := by
  have he : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
    noncomm_ring
  rw [he]
  exact (ha.add hb).add ((ha.mul hb).mono (by omega))

end Depth

/-- The unitriangular matrices as a multiplicative submonoid. -/
def mon (p : ℕ) : Submonoid (Mat p) where
  carrier := {A | Depth 1 (A - 1)}
  one_mem' := by change Depth 1 (1 - 1 : Mat p); rw [sub_self]; exact Depth.zero _
  mul_mem' := fun ha hb => Depth.mul_sub_one ha hb

/-- We will show every element of the submonoid has finite order. -/
abbrev U (p : ℕ) := (mon p)ˣ

def mat : U p →* Mat p := (mon p).subtype.comp (Units.coeHom (mon p))

theorem mat_inj : Function.Injective (mat (p := p)) :=
  (mon p).subtype_injective.comp Units.val_injective

theorem strict (x : U p) : Depth 1 (mat x - 1) := x.val.property

theorem upper (x : U p) : Depth 0 (mat x) := by
  have h := ((strict x).mono (Nat.zero_le 1)).add Depth.one
  rwa [sub_add_cancel] at h

/-- A subgroup in the filtration by superdiagonals. -/
def level (p n : ℕ) : Subgroup (U p) where
  carrier := {x | Depth n (mat x - 1)}
  one_mem' := by
    change Depth n (mat (1 : U p) - 1)
    rw [map_one, sub_self]
    exact Depth.zero _
  mul_mem' := by
    intro x y hx hy
    change Depth n (mat (x * y) - 1)
    rw [map_mul]
    exact Depth.mul_sub_one hx hy
  inv_mem' := by
    intro x hx
    change Depth n (mat x - 1) at hx
    change Depth n (mat x⁻¹ - 1)
    have he : mat x⁻¹ - 1 = (1 - mat x) * mat x⁻¹ := by
      rw [sub_mul, one_mul, ← map_mul, mul_inv_cancel, map_one]
    rw [he]
    have h' := (Depth.zero n).sub hx
    rw [zero_sub, neg_sub] at h'
    exact h'.mul (upper x⁻¹)

theorem comm_level (n : ℕ) (x y : U p) (hx : x ∈ level p n) :
    ⁅x, y⁆ ∈ level p (n+1) := by
  change Depth n (mat x - 1) at hx
  change Depth (n+1) (mat ⁅x, y⁆ - 1)
  have he : mat ⁅x, y⁆ - 1 = (mat x * mat y - mat y * mat x) * mat (y * x)⁻¹ := by
    rw [sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, mul_inv_rev, commutatorElement_def, mul_assoc (x * y)]
  have hd : mat x * mat y - mat y * mat x =
      (mat x - 1) * (mat y - 1) - (mat y - 1) * (mat x - 1) := by
    noncomm_ring
  rw [he, hd]
  have hy := strict y
  exact ((hx.mul hy).sub ((hy.mul hx).mono (by omega))).mul (upper _)

theorem lcs_le (p n : ℕ) : (⊤ : Subgroup (U p)).lowerCentralSeries n ≤ level p (n+1) := by
  induction n with
  | zero => exact fun x _ => strict x
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    exact fun x hx y _ => comm_level _ x y (ih hx)

theorem lcs (p : ℕ) : (⊤ : Subgroup (U p)).lowerCentralSeries p = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have h : Depth (p+1) (mat x - 1) := lcs_le p p hx
  change x = 1
  apply mat_inj
  rw [map_one]
  exact sub_eq_zero.mp (h.eq_zero (by omega))

/-- Read the superdiagonal at distance one. -/
def diag (A : Mat p) (i : Fin p) : ZMod p := A i.castSucc i.succ

/-- The first superdiagonal of the nonconstant part is additive under
multiplication because the cross term has depth two. -/
def rho : U p →* Multiplicative (Fin p → ZMod p) where
  toFun x := Multiplicative.ofAdd (diag (mat x - 1))
  map_one' := by
    change Multiplicative.ofAdd (diag (mat (1 : U p) - 1)) = 1
    rw [map_one, sub_self]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (diag (mat (x*y) - 1)) =
      Multiplicative.ofAdd (diag (mat x - 1) + diag (mat y - 1))
    have he : mat x * mat y - 1 =
        (mat x - 1) + (mat y - 1) + (mat x - 1) * (mat y - 1) := by
      noncomm_ring
    rw [map_mul, he]
    apply congrArg Multiplicative.ofAdd
    funext i
    have h := (strict x).mul (strict y) i.castSucc i.succ (by simp)
    simp only [diag, Matrix.add_apply, Pi.add_apply, h, add_zero]

/-- The extreme entry is nonzero exactly when the chain of consecutive
superdiagonal entries up to that position is nonzero. -/
theorem edge_zero_iff [Fact p.Prime] {A : Mat p} (ha : Depth 1 A) (n : ℕ) (hn : n ≤ p) :
    (A ^ n) 0 ⟨n, Nat.lt_succ_of_le hn⟩ = 0 ↔
      ∃ i : Fin p, i.val < n ∧ diag A i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let j : Fin p := ⟨n, hn⟩
    have hmul : (A ^ (n+1)) 0 j.succ = (A ^ n) 0 j.castSucc * diag A j := by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _) ?_
      intro k _ hk
      by_cases hkn : k.val < n
      · rw [ha.pow n 0 k (by simpa), zero_mul]
      · rw [ha k j.succ (by
          have hne : k.val ≠ n := fun h => hk (Fin.ext h)
          change n + 1 < k.val + 1
          omega), mul_zero]
    change (A ^ (n+1)) 0 j.succ = 0 ↔ _
    rw [hmul, mul_eq_zero]
    have ih' : (A ^ n) 0 j.castSucc = 0 ↔
        ∃ i : Fin p, i.val < n ∧ diag A i = 0 := ih (by omega)
    rw [ih']
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨j, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hlt : i.val < n
      · exact Or.inl ⟨i, hlt, h⟩
      · have hij : i = j := Fin.ext (show i.val = n from by omega)
        exact Or.inr (hij ▸ h)

theorem pow_zero_iff [Fact p.Prime] {A : Mat p} (ha : Depth 1 A) :
    A ^ p = 0 ↔ ∃ i : Fin p, diag A i = 0 := by
  have h := edge_zero_iff ha p le_rfl
  constructor
  · intro he
    rw [he, Matrix.zero_apply] at h
    obtain ⟨i, _, hi⟩ := h.mp rfl
    exact ⟨i, hi⟩
  · rintro ⟨k, hk⟩
    apply Matrix.ext
    intro i j
    rw [Matrix.zero_apply]
    by_cases hlt : j.val < i.val + p
    · exact ha.pow p i j hlt
    · have hi : i = 0 := Fin.ext (show i.val = 0 from by omega)
      have hj : j = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (show j.val = p from by omega)
      rw [hi, hj]
      exact h.mpr ⟨k, k.isLt, hk⟩

theorem pow_iff [Fact p.Prime] (x : U p) :
    x ^ p = 1 ↔ ∃ i, (rho x).toAdd i = 0 := by
  have he : mat x ^ p = 1 + (mat x - 1) ^ p := by
    have h := add_pow_char_of_commute p (Commute.one_left (mat x - 1))
    rwa [← add_sub_assoc, add_sub_cancel_left, one_pow] at h
  change x ^ p = 1 ↔ ∃ i, diag (mat x - 1) i = 0
  rw [← pow_zero_iff (strict x), ← mat_inj.eq_iff, map_pow, map_one, he, add_eq_left]

theorem pow_sq [Fact p.Prime] {A : Mat p} (ha : Depth 1 (A - 1)) :
    A ^ p ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hlt : p < p ^ 2 := by
    rw [sq]
    have := Nat.mul_le_mul_left p hp.two_le
    have := hp.two_le
    omega
  have h := add_pow_char_pow_of_commute p 2 (Commute.one_left (A - 1))
  rwa [← add_sub_assoc, add_sub_cancel_left, one_pow, (ha.pow _).eq_zero hlt, add_zero] at h

theorem pgroup (p : ℕ) [Fact p.Prime] : IsPGroup p (U p) := by
  intro u
  refine ⟨2, mat_inj ?_⟩
  rw [map_pow, map_one]
  exact pow_sq (strict u)

/-- In characteristic p every strictly upper triangular matrix gives a
unit of the submonoid by adding the identity. -/
theorem lift [Fact p.Prime] {T : Mat p} (hT : Depth 1 T) :
    ∃ u : U p, mat u - 1 = T := by
  let a : mon p := ⟨1 + T, by
    change Depth 1 (1 + T - 1)
    rwa [add_sub_cancel_left]⟩
  have hp : p.Prime := Fact.out
  have ha : IsOfFinOrder a := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ 2, pow_pos hp.pos _, ?_⟩
    apply (mon p).subtype_injective
    rw [map_pow, map_one]
    exact pow_sq a.property
  refine ⟨ha.isUnit.unit, ?_⟩
  change (mon p).subtype (ha.isUnit.unit.val) - 1 = T
  rw [ha.isUnit.unit_spec]
  exact add_sub_cancel_left _ _

theorem surj (p : ℕ) [Fact p.Prime] : Function.Surjective (rho (p := p)) := by
  intro v
  let T : Mat p := Matrix.of fun i j =>
    if h : i.val < p then
      if j.val = i.val + 1 then v.toAdd ⟨i.val, h⟩ else 0
    else 0
  have ht : Depth 1 T := by
    intro i j hij
    simp [T, Nat.ne_of_lt hij]
  obtain ⟨u, hu⟩ := lift ht
  refine ⟨u, ?_⟩
  change Multiplicative.ofAdd (diag (mat u - 1)) = Multiplicative.ofAdd v.toAdd
  apply congrArg Multiplicative.ofAdd
  rw [hu]
  funext i
  simp [diag, T]

end UT

/-- The finite unitriangular example of class at most p, equipped with the
quotient onto the additive first superdiagonal and its p-th power criterion. -/
theorem unitriangular (p : ℕ) (hp : p.Prime) :
    ∃ (U : Type) (_ : Group U), Finite U ∧ IsPGroup p U ∧
      (⊤ : Subgroup U).lowerCentralSeries p = ⊥ ∧
      ∃ f : U →* Multiplicative (Fin p → ZMod p), Function.Surjective f ∧
        ∀ u : U, u ^ p = 1 ↔ ∃ i, (f u).toAdd i = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨UT.U p, inferInstance, inferInstance, UT.pgroup p, UT.lcs p,
    UT.rho, UT.surj p, UT.pow_iff⟩

end Kourovka17118
