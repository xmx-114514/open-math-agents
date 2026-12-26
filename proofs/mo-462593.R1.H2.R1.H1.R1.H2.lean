import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1

-- Step mo-462593.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction mo-462593.R1.H2.R1.H1.R1
-- Credit: @xmx-114514

open Equiv DihedralGroup
namespace HexagonFusion

-- The three nonidentity elements of the Klein group are double swaps.
def v : DihedralGroup 2 → Perm (Fin 4)
  | r i => if i = 0 then 1 else swap 0 1 * swap 2 3
  | sr i => if i = 0 then swap 0 2 * swap 1 3 else swap 0 3 * swap 1 2

def c (i : Multiplicative (ZMod 3)) : Perm (Fin 4) :=
  if i.toAdd = 0 then 1 else if i.toAdd = 1 then swap 0 1 * swap 1 2 else swap 1 2 * swap 0 1

def tri : DihedralGroup 3 → Perm (Fin 3)
  | r i => if i = 0 then 1 else if i = 1 then swap 0 1 * swap 1 2 else swap 1 2 * swap 0 1
  | sr i => if i = 0 then swap 1 2 else if i = 1 then swap 0 2 else swap 0 1

def klein : DihedralGroup 2 →* alternatingGroup (Fin 4) where
  toFun x := ⟨v x, by
    rw [Perm.mem_alternatingGroup]
    cases x <;> simp only [v] <;> split <;> simp⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := by
    have h : ∀ x y : DihedralGroup 2, ∀ i, v (x*y) i = v x (v y i) := by decide +kernel
    intro x y
    exact Subtype.ext (Perm.ext (h x y))

def cycle : Multiplicative (ZMod 3) →* alternatingGroup (Fin 4) where
  toFun x := ⟨c x, by
    rw [Perm.mem_alternatingGroup]
    unfold c
    split_ifs <;> simp⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := by
    have h : ∀ x y, ∀ i, c (x*y) i = c x (c y i) := by decide +kernel
    intro x y
    exact Subtype.ext (Perm.ext (h x y))

def triangle : DihedralGroup 3 →* Perm (Fin 3) where
  toFun := tri
  map_one' := rfl
  map_mul' := by
    have h : ∀ x y, ∀ i, tri (x*y) i = tri x (tri y i) := by decide +kernel
    exact fun x y => Perm.ext (h x y)

def half : DihedralGroup 2 →* DihedralGroup 6 where
  toFun
    | r i => r (3 * i.val)
    | sr i => sr (3 * i.val)
  map_one' := rfl
  map_mul' := by decide +kernel

def third : Multiplicative (ZMod 3) →* DihedralGroup 6 where
  toFun i := r (2 * i.toAdd.val)
  map_one' := rfl
  map_mul' := by decide +kernel

-- Both copies have the same rotations, but different reflection parity.
def liftTri (b : ZMod 6) : DihedralGroup 3 →* DihedralGroup 6 where
  toFun
    | r i => r (2 * i.val)
    | sr i => sr (b + 2 * i.val)
  map_one' := rfl
  map_mul' := by revert b; decide +kernel

end HexagonFusion
open HexagonFusion

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1.H2 := by
  have hv : Function.Injective klein := by
    have h : ∀ x y, v x 0 = v y 0 → x = y := by decide +kernel
    exact fun x y e => h x y (congrArg (fun g : alternatingGroup (Fin 4) => g.val 0) e)
  have hc : Function.Injective cycle := by
    have h : ∀ x y, c x 0 = c y 0 → x = y := by decide +kernel
    exact fun x y e => h x y (congrArg (fun g : alternatingGroup (Fin 4) => g.val 0) e)
  have ht : Function.Bijective triangle := by
    apply (Nat.bijective_iff_injective_and_card triangle).mpr
    constructor
    · have h : ∀ x y, tri x 0 = tri y 0 → tri x 1 = tri y 1 → x = y := by decide +kernel
      exact fun x y e => h x y (congrFun (congrArg DFunLike.coe e) 0)
        (congrFun (congrArg DFunLike.coe e) 1)
    · rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rfl
  have hd : Function.Injective half := by unfold Function.Injective; decide +kernel
  have hr : Function.Injective third := by unfold Function.Injective; decide +kernel
  have hl : ∀ b, Function.Injective (liftTri b) := by unfold Function.Injective; decide +kernel
  let e := (MulEquiv.ofBijective triangle ht).symm
  refine ⟨klein.range, cycle.range, half.range, third.range, (liftTri 0).range, (liftTri 1).range,
    ?_, ⟨(MonoidHom.ofInjective hv).symm.trans (MonoidHom.ofInjective hd)⟩, ?_,
    ⟨(MonoidHom.ofInjective hc).symm.trans (MonoidHom.ofInjective hr)⟩, ?_,
    ⟨e.trans (MonoidHom.ofInjective (hl 0))⟩, ⟨e.trans (MonoidHom.ofInjective (hl 1))⟩⟩
  · rw [Nat.card_congr (MonoidHom.ofInjective hv).symm.toEquiv, DihedralGroup.nat_card]
  · rw [Nat.card_congr (MonoidHom.ofInjective hc).symm.toEquiv]
    exact Nat.card_zmod 3
  · intro he
    have h : sr 0 ∈ (liftTri 0).range := ⟨sr 0, rfl⟩
    rw [he] at h
    obtain ⟨x, hx⟩ := h
    exact (show ∀ y, liftTri 1 y ≠ sr 0 by decide +kernel) x hx
