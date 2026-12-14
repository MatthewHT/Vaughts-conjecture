/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowsConcrete

/-!
# Reading the base of the rows in the one-sorted presentation

The points of the order and of each level retain their original codes.
The order on codes is defined by the interpretation of the order symbol.
-/
namespace Transfer.Concrete.Skeleton
open Rows
noncomputable section

variable {M : Model}

structure Value (M : Model) where
  val : ℕ
  property : mem M .value val

theorem value_injective : Function.Injective (Value.val (M := M)) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  change a = b at h
  subst b
  rfl

instance : Countable (Value M) := value_injective.countable
abbrev Level (M : Model) (n : ℕ) := {a : ℕ // mem M (.node n) a}
abbrev Points (M : Model) (n : ℕ) := {a : ℕ // mem M (ball n) a}

@[instance_reducible] def ordering (o : Ordered M) : LinearOrder (Value M) where
  le x y := x = y ∨ lt M x.val y.val
  lt x y := lt M x.val y.val
  le_refl _ := .inl rfl
  le_trans x y z a b := by
    rcases a with rfl | ha
    · exact b
    rcases b with rfl | hb
    · exact Or.inr ha
    exact Or.inr (o.2.1 _ _ _ ha hb)
  le_antisymm x y a b := by
    rcases a with rfl | ha
    · rfl
    rcases b with rfl | hb
    · rfl
    exact False.elim (o.1 _ (o.2.1 _ _ _ ha hb))
  le_total x y := by
    rcases o.2.2.1 _ _ x.property y.property with h | h | h
    · exact .inl (.inl (value_injective h))
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl | h')
      · exact o.1 _ h
      · exact o.1 _ (o.2.1 _ _ _ h h')
    · rintro ⟨rfl | h,h'⟩
      · exact False.elim (h' (Or.inl rfl))
      · exact h
  toDecidableLE := Classical.decRel _

variable (ty : signature.Typed M) (sk : Skeleton M)

theorem supports {x y} (ty : signature.Typed M) (h : lt M x y) :
    mem M .value x ∧ mem M .value y :=
  ⟨ty.support (n := 2) ⟨.lt,rfl⟩ ![x,y] h 0,
   ty.support (n := 2) ⟨.lt,rfl⟩ ![x,y] h 1⟩

def cut (n : ℕ) : Value M :=
  let e := (sk.2.2 n).1.1
  ⟨e.choose,ty.support (n := 1) ⟨.threshold n,rfl⟩ ![e.choose] e.choose_spec 0⟩

theorem cut_iff (n z : ℕ) : threshold M n z ↔ z = (cut ty sk n).val :=
  ⟨fun h => (sk.2.2 n).1.2.1 _ _ h (sk.2.2 n).1.1.choose_spec,
    by rintro rfl; exact (sk.2.2 n).1.1.choose_spec⟩

def up (n : ℕ) (x : Level M (n+1)) : Level M n :=
  let e := (sk.2.2 n).2.1 x.val x.property
  ⟨e.choose,ty.support (n := 2) ⟨.parent n,rfl⟩ ![x.val,e.choose] e.choose_spec 1⟩

theorem up_iff (n) (x : Level M (n+1)) (y : Level M n) :
    parent M n x.val y.val ↔ up ty sk n x = y :=
  ⟨fun h => Subtype.ext ((sk.2.2 n).2.2.1 _ _ _
     ((sk.2.2 n).2.1 x.val x.property).choose_spec h),
    by rintro rfl; exact ((sk.2.2 n).2.1 x.val x.property).choose_spec⟩

def base : Base := by
  letI : LinearOrder (Value M) := ordering sk.1
  refine {
    I := Value M
    ord := ordering sk.1
    small := inferInstance
    dense := ⟨?_⟩
    lo := ⟨?_⟩
    hi := ⟨?_⟩
    t := cut ty sk
    inc := strictMono_nat_of_lt_succ ?_
    X := Level M
    smallX := fun _ => inferInstance
    root := ⟨(ty.present (.node 0)).choose,(ty.present (.node 0)).choose_spec⟩
    single := fun x => Subtype.ext (sk.2.1 _ _ (ty.present (.node 0)).choose_spec x.property)
    parent := up ty sk
    onto := ?_ }
  · intro x y h
    obtain ⟨z,h₁,h₂⟩ := sk.1.2.2.2.1 x.val y.val h
    exact ⟨⟨z,(supports ty h₁).2⟩,h₁,h₂⟩
  · intro x
    obtain ⟨y,h⟩ := sk.1.2.2.2.2.1 x.val x.property
    exact ⟨⟨y,(supports ty h).1⟩,h⟩
  · intro x
    obtain ⟨y,h⟩ := sk.1.2.2.2.2.2 x.val x.property
    exact ⟨⟨y,(supports ty h).2⟩,h⟩
  · intro n
    exact (sk.2.2 n).1.2.2 _ _ (sk.2.2 n).1.1.choose_spec (sk.2.2 (n+1)).1.1.choose_spec
  · intro n y
    obtain ⟨x,h⟩ := (sk.2.2 n).2.2.2.1 y.val y.property
    have hx : mem M (.node (n+1)) x :=
      ty.support (n := 2) ⟨.parent n,rfl⟩ ![x,y.val] h 0
    exact ⟨⟨x,hx⟩,(up_iff ty sk _ _ _).mp h⟩

theorem ran (s : SortId) (z : ℕ) :
    mem M s z ↔ ∃ t : {x // mem M s x}, t.val = z :=
  ⟨fun h => ⟨⟨z,h⟩,rfl⟩,by rintro ⟨t,rfl⟩; exact t.property⟩

def coordinates : Coordinates M (base ty sk) (Points M) where
  typed := ty
  i := Value.val
  x _ := Subtype.val
  a _ := Subtype.val
  injI := value_injective
  injX _ := Subtype.val_injective
  injA _ := Subtype.val_injective
  ranI _ := ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨t,rfl⟩; exact t.property⟩
  ranX _ := ran _
  ranA _ := ran _
  order _ _ := Iff.rfl
  constants := cut_iff ty sk
  tree := up_iff ty sk

def rows (h : RowTheory M) : Expansion (base ty sk) :=
  (coordinates ty sk).expansion h

theorem reads (h : RowTheory M) :
    (coordinates ty sk).Interprets (rows ty sk h).tower (rows ty sk h).marking :=
  (coordinates ty sk).interpreted h

end
end Transfer.Concrete.Skeleton
#print axioms Transfer.Concrete.Skeleton.reads

