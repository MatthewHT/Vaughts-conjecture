/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationFamily
import Transfer.BaseMatch

/-!
# The initial finite copy over any prescribed pair of nodes

Only the two ancestor chains through level m are used. There are no
representatives in the description. The fibres are closed because
the bound in the strong subset test for the empty tuple is one.
-/

namespace Transfer.Concrete.Menu
open VaughtChallenge Skeleton

noncomputable section
open scoped Classical

variable {K : Menu} {M N : NatModel K.theory} {w : ℕ → Prop}

def moveValue (o : (K.sortedBase M).I ≃o (K.sortedBase N).I) (z : ℕ) : ℕ :=
  if h : mem M.val .value z then Value.val (o (⟨z,h⟩ : Value M.val)) else 0

theorem move_val (o : (K.sortedBase M).I ≃o (K.sortedBase N).I) (x : Value M.val) :
    moveValue (M := M) (N := N) o x.val = Value.val (o x) :=
  dite_eq_left x.property

/-- Constants with precision at the retained levels are the only ones
needed to run the finite back-and-forth. -/
def mapScale (o : (K.sortedBase M).I ≃o (K.sortedBase N).I)
    (matchCuts : ∀ i, w (i+1) → o ((K.sortedBase M).t i) = (K.sortedBase N).t i) :
    Scale M.val N.val w where
  f := moveValue o
  g := moveValue o.symm
  dom {z} hz := by
    rw [move_val o (⟨z,hz⟩ : Value M.val)]
    exact Value.property _
  ran {z} hz := by
    rw [move_val o.symm (⟨z,hz⟩ : Value N.val)]
    exact Value.property _
  left {z} hz := by
    let x : Value M.val := ⟨z,hz⟩
    change moveValue o.symm (moveValue o x.val) = _
    erw [move_val o x,move_val o.symm (o x),OrderIso.symm_apply_apply]
  right {z} hz := by
    let x : Value N.val := ⟨z,hz⟩
    change moveValue o (moveValue o.symm x.val) = _
    erw [move_val o.symm x,move_val o (o.symm x),OrderIso.apply_symm_apply]
  order {a b} ha hb := by
    let x : Value M.val := ⟨a,ha⟩
    let y : Value M.val := ⟨b,hb⟩
    change _ ↔ lt N.val (moveValue o x.val) (moveValue o y.val)
    rw [move_val o x,move_val o y]
    have eq (u v : (K.sortedBase M).I) : u < v ↔ o u < o v := o.lt_iff_lt.symm
    exact eq x y
  cuts {i a b} hi ha hb := by
    have x : a = Value.val ((K.sortedBase M).t i) :=
      (cut_iff (K.parts M).1 (K.parts M).2.1 i a).mp ha
    have y : b = Value.val ((K.sortedBase N).t i) :=
      (cut_iff (K.parts N).1 (K.parts N).2.1 i b).mp hb
    rw [x,y,move_val o ((K.sortedBase M).t i),matchCuts i hi]

def thin (m : ℕ) : Description where
  h := m
  p := m
  a := m+1
  b := 0
  less i j := i < j
  cuts i := i
  level i := i.val
  par i := ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  over := Fin.elim0
  image _ _ := none
  size _ _ := 0
  labels _ _ := ∅
  time _ _ := none

theorem ancestors (M : NatModel K.theory) (m) (x : Level M.val m) :
    ∃ z : ℕ → ℕ, z m = x.val ∧ ∀ i, i ≤ m → mem M.val (.node i) (z i) ∧
      (0 < i → parent M.val (i-1) (z i) (z (i-1))) := by
  induction m with
  | zero =>
    refine ⟨fun _ => x.val,rfl,?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨x.property,by omega⟩
  | succ m ih =>
    let y := up (K.parts M).1 (K.parts M).2.1 m x
    obtain ⟨z,last,step⟩ := ih y
    let t := fun i => if i = m+1 then x.val else z i
    refine ⟨t,ite_eq_left rfl,?_⟩
    intro i hi
    by_cases h : i = m+1
    · subst i
      simp only [t,ite_eq_left rfl,Nat.add_sub_cancel,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self m)),last]
      exact ⟨x.property,fun _ => (up_iff _ _ m x y).mpr rfl⟩
    · have hp : i-1 ≠ m+1 := by omega
      simp only [t,ite_eq_right h,ite_eq_right hp]
      exact step i (by omega)

def values (M : NatModel K.theory) (m : ℕ) (i : Fin m) :=
  Value.val ((K.sortedBase M).t i.val)

theorem values_ok (M : NatModel K.theory) (m) :
    (thin m).Parameters M.val (values M m) := by
  refine ⟨?_,fun i => Value.property ((K.sortedBase M).t i.val),?_,?_⟩
  · intro i j eq
    exact Fin.ext ((K.sortedBase M).inc.injective (value_injective eq))
  · intro i j
    exact (K.sortedBase M).inc.lt_iff_lt
  · intro i
    exact (cut_iff (K.parts M).1 (K.parts M).2.1 _ _).mpr rfl

private theorem empty_strong {H : Model} {n N u k : ℕ}
    (h : k = 0) (x : Fin k → ℕ) : Strong H n N u x := by
  subst k
  refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
  intro m y _ _ pos
  have hm := m.isLt
  simp at hm
  omega

theorem thin_copy (M : NatModel K.theory) (m) (x : Level M.val m) :
    ∃ z : (thin m).Slots → ℕ, (thin m).Copy K M.val (values M m) z ∧
      z (.inl (Fin.last m)) = x.val := by
  obtain ⟨t,last,ht⟩ := ancestors M m x
  let z : (thin m).Slots → ℕ := Sum.elim (fun i => t i.val) Fin.elim0
  refine ⟨z,⟨?_,values_ok M m,?_,?_,?_,?_⟩,last⟩
  · refine ⟨⟨(0 : Fin (m+1)),rfl⟩,fun i => Nat.le_of_lt_succ i.isLt,?_,fun j => Fin.elim0 j⟩
    intro i hi
    exact Nat.sub_add_cancel hi
  · refine ⟨?_,fun i => (ht i.val (Nat.le_of_lt_succ i.isLt)).1,
      fun i => (ht i.val (Nat.le_of_lt_succ i.isLt)).2,fun j => Fin.elim0 j⟩
    rintro (i|r) (j|s) eq
    · have hi := (ht i.val (Nat.le_of_lt_succ i.isLt)).1
      have hj := (ht j.val (Nat.le_of_lt_succ j.isLt)).1
      change t i.val = t j.val at eq
      rw [eq] at hi
      have h : SortId.node i.val = .node j.val := (K.parts M).1.unique hi hj
      exact congrArg Sum.inl (Fin.ext (SortId.node.inj h))
    · exact Fin.elim0 s
    · exact Fin.elim0 r
    · exact Fin.elim0 r
  · exact fun _ _ r => Fin.elim0 r
  · intro i _
    apply empty_strong
    have he : (thin m).fibre i = (∅ : Finset (Fin 0)) := by
      ext j
      exact Fin.elim0 j
    rw [he]
    rfl
  · intro i k r h
    have a : k.val < 0+1 := k.isLt
    exact absurd h.1 (Nat.not_lt_of_le (Nat.le_of_lt_succ a))

/-- A starter uses precisely the two ancestor chains. In particular,
the initial pair is retained in the limit of the back-and-forth. -/
theorem starter (e : Scale M.val N.val w) (m : ℕ)
    (wd : ∀ i, i ≤ m → w i) (x : Level M.val m) (y : Level N.val m) :
    ∃ T : Match K e, ∀ (a : Ground M.val w) (b : Ground N.val w),
      a.val = x.val → b.val = y.val → T.Pair a b := by
  obtain ⟨z,l,ex⟩ := thin_copy M m x
  obtain ⟨u,r,ey⟩ := thin_copy N m y
  have eq : e.f ∘ values M m = values N m := by
    funext j
    exact e.cuts (wd _ j.isLt)
      ((cut_iff (K.parts M).1 (K.parts M).2.1 _ _).mpr rfl)
      ((cut_iff (K.parts N).1 (K.parts N).2.1 _ _).mpr rfl)
  refine ⟨⟨thin m,wd,values M m,z,u,l,by erw [eq]; exact r⟩,?_⟩
  exact fun a b ha hb => ⟨.inl (Fin.last m),ex.trans ha.symm,ey.trans hb.symm⟩

end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.starter

