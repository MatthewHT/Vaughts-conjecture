/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeClock
import Transfer.TreeCompare
import Transfer.TreeMenuGeometry
import Transfer.TreeNormalized

/-!
# Independence of the model witnessing a finite diagram

Two witnesses with the same diagram and the same placement have
identical local tables on the placed slots. The conclusion includes
absent images, pending sets, and the auxiliary order comparison.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section
variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  (s t : Sample F K D z y) (base : TupleCode V Colour)

namespace Sample

private theorem determined {A : Type} {n} {P Q : Node A n}
    (h : ∀ W, P.d W = Q.d W) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem same_fibre (v : U) : s.fibre v = t.fibre v := by
  apply determined
  intro W
  by_cases hv : hasNode y v
  · have h := s.same_count t hv (within_up W)
    rwa [subtype_up] at h
  · have e : W = ∅ := eq_empty_of_forall_notMem fun x _ =>
      hv (s.placement.point_node x.property).1
    have l := (s.fibre v).d_upper W
    have r := (t.fibre v).d_upper W
    simp only [e,card_empty,Nat.mul_zero] at l r ⊢
    exact (Nat.eq_zero_of_le_zero l).trans (Nat.eq_zero_of_le_zero r).symm

include base in
theorem same_mark (laws : K.Laws) {X} : s.mark v X ↔ t.mark v X := by
  by_cases ne : X.Nonempty
  · unfold mark
    apply and_congr_right
    intro h
    obtain ⟨a,ha⟩ := ne
    exact s.same_numbered t (s.placement.point_node (h _ ha)).1 h
  · exact iff_of_false (fun h => ne (s.listed base h laws)) (fun h => ne (t.listed base h laws))

theorem covered_iff (laws : K.Laws) {k} (x : Fin (k+1) → V) (hx : ∀ i, hasPoint y v (x i)) :
    (s.board base).Covered v x ↔ joint s.M (F.level v-1) (s.home v) (s.name v ∘ x) := by
  constructor
  · rintro ⟨X,hX,into⟩
    exact s.mark_on hX into
  · rintro ⟨B,hb,sub⟩
    let W := univ.image x
    have has : Within (hasPoint y v) W := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact hx _
    have member (j) : x j ∈ W := mem_image_of_mem _ (mem_univ _)
    have push : s.push v W ⊆ B := by
      rw [push,show W = univ.image x from rfl,image_image]
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact sub j
    exact ⟨_,s.covered laws has ⟨_,member 0⟩ ⟨B,hb,push⟩,
      fun i => Amalgam.Closure.extensive (s.fibre v) has (member i)⟩

theorem background (laws : K.Laws) {k} {x : Fin (k+1) → V}
    (hx : ∀ i, hasPoint y v (x i)) (hn : ¬(s.board base).Covered v x) :
    (s.board base).code v k x = base k x :=
  ite_eq_right (fun h => hn ((s.covered_iff base laws x hx).mpr h))

theorem same_code (laws : K.Laws) {k} (x : Fin (k+1) → V) (hx : ∀ i, hasPoint y v (x i)) :
    (s.board base).code v k x = (t.board base).code v k x := by
  by_cases h : (s.board base).Covered v x
  · obtain ⟨X,hX,into⟩ := h
    have a := s.code_here base hX k x into
    have b := t.code_here base ((s.same_mark t base laws).mp hX) k x into
    refine Prod.ext (a.1.trans ((s.same_tags t (s.placement.point_node (hx 0)).1 x hx).trans
      b.1.symm)) (propext ?_)
    rw [a.2,b.2,s.same_fibre t v]
  · have no : ¬ (t.board base).Covered v x := by
      rintro ⟨X,hX,into⟩
      exact h ⟨X,(s.same_mark t base laws).mpr hX,into⟩
    exact (s.background base laws hx h).trans (t.background base laws hx no).symm

theorem raw_edge {i r x} (e : y (.inl i) = .inl v)
    (h : y (.inr r) = .inr (F.parent v,x)) (pos : 2 ≤ F.level v) :
    (s.board base).edge v x =
      (D.image i r).bind (fun j => match y (.inr j) with
        | .inl _ => none | .inr (_,a) => some a) := by
  have eq : (s.board base).edge v x =
      (s.move v (s.name (F.parent v) x)).bind (dec s.f) := ite_eq_left pos
  rw [eq,move,s.placement.level e,s.on_node e,s.on_point h]
  have hi := s.copy.2.2.2.1 i (by rw [← s.placement.level e]; exact pos) r
  cases im : D.image i r with
  | none =>
    cases ht : Scene.move s.M (D.level i - 2) (s.x (.inl i)) (s.x (.inr r)) with
    | none => rfl
    | some a =>
      obtain ⟨j,hj,_⟩ := (hi a).mp (s.scene.move_iff.mp ht)
      rw [im] at hj
      contradiction
  | some j =>
    rw [s.scene.move_iff.mpr ((hi _).mpr ⟨j,im,rfl⟩)]
    change dec s.f (s.x (.inr j)) = _
    rw [dec,s.names]
    rfl

theorem same_edge (h : (s.board base).Edge F v) {x} (hx : hasPoint y (F.parent v) x) :
    (s.board base).edge v x = (t.board base).edge v x := by
  have pos := s.second h.1 hx h.2
  obtain ⟨i,e⟩ := h.1
  obtain ⟨r,hr⟩ := hx
  exact (s.raw_edge base e hr pos).trans (t.raw_edge base e hr pos).symm

theorem same_pending (laws : K.Laws) {X} (h : (s.board base).Pending v X) :
    (t.board base).Pending v X :=
  ⟨h.1,h.2.1,fun ⟨W,hW,sub⟩ => h.2.2 ⟨W,(s.same_mark t base laws).mpr hW,sub⟩⟩

include base in
theorem same_deadline (laws : K.Laws) {X}
    (h : (s.board base).Pending v X) : s.time v X = t.time v X := by
  obtain ⟨p,hp,eq⟩ := s.assigned base laws h
  obtain ⟨q,hq,eq'⟩ := t.assigned base laws (s.same_pending t base laws h)
  obtain ⟨a,ha⟩ := h.2.1
  exact eq.trans ((s.same_time t (s.placement.point_node (h.1 _ ha)).1 h.1 hp hq).trans eq'.symm)

end Sample

end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.Sample.same_code
#print axioms Transfer.Tree.Relabel.Sample.same_deadline

