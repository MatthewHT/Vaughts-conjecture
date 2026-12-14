/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRoute

/-!
# Moving order parameters on a finite copy

A witness need only name the cuts through its largest level. The
assignment of these parameters and of the finitely many deadlines
can change by any embedding of their finite order diagram. In
particular we never extend this assignment to an isomorphism between
the ambient orders.
-/

namespace Transfer.Tree.Relabel.Sample
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  (s : Sample F K D z y) (base : TupleCode V Colour)

theorem push_close {X} {w : Scene.Vertex s.M} (ew : w.1 = F.level v-1)
    (eh : w.2.val = s.home v) (hx : Within (hasPoint y v) X) :
    s.push v ((s.board base).close v X) = s.scene.board.close w (s.push v X) := by
  change _ = Amalgam.Closure.close (s.scene.column w.1 w.2.val).D _
  rw [eh,ew]
  exact s.closes hx

theorem covered (laws : K.Laws) {X} (hx : Within (hasPoint y v) X) (hne : X.Nonempty)
    (h : ∃ B, numbered s.M (F.level v - 1) (s.home v) B ∧ s.push v X ⊆ B) :
    s.mark v (Amalgam.Closure.close (s.fibre v) X) := by
  obtain ⟨B,hb,sub⟩ := h
  refine ⟨Amalgam.Closure.within _ _,?_⟩
  rw [s.closes hx]
  exact ((s.scene.blocks _).decorated (s.scene.tree _) laws (s.column v)).rules.parts
    B hb (s.push v X) sub (hne.image _)

theorem pending (laws : K.Laws) {w : Scene.Vertex s.M}
    (ew : w.1 = F.level v-1) (eh : w.2.val = s.home v)
    {X} (h : (s.board base).Pending v X) :
    s.scene.board.Pending w (s.push v X) := by
  refine ⟨?_,h.2.1.image _,?_⟩
  · change Within (Owned s.M w.1 w.2.val) _
    rw [eh,ew]
    exact s.within h.1
  · rintro ⟨B,hb,sub⟩
    change numbered s.M w.1 w.2.val _ at hb
    rw [eh,ew] at hb
    exact h.2.2 ⟨_,s.covered laws h.1 h.2.1 ⟨B,hb,sub⟩,Amalgam.Closure.extensive (s.fibre v) h.1⟩

def Assigned (v : U) (X : Finset V) (p : ℕ) :=
  deadline s.M (F.level v - 1) (Scene.enumerate (s.push v X)) p

theorem clock (laws : K.Laws) {w : Scene.Vertex s.M}
    (ew : w.1 = F.level v-1) (eh : w.2.val = s.home v)
    {X} (h : (s.board base).Pending v X) :
    s.Assigned v X (s.scene.clock w (s.push v X)).val ∧
    s.time v X = s.u (s.scene.clock w (s.push v X)).val := by
  have line := s.scene.decided (s.pending base laws ew eh h)
  refine ⟨?_,?_⟩
  · unfold Assigned
    rw [← ew]
    exact line
  · have ne : ∃ p, deadline s.M w.1 (Scene.enumerate (s.push v X)) p := ⟨_,line⟩
    change (if q : ∃ p, deadline s.M (F.level v-1) (Scene.enumerate (s.push v X)) p then
      s.u q.choose else F.t 0) = _
    rw [← ew,dite_eq_left ne]
    unfold Scene.clock
    rw [dite_eq_left ne]

theorem assigned (laws : K.Laws) {X} (h : (s.board base).Pending v X) :
    ∃ p, s.Assigned v X p ∧ s.time v X = s.u p := by
  obtain ⟨a,ha⟩ := h.2.1
  obtain ⟨hv,pos⟩ := s.placement.point_node (h.1 _ ha)
  obtain ⟨w,ew,eh⟩ := s.to_scene hv pos
  exact ⟨_,s.clock base laws ew eh h⟩

theorem parameter {X p} (h : (s.board base).Pending v X) (r : s.Assigned v X p) :
    ∃ j, s.t j = p := by
  obtain ⟨a,ha⟩ := h.2.1
  obtain ⟨⟨i,e⟩,_⟩ := s.placement.point_node (h.1 _ ha)
  have ne : (s.push v X).Nonempty := h.2.1.image _
  have sub := s.sub e h.1
  have sub' : univ.image (Scene.enumerate (s.push v X)) ⊆ D.reps s.x i := by
    rw [Scene.enumeration]
    exact sub
  obtain ⟨_,_,_,_,_,_,_,time⟩ := s.copy.table s.scene i (Scene.enumerate (s.push v X))
    (card_pos.mpr ne) (Numerical.coord _).injective sub'
  unfold Assigned at r
  rw [s.placement.level e] at r
  obtain ⟨j,_,h⟩ := (time p).mp r
  exact ⟨j,h.symm⟩

theorem ranked {i j} : s.u (s.t i) < s.u (s.t j) ↔ Concrete.lt s.M (s.t i) (s.t j) := by
  rw [s.params,s.params,s.order.2.1,s.copy.2.1.2.2.1]

theorem compare {v w A B p q}
    (ha : (s.board base).Pending v A) (hb : (s.board base).Pending w B)
    (hp : s.Assigned v A p) (hq : s.Assigned w B q)
    (lt : ¬ Concrete.lt s.M q p) : s.u p ≤ s.u q := by
  obtain ⟨i,rfl⟩ := s.parameter base ha hp
  obtain ⟨j,rfl⟩ := s.parameter base hb hq
  exact le_of_not_gt (fun h => lt (s.ranked.mp h))

theorem above (laws : K.Laws) {X} (h : (s.board base).Pending v X) :
    F.t (F.level v) < s.time v X := by
  obtain ⟨a,ha⟩ := h.2.1
  obtain ⟨⟨i,e⟩,pos⟩ := s.placement.point_node (h.1 _ ha)
  have lev := s.placement.level e
  let cut : Fin D.h := ⟨F.level v-1,by have := s.copy.1.2.1 i; omega⟩
  obtain ⟨p,hp,eq⟩ := s.assigned base laws h
  obtain ⟨j,rfl⟩ := s.parameter base h hp
  have old : Concrete.lt s.M (s.t (D.cuts cut)) (s.t j) :=
    ((s.scene.times _).1 _ _).2 _ _ (s.copy.2.1.2.2.2 cut) hp
  have hc : s.u (s.t (D.cuts cut)) = F.t (F.level v) := by
    rw [s.params,s.order.2.2]
    exact congrArg F.t (Nat.sub_add_cancel pos)
  rw [← hc,eq]
  exact s.ranked.mpr old

theorem mono (laws : K.Laws) {X Y}
    (h : (s.board base).Pending v X) (k : (s.board base).Pending v Y)
    (sub : X ⊆ Y) : s.time v X ≤ s.time v Y := by
  obtain ⟨p,hp,ep⟩ := s.assigned base laws h
  obtain ⟨q,hq,eq⟩ := s.assigned base laws k
  rw [ep,eq]
  apply s.compare base h k hp hq
  have ins : inside (Scene.enumerate (s.push v X)) (Scene.enumerate (s.push v Y)) := by
    rw [Blocks.inside_iff,Scene.enumeration,Scene.enumeration]
    exact image_subset_image sub
  exact (s.scene.times _).2 _ _ _ _ _ _ ins hp hq

theorem forward (laws : K.Laws) {X} (e : (s.board base).Edge F v)
    (h : (s.board base).Pending (F.parent v) X)
    (k : (s.board base).Pending v ((s.board base).plus v X)) :
    s.time v ((s.board base).plus v X) ≤ s.time (F.parent v) X := by
  obtain ⟨a,ha⟩ := h.2.1
  have pos := s.second e.1 (h.1 _ ha) e.2
  obtain ⟨w,hw,wt,wh,pt,ph,m⟩ := s.routed e.1 pos
  obtain ⟨hp,ep⟩ := s.clock base laws pt ph h
  obtain ⟨hq,eq⟩ := s.clock base laws wt wh k
  rw [ep,eq]
  apply s.compare base k h hq hp
  have he : s.push v ((s.board base).plus v X) =
      s.scene.board.plus w (s.push (F.parent v) X) := by
    rw [Board.plus,s.push_close base wt wh (s.out_within base e.1 pos h.1),
      s.out_map base e.1 pos h.1,← m]
    rfl
  have h1 := s.pending base laws pt ph h
  have h2 := s.pending base laws wt wh k
  rw [he] at h2 ⊢
  let _ : LinearOrder (Skeleton.Value s.M) := Skeleton.ordering s.scene.skeleton.1
  exact not_lt.mpr (s.scene.legal.forward hw h1 h2)

theorem legal (laws : K.Laws) : (s.board base).Legal F s.time :=
  ⟨fun {_ _} => s.above base laws,fun {_ _ _} => s.mono base laws,
    fun {_ _} => s.forward base laws⟩

end
end Transfer.Tree.Relabel.Sample
#print axioms Transfer.Tree.Relabel.Sample.legal

