/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeReflect

/-!
# Recovering all the images, including negative incidences
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {D : Description} {K : Menu} {M : Model}

/-- An edge with named source must originate in the parent fibre. -/
theorem source_at {x} (a : K.Scene M) (tr : D.Tree M x)
    {i} (hi : 2 ≤ D.level i) {r b}
    (h : Concrete.edge M (D.level i-2) (x (.inl i)) (x (.inr r)) b) :
    D.over r = D.par i := by
  obtain ⟨w,hw,par⟩ := ((a.tree _).2.2.2.2.2.2 _ _ _ h).2
  have p := tr.2.2.1 i (by omega)
  rw [show D.level i-1 = D.level i-2+1 by omega] at p
  obtain rfl := (a.tree _).2.1 _ _ _ par p
  have h' := tr.2.2.2 r
  have lev : D.level (D.over r)-1 = D.level i-2 := SortId.rep.inj (a.typed.unique
    (a.typed.support (n := 2) ⟨.owner (D.level (D.over r)-1),rfl⟩
      ![x (.inr r),x (.inl (D.over r))] h' 0)
    (a.typed.support (n := 2) ⟨.owner (D.level i-2),rfl⟩
      ![x (.inr r),x (.inl (D.par i))] hw 0))
  rw [lev] at h'
  exact Sum.inl.inj (tr.1 ((a.tree _).2.2.2.2.1 _ _ _ h' hw))

namespace Target
variable {U V I : Type} [LinearOrder I] {F : Frame U I}
  {y : D.Slots → Name U V} {v : U} {z : Fin D.p → I}
  {s : Sample F K D z y} {base : TupleCode V Colour}
  (q : Target s base)

theorem assigned {b i r} (hv : y (.inl i) = .inl v) (hi : 2 ≤ D.level i)
    {p} (e : y (.inr r) = .inr (F.parent v,p))
    (h : Concrete.edge q.M (D.level i-2) (q.x (.inl i)) (q.x (.inr r)) b) :
    ∃ t, (s.board base).edge v p = some t ∧ q.name v t = b := by
  have lev := s.placement.level hv
  have own := ((q.a.tree _).2.2.2.2.2.2 _ _ _ h).1
  rw [show D.level i-2+1 = F.level v-1 by omega,← q.on_node hv] at own
  obtain ⟨t,ht,rfl⟩ := q.decode v ⟨i,hv⟩ _ own
  refine ⟨t,?_,rfl⟩
  rw [q.edges _ _ ⟨⟨i,hv⟩,by omega⟩ ⟨r,e⟩,readEdge,ite_eq_left (by omega : 2 ≤ F.level v)]
  change (Scene.move q.M (F.level v-2) (q.home v) (q.name (F.parent v) p)).bind (dec q.f) = _
  rw [lev,q.on_node hv,q.on_point e,q.a.move_iff.mpr h]
  exact ht

theorem recover {i r} (hv : y (.inl i) = .inl v) (hi : 2 ≤ D.level i)
    {p} (e : y (.inr r) = .inr (F.parent v,p))
    {t} (h : (s.board base).edge v p = some t) :
    Concrete.edge q.M (D.level i-2) (q.x (.inl i)) (q.x (.inr r)) (q.name v t) := by
  have lev := s.placement.level hv
  have original := h
  rw [q.edges _ _ ⟨⟨i,hv⟩,by omega⟩ ⟨r,e⟩,readEdge,ite_eq_left (by omega : 2 ≤ F.level v)] at h
  change (Scene.move q.M (F.level v-2) (q.home v) (q.name (F.parent v) p)).bind (dec q.f) = _ at h
  rw [lev,q.on_node hv,q.on_point e] at h
  cases m : Scene.move q.M (D.level i-2) (q.x (.inl i)) (q.x (.inr r)) with
  | none => rw [m] at h; contradiction
  | some b =>
    have hb := q.a.move_iff.mp m
    obtain ⟨t',ht',e'⟩ := q.assigned hv hi e hb
    rw [Option.some.inj (original.symm.trans ht'),e']
    exact hb

theorem images : D.Images q.M q.x := by
  intro i hi r b
  obtain ⟨v,hv⟩ := s.placement.node i
  have lev := s.placement.level hv
  have up := s.placement.up hv (by omega)
  constructor
  · intro h
    obtain ⟨p,hp⟩ := s.placement.point up (source_at q.a q.tree hi (r := r) h)
    obtain ⟨t,ht,rfl⟩ := q.assigned hv hi hp h
    obtain ⟨⟨j,hj⟩,m⟩ := (s.edge_iff base ⟨i,hv⟩ (by omega) ⟨r,hp⟩).mp ht
    rw [Sample.move,lev,s.on_node hv,s.on_point hp,s.on_point hj] at m
    obtain ⟨l,el,eq⟩ := (s.copy.2.2.2.1 i hi r _).mp (s.scene.move_iff.mp m)
    exact ⟨j,by rwa [Sum.inr.inj (s.copy.2.2.1.1 eq)],q.on_point hj⟩
  · rintro ⟨j,hj,rfl⟩
    have h := (s.copy.2.2.2.1 i hi r (s.x (.inr j))).mpr ⟨j,hj,rfl⟩
    obtain ⟨p,hp⟩ := s.placement.point up (source_at s.scene s.copy.2.2.1 hi h)
    obtain ⟨l,hl,eq⟩ := Description.mem_reps.mp (s.copy.edge_target s.scene i hi h)
    have over : D.over j = i := (Sum.inr.inj (s.copy.2.2.1.1 eq)) ▸ hl
    obtain ⟨t,ht⟩ := s.placement.point hv over
    rw [← q.on_point ht]
    apply q.recover hv hi hp
    apply (s.edge_iff base ⟨i,hv⟩ (by omega) ⟨r,hp⟩).mpr
    refine ⟨⟨j,ht⟩,?_⟩
    rw [Sample.move,lev,s.on_node hv,s.on_point hp,s.on_point ht]
    exact s.scene.move_iff.mpr h

end Target
end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.Target.images

