/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeSample

/-!
# Independence of the finite sample

All count, label and deadline comparisons use a common tuple of slots.
Deadline values are compared after applying the parameter maps to the
new time order, so no preferred enumeration of the fibre is needed.
-/

namespace Transfer.Tree.Relabel.Sample

open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
    {K : Menu} {z : Fin D.p → I} {y : D.Slots → Name U V} {v : U}
    {X : Finset V} {k : ℕ} (s t : Sample F K D z y)

private theorem row (hv : hasNode y v) {x : Fin k → V}
    (pos : 0 < k) (inj : Function.Injective x) (hx : ∀ i, hasPoint y v (x i)) :
    ∃ (hk : k < D.b+1) (r : Fin k → Fin D.b),
      ∀ w : Sample F K D z y,
      val w.M (F.level v-1) (w.name v ∘ x) (D.size ⟨k,hk⟩ r) ∧
      (∀ c : ↥(K.list (F.level v-1)), block w.M (F.level v-1) (w.name v ∘ x) c.val.2 ↔
        c.val.2 ∈ D.labels ⟨k,hk⟩ r) ∧
      ∀ a, deadline w.M (F.level v-1) (w.name v ∘ x) a ↔
        ∃ j, D.time ⟨k,hk⟩ r = some j ∧ a = w.t j := by
  obtain ⟨i,hi⟩ := hv
  choose r hr using hx
  have ri : Function.Injective r := by
    intro a b e
    apply inj
    have h := (hr a).symm.trans
      ((congrArg (fun j => y (.inr j)) e).trans (hr b))
    exact congrArg Prod.snd (Sum.inr.inj h)
  have bound : k ≤ D.b := by simpa using Fintype.card_le_of_injective _ ri
  let hk := Nat.lt_succ_of_le bound
  refine ⟨hk,r,fun w => ?_⟩
  have ho (j) : D.over (r j) = i :=
    Sum.inl.inj (w.placed.injective ((w.placement.owner (hr j)).trans hi.symm))
  have e : w.x ∘ Sum.inr ∘ r = w.name v ∘ x :=
    funext fun j => (w.on_point (hr j)).symm
  have h := w.copy.2.2.2.2.2 i ⟨k,hk⟩ r ⟨pos,ri,ho⟩
  rw [Description.Row,e,← w.placement.level hi] at h
  exact h

private theorem items {x : Fin k → V} (inj : Function.Injective x)
    (hx : ∀ i, hasPoint y v (x i)) :
    Items s.M (F.level v-1) (s.home v) (s.name v ∘ x) :=
  ⟨fun i => s.owned (hx i),fun i j h => inj (s.injective v (hx i) (hx j) h)⟩

private theorem push_coord (v : U) (X : Finset V) :
    univ.image (s.name v ∘ Numerical.coord X) = s.push v X := by
  rw [push,← image_image,← map_eq_image,Numerical.coord_eq]

private theorem count_coord (hX : Within (hasPoint y v) X) {d}
    (h : val s.M (F.level v-1) (s.name v ∘ Numerical.coord X) d) :
    (s.fibre v).d (X.subtype (hasPoint y v)) = d := by
  have e := ((s.column v).count _ (s.items (Numerical.coord X).injective
    (fun j => hX _ (X.equivFin.symm j).property)) _).mp h
  rw [s.push_coord] at e
  exact (s.count hX).trans e

theorem same_count (hv : hasNode y v) (hX : Within (hasPoint y v) X) :
    (s.fibre v).d (X.subtype (hasPoint y v)) = (t.fibre v).d (X.subtype (hasPoint y v)) := by
  by_cases pos : 0 < X.card
  · obtain ⟨hk,r,h⟩ := row (K := K) (F := F) (z := z) hv pos (Numerical.coord X).injective
      (fun j => hX _ (X.equivFin.symm j).property)
    exact (s.count_coord hX (h s).1).trans (t.count_coord hX (h t).1).symm
  · have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    subst X
    exact (s.count_coord hX (d := 0) rfl).trans (t.count_coord hX (d := 0) rfl).symm

private theorem block_push (hv : hasNode y v) {x : Fin k → V}
    (hx : ∀ i, hasPoint y v (x i)) {a}
    (h : block s.M (F.level v-1) (s.name v ∘ x) a) :
    block t.M (F.level v-1) (t.name v ∘ x) a := by
  have pos : 0 < k := by
    cases k with
    | zero => exact False.elim h
    | succ => exact Nat.zero_lt_succ _
  obtain ⟨u,items⟩ := (s.scene.blocks _).located h
  have inj : Function.Injective x := fun i j he => items.2 i j (congrArg (s.name v) he)
  obtain ⟨hk,r,e⟩ := row (K := K) (F := F) (z := z) hv pos inj hx
  let c : ↥(K.list (F.level v-1)) := ⟨(k,a),
    ((s.scene.blocks _).admitted (s.scene.tree _) items h).1⟩
  exact ((e t).2.1 c).mpr (((e s).2.1 c).mp h)

theorem same_tags (hv : hasNode y v) {k : ℕ} (x : Fin (k+1) → V)
    (hx : ∀ i, hasPoint y v (x i)) :
    Concrete.tags s.M (F.level v-1) k (s.name v ∘ x) =
      Concrete.tags t.M (F.level v-1) k (t.name v ∘ x) := by
  funext a
  exact propext ⟨s.block_push t hv hx,t.block_push s hv hx⟩

private theorem numbered_push (hv : hasNode y v) (hX : Within (hasPoint y v) X)
    (h : numbered s.M (F.level v-1) (s.home v) (s.push v X)) :
    numbered t.M (F.level v-1) (t.home v) (t.push v X) := by
  obtain ⟨k,a,x,it,tag,e⟩ := h
  have pre (i : Fin k) : ∃ w ∈ X, s.name v w = x i := by
    apply mem_image.mp
    change x i ∈ s.push v X
    rw [e]
    exact mem_image_of_mem _ (mem_univ i)
  choose f hf he using pre
  have eq : s.name v ∘ f = x := funext he
  subst x
  have inj : Function.Injective f := fun i j h => it.2 i j (congrArg (s.name v) h)
  have hp (i) := hX _ (hf i)
  refine ⟨k,a,t.name v ∘ f,t.items inj hp,s.block_push t hv hp tag,?_⟩
  have all : X = univ.image f := by
    ext w
    constructor
    · intro hw
      have hm : s.name v w ∈ s.push v X := mem_image_of_mem _ hw
      rw [e] at hm
      obtain ⟨j,hj,eq⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨j,hj,s.injective v (hp j) (hX _ hw) eq⟩
    · intro hw
      obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact hf j
  rw [push,all,image_image]

theorem same_numbered (hv : hasNode y v) (hX : Within (hasPoint y v) X) :
    numbered s.M (F.level v-1) (s.home v) (s.push v X) ↔
    numbered t.M (F.level v-1) (t.home v) (t.push v X) :=
  ⟨s.numbered_push t hv hX,t.numbered_push s hv hX⟩

private theorem move_deadline {n l u a : ℕ} {x : Fin k → ℕ} {r : Fin l → ℕ}
    (hx : Items s.M n u x) (hr : Items s.M n u r)
    (same : univ.image x = univ.image r) (ht : deadline s.M n x a) :
    deadline s.M n r a := by
  have hk := (s.scene.blocks n).pending_iff (s.scene.tree n) hx
  have hl := (s.scene.blocks n).pending_iff (s.scene.tree n) hr
  rw [same] at hk
  have tm := s.scene.times n
  obtain ⟨b,hb⟩ := ((tm.1 l r).1.mp
    (hl.mpr (hk.mp ((tm.1 k x).1.mpr ⟨a,ht⟩))))
  have cut := (s.scene.skeleton.2.2 n).1.1
  have ha' := (Skeleton.supports s.scene.typed ((tm.1 k x).2 _ _ cut.choose_spec ht)).2
  have hb' := (Skeleton.supports s.scene.typed ((tm.1 l r).2 _ _ cut.choose_spec hb)).2
  have hab : a = b := (s.scene.skeleton.1.2.2.1 _ _ ha' hb').resolve_right
    (fun p => p.elim
      (tm.2 l k r x b a (Blocks.inside_iff.mpr same.symm.subset) hb ht)
      (tm.2 k l x r a b (Blocks.inside_iff.mpr same.subset) ht hb))
  exact hab.symm ▸ hb

def Dline (v : U) (X : Finset V) (p : ℕ) :=
  deadline s.M (F.level v-1) (Scene.enumerate (s.push v X)) p

private theorem line_coord (hX : Within (hasPoint y v) X) {p} (h : s.Dline v X p) :
    deadline s.M (F.level v-1) (s.name v ∘ Numerical.coord X) p :=
  s.move_deadline (Scene.items (s.within hX))
    (s.items (Numerical.coord X).injective (fun j => hX _ (X.equivFin.symm j).property))
    ((Scene.enumeration _).trans (s.push_coord v X).symm) h

theorem same_time (hv : hasNode y v) (hX : Within (hasPoint y v) X) {p q : ℕ}
    (hs : s.Dline v X p) (ht : t.Dline v X q) : s.u p = t.u q := by
  have ds := s.line_coord hX hs
  have dt := t.line_coord hX ht
  have pos : 0 < X.card := (((s.scene.times _).1 _ _).1.mpr ⟨p,ds⟩).1
  obtain ⟨hk,r,h⟩ := row (K := K) (F := F) (z := z) hv pos (Numerical.coord X).injective
    (fun j => hX _ (X.equivFin.symm j).property)
  obtain ⟨i,hi,rfl⟩ := ((h s).2.2 p).mp ds
  obtain ⟨j,hj,rfl⟩ := ((h t).2.2 q).mp dt
  rw [s.params,t.params,Option.some.inj (hi.symm.trans hj)]

end
end Transfer.Tree.Relabel.Sample

#print axioms Transfer.Tree.Relabel.Sample.same_count
#print axioms Transfer.Tree.Relabel.Sample.same_numbered
#print axioms Transfer.Tree.Relabel.Sample.same_tags
#print axioms Transfer.Tree.Relabel.Sample.same_time
