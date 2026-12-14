/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeReflect
import Transfer.TreeAgreement

/-!
# Reading a finite table back from its named entries

Closure commutes with the change of coordinates on a selected fibre.
This identifies the covered tuples on both sides. On a pending tuple
the clock value determines its unique parameter in the target model.
-/

namespace Transfer.Tree.Relabel.Target
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  {s : Sample F K D z y} {base : TupleCode V Colour}
  {k : ℕ} {x : Fin (k+1) → V} (q : Target s base)

private theorem closure_eq {X} (hv : hasNode y v) (h : Within (hasPoint y v) X) :
    q.push v (Amalgam.Closure.close (s.fibre v) X) =
      Amalgam.Closure.close (q.column v).D (q.push v X) := by
  refine Subset.antisymm ?_ (q.closure_image hv h)
  intro b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  rw [q.close _ _ h] at hp
  obtain ⟨a,ha,da⟩ := mem_unpack.mp hp
  obtain ⟨r,dr,e⟩ := q.decode v hv a (Amalgam.Closure.within _ _ _ ha)
  obtain rfl := Option.some.inj (dr.symm.trans da)
  change enc q.g v _ ∈ _
  rw [e]
  exact ha

private theorem image_within (h : ∀ i, hasPoint y v (x i)) :
    Within (hasPoint y v) (univ.image x) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact h _

private theorem joint_iff (laws : K.Laws) (h : ∀ i, hasPoint y v (x i)) :
    joint q.M (F.level v-1) (q.home v) (q.name v ∘ x) ↔ (s.board base).Covered v x := by
  let X := univ.image x
  have W : Within (hasPoint y v) X := image_within h
  constructor
  · rintro ⟨B,hb,sub⟩
    have member (i) : x i ∈ X := mem_image_of_mem _ (mem_univ _)
    have inB : q.push v X ⊆ B := by
      change (univ.image x).image (q.name v) ⊆ B
      rw [image_image]
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact sub j
    have mark : numbered q.M (F.level v - 1) (q.home v)
        (q.push v (Amalgam.Closure.close (s.fibre v) X)) := by
      rw [q.closure_eq (s.placement.point_node (h 0)).1 W]
      exact ((q.a.blocks _).decorated (q.a.tree _) laws (q.column v)).rules.parts
        B hb _ inB ((show X.Nonempty from ⟨_,member 0⟩).image _)
    exact ⟨_,(q.marks v _ (Amalgam.Closure.within (s.fibre v) X)).mpr mark,
      fun i => Amalgam.Closure.extensive (s.fibre v) W (member i)⟩
  · rintro ⟨B,hb,sub⟩
    exact ⟨q.push v B,(q.marks _ _ (show s.mark v B from hb).1).mp hb,
      fun i => mem_image_of_mem _ (sub i)⟩

private theorem tag_iff (laws : K.Laws) (h : ∀ i, hasPoint y v (x i))
    (hs : Items s.M (F.level v-1) (s.home v) (s.name v ∘ x))
    (hq : Items q.M (F.level v-1) (q.home v) (q.name v ∘ x)) (b : ℕ) :
    block q.M (F.level v-1) (q.name v ∘ x) b ↔ block s.M (F.level v-1) (s.name v ∘ x) b := by
  by_cases hc : (s.board base).Covered v x
  · have hj := (q.joint_iff laws h).mpr hc
    obtain ⟨B,hb,inB⟩ := hc
    have e := q.code v k x h
    change (s.board base).code v k x =
      readCode q.a (F.level v-1) (q.home v) (q.name v) base k x at e
    rw [readCode,ite_eq_left hj] at e
    have eq := (congrArg Prod.fst e).symm.trans (s.code_here base hb k x inB).1
    exact Iff.of_eq (congrFun eq b)
  · have no₁ := mt (q.joint_iff laws h).mp hc
    have no₂ := mt (s.covered_iff base laws x h).mpr hc
    exact iff_of_false
      (fun e => no₁ ⟨_,⟨_,b,_,hq,e,rfl⟩,fun i => mem_image_of_mem _ (mem_univ i)⟩)
      (fun e => no₂ ⟨_,⟨_,b,_,hs,e,rfl⟩,fun i => mem_image_of_mem _ (mem_univ i)⟩)

private theorem unresolved (h : ∀ i, hasPoint y v (x i))
    (hc : ¬(s.board base).Covered v x) : (s.board base).Pending v (univ.image x) :=
  ⟨image_within h,⟨_,mem_image_of_mem _ (mem_univ 0)⟩,
    fun ⟨B,hb,sub⟩ => hc ⟨B,hb,fun i => sub (mem_image_of_mem _ (mem_univ i))⟩⟩

section Deadlines
variable {M : Model} (a : K.Scene M) {n u p r l m : ℕ} {w : Fin l → ℕ} {w' : Fin m → ℕ}

include a

private theorem signal {w : Fin (k+1) → ℕ} (hw : Items M n u w) :
    (∃ p, deadline M n w p) ↔ ¬joint M n u w := by
  rw [← ((a.times n).1 _ _).1,(a.blocks n).pending_iff (a.tree n) hw]
  have ne : (univ.image w).Nonempty := ⟨_,mem_image_of_mem _ (mem_univ 0)⟩
  rw [and_iff_right ne]
  apply not_congr
  exact ⟨fun ⟨B,hb,sub⟩ => ⟨B,hb,fun i => sub (mem_image_of_mem _ (mem_univ i))⟩,
    fun ⟨B,hb,inB⟩ => ⟨B,hb,fun _ hx => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact inB i⟩⟩

private theorem stamp (h : deadline M n w p) : mem M .value p :=
  (Skeleton.supports a.typed (((a.times n).1 _ _).2 _ _
    (a.skeleton.2.2 n).1.1.choose_spec h)).2

private theorem unique (h : univ.image w = univ.image w')
    (hp : deadline M n w p) (hr : deadline M n w' r) : p = r :=
  (a.skeleton.1.2.2.1 _ _ (stamp a hp) (stamp a hr)).resolve_right
    (fun x => x.elim
      ((a.times n).2 _ _ _ _ _ _ (Blocks.inside_iff.mpr h.symm.subset) hr hp)
      ((a.times n).2 _ _ _ _ _ _ (Blocks.inside_iff.mpr h.subset) hp hr))

private theorem read {f : V → ℕ} {X : Finset V} (u₀ : ℕ → I)
    (hw : Items M (F.level v-1) u w) (hp : deadline M (F.level v-1) w p)
    (e : univ.image w = X.image f) {g : Name U V → ℕ} (eq : enc g v = f) :
    readTime F M u₀ g v X = u₀ p := by
  subst f
  let w' := Scene.enumerate (X.image (enc g v))
  have same : univ.image w = univ.image w' := e.trans (Scene.enumeration _).symm
  have inside : Within (Owned M (F.level v-1) u) (X.image (enc g v)) := e ▸ hw.range
  have ready := ((a.blocks _).pending_iff (a.tree _) hw).mp
    (((a.times _).1 _ _).1.mpr ⟨p,hp⟩)
  rw [same] at ready
  have hit : ∃ r, deadline M (F.level v-1) w' r :=
    ((a.times _).1 _ _).1.mp (((a.blocks _).pending_iff (a.tree _) (Scene.items inside)).mpr ready)
  rw [readTime,dite_eq_left hit]
  exact congrArg u₀ (unique a same hp hit.choose_spec).symm

end Deadlines

private theorem line_iff (laws : K.Laws) (h : ∀ i, hasPoint y v (x i))
    (hs : Items s.M (F.level v-1) (s.home v) (s.name v ∘ x))
    (hq : Items q.M (F.level v-1) (q.home v) (q.name v ∘ x))
    (o : Option (Fin D.p))
    (times : ∀ a, deadline s.M (F.level v-1) (s.name v ∘ x) a ↔
      ∃ j, o = some j ∧ a = s.t j) (a) :
    deadline q.M (F.level v-1) (q.name v ∘ x) a ↔ ∃ j, o = some j ∧ a = q.t j := by
  have eq₁ := signal s.scene hs
  have eq₂ := signal q.a hq
  rw [← s.covered_iff base laws x h] at eq₁
  rw [q.joint_iff laws h] at eq₂
  have transfer (i a) (ho : o = some i) (ha : deadline q.M (F.level v-1) (q.name v ∘ x) a) :
      a = q.t i := by
    have ht := (times _).mpr ⟨i,ho,rfl⟩
    have hp := unresolved h (eq₂.mp ⟨a,ha⟩)
    have es : s.time v (univ.image x) = s.u (s.t i) :=
      read (g := s.g) (v := v) (X := univ.image x) (f := s.name v) s.scene s.u hs ht
        (by rw [image_image]) rfl
    have eq : s.time v (univ.image x) = q.u a :=
      (q.clock _ _ hp).trans (read (g := q.g) (v := v) (X := univ.image x)
        (f := q.name v) q.a q.u hq ha (by rw [image_image]) rfl)
    apply q.inj _ _ (stamp q.a ha) (q.pars.2.1 i)
    rw [← eq,es,s.params,q.params]
  constructor
  · intro ha
    obtain ⟨r,hr⟩ := eq₁.mpr (eq₂.mp ⟨a,ha⟩)
    obtain ⟨j,hj,_⟩ := (times _).mp hr
    exact ⟨j,hj,transfer _ _ hj ha⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨r,hr⟩ := eq₂.mpr (eq₁.mp ⟨_,(times _).mpr ⟨j,hj,rfl⟩⟩)
    exact (transfer j r hj hr) ▸ hr

private theorem count_iff (h : ∀ i, hasPoint y v (x i))
    (hs : Items s.M (F.level v-1) (s.home v) (s.name v ∘ x))
    (hq : Items q.M (F.level v-1) (q.home v) (q.name v ∘ x)) (d : ℕ) :
    val q.M (F.level v-1) (q.name v ∘ x) d ↔ val s.M (F.level v-1) (s.name v ∘ x) d := by
  rw [(q.column v).count _ hq _,(s.column v).count _ hs _,← image_image,← image_image]
  have W := image_within h
  exact iff_of_eq (congrArg (fun n => n = d) ((q.counts v _ W).symm.trans (s.count W)))

theorem tables (laws : K.Laws) : D.Tables K q.M q.t q.x := by
  rintro i ⟨l,lt⟩ r ⟨pos,inj,over⟩
  cases l with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ k =>
    obtain ⟨v,hv⟩ := s.placement.node i
    choose x hx using fun j => s.placement.point hv (over j)
    have h (j) : hasPoint y v (x j) := ⟨r j,hx j⟩
    have es : s.name v ∘ x = s.x ∘ Sum.inr ∘ r := funext fun j => s.on_point (hx j)
    have eq : q.name v ∘ x = q.x ∘ Sum.inr ∘ r := funext fun j => q.on_point (hx j)
    have hs : Items s.M (F.level v-1) (s.home v) (s.name v ∘ x) := by
      refine ⟨fun j => s.owned (h j),?_⟩
      rw [es]
      exact fun _ _ e => inj (Sum.inr.inj (s.copy.2.2.1.1 e))
    have hq : Items q.M (F.level v-1) (q.home v) (q.name v ∘ x) := by
      refine ⟨fun j => q.owned (h j),?_⟩
      rw [eq]
      exact fun _ _ e => inj (Sum.inr.inj (q.tree.1 e))
    have src := s.copy.2.2.2.2.2 i ⟨k+1,lt⟩ r ⟨pos,inj,over⟩
    rw [Description.Row,← es,← s.placement.level hv] at src
    rw [Description.Row,← eq,← s.placement.level hv]
    exact ⟨(q.count_iff h hs hq _).mpr src.1,fun b =>
      (q.tag_iff laws h hs hq _).trans (src.2.1 b),q.line_iff laws h hs hq _ src.2.2⟩

end
end Transfer.Tree.Relabel.Target

#print axioms Transfer.Tree.Relabel.Target.tables
