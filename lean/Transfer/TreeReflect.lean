/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeClock

/-!
# Recovering a finite selection in different coordinates

If a placed diagram agrees with the tables of a numbered tree,
its closures and partially defined maps can be recovered in that
tree. Every actual representative belonging to a selected vertex
has a coordinate, even if it was not named in the diagram.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} [LinearOrder I] {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  {s : Sample F K D z y} {base : TupleCode V Colour}

structure Target (s : Sample F K D z y) (base : TupleCode V Colour) where
  M : Model
  a : K.Scene M
  t : Fin D.p → ℕ
  u : ℕ → I
  f : ℕ → Name U V
  g : Name U V → ℕ
  tree : D.Tree M (g ∘ y)
  pars : D.Parameters M t
  params : ∀ i, u (t i) = z i
  inj : ∀ b c, mem M .value b → mem M .value c → u b = u c → b = c
  decode : ∀ v, hasNode y v → ∀ b, Owned M (F.level v-1) (g (.inl v)) b →
    ∃ p, dec f b = some p ∧ enc g v p = b
  counts : ∀ v X, Within (hasPoint y v) X →
    (s.fibre v).d (X.subtype (hasPoint y v)) = (raw F a u f g base).count v X
  close : ∀ v X, Within (hasPoint y v) X →
    Amalgam.Closure.close (s.fibre v) X = (raw F a u f g base).closure v X
  marks : ∀ v X, Within (hasPoint y v) X → (s.mark v X ↔ (raw F a u f g base).block v X)
  code : ∀ v k (x : Fin (k+1) → V), (∀ i, hasPoint y v (x i)) →
    (s.board base).code v k x = readCode a (F.level v-1) (g (.inl v)) (enc g v) base k x
  edges : ∀ v x, (s.board base).Edge F v → hasPoint y (F.parent v) x →
    (s.board base).edge v x = readEdge F M f g v x
  clock : ∀ v X, (s.board base).Pending v X → s.time v X = readTime F M u g v X

namespace Target
variable (q : Target s base)

def x := q.g ∘ y
def home (v : U) := q.g (.inl v)
def name (v : U) := enc q.g v
def push (v : U) (X : Finset V) := X.image (q.name v)
def column (v : U) := q.a.column (F.level v-1) (q.home v)

theorem on_node {i} (e : y (.inl i) = .inl v) : q.home v = q.x (.inl i) := by
  rw [home,← e]
  rfl

theorem on_point {j a} (e : y (.inr j) = .inr (v,a)) :
    q.name v a = q.x (.inr j) := by
  rw [name,enc,← e]
  rfl

theorem owned {a} (h : hasPoint y v a) :
    Owned q.M (F.level v - 1) (q.home v) (q.name v a) := by
  obtain ⟨j,hj⟩ := h
  have e := s.placement.owner hj
  rw [s.placement.level e,q.on_node e,q.on_point hj]
  exact q.tree.2.2.2 j

theorem within {X} (h : Within (hasPoint y v) X) :
    Within (Owned q.M (F.level v - 1) (q.home v)) (q.push v X) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact q.owned (h _ hx)

theorem sub {i X} (e : y (.inl i) = .inl v) (h : Within (hasPoint y v) X) :
    q.push v X ⊆ D.reps q.x i := by
  intro b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨j,hj⟩ := h p hp
  have hi := s.placed.injective ((s.placement.owner hj).trans e.symm)
  exact Description.mem_reps.mpr ⟨j,Sum.inl.inj hi,(q.on_point hj).symm⟩

theorem closure_image {X} (hv : hasNode y v) (h : Within (hasPoint y v) X) :
    Amalgam.Closure.close (q.column v).D (q.push v X) ⊆
      q.push v (Amalgam.Closure.close (s.fibre v) X) := by
  intro b hb
  obtain ⟨p,hp,e⟩ := q.decode v hv b (Amalgam.Closure.within _ _ _ hb)
  refine mem_image.mpr ⟨p,?_,e⟩
  rw [q.close _ _ h]
  exact mem_unpack.mpr ⟨b,hb,hp⟩

theorem closed : D.ClosedFibres K q.M q.x := by
  intro i _
  obtain ⟨v,hv⟩ := s.placement.node i
  let r := Numerical.coord (D.fibre i)
  have over (j) : D.over (r j) = i := (mem_filter.mp ((D.fibre i).equivFin.symm j).property).2
  choose b hb using fun j => s.placement.point hv (over j)
  have items : Items q.M (D.level i-1) (q.x (.inl i)) ((q.x ∘ Sum.inr) ∘ r) := by
    refine ⟨fun j => ?_,fun j l e => r.injective (Sum.inr.inj (q.tree.1 e))⟩
    have h := q.tree.2.2.2 (r j)
    rw [over] at h
    exact h
  apply ((q.a.column _ _).strong items).mpr
  have e : univ.image ((q.x ∘ Sum.inr) ∘ r) = q.push v (univ.image b) := by
    rw [push,image_image]
    exact congrArg (Finset.image · univ) (funext fun j => (q.on_point (hb j)).symm)
  have used : Within (hasPoint y v) (univ.image b) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,hb j⟩
  have sub := (q.closure_image ⟨i,hv⟩ used).trans
    (q.sub hv (Amalgam.Closure.within _ _))
  have sel : D.reps q.x i = q.push v (univ.image b) := by
    rw [← e,Description.reps]
    exact (slice_image _ _).symm
  rw [sel] at sub
  have eq := Subset.antisymm sub (Amalgam.Closure.extensive _ (q.within used))
  have st := Amalgam.Closure.strong (q.column v).D (q.push v (univ.image b))
  rw [eq,column,q.on_node hv,s.placement.level hv] at st
  rw [e]
  exact st

end Target
end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.Target.closed

