/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePull
import Transfer.TreeProfile
import Transfer.NodeConcreteSlots

/-!
# Coordinate changes on finite diagrams

The ambient frame includes its root. The vertices in a scene start
at the positive levels, indexed by their predecessors. A placement
records how to rename each old root, vertex and representative. All
edges, including absent images, use those same coordinates.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U}

def hasNode (y : D.Slots → Name U V) (v : U) := ∃ i, y (.inl i) = .inl v
def hasPoint (y : D.Slots → Name U V) (v : U) (x : V) := ∃ j, y (.inr j) = .inr (v,x)

structure Placement (F : Frame U I) (y : D.Slots → Name U V) where
  formed : D.Formed
  placed : Placed F D y

namespace Placement
variable (p : Placement F y)

include p

theorem node (i : Fin D.a) : ∃ v, y (.inl i) = .inl v := by
  have h := p.placed.typed (.inl i)
  cases e : y (.inl i) with
  | inl v => exact ⟨v,rfl⟩
  | inr r =>
    rcases r with ⟨v,x⟩
    rw [e] at h
    contradiction

theorem level {i} (e : y (.inl i) = .inl v) : F.level v = D.level i := by
  have h := p.placed.typed (.inl i)
  rw [e] at h
  exact SortId.node.inj h

theorem owner {j x} (e : y (.inr j) = .inr (v,x)) :
    y (.inl (D.over j)) = .inl v := by
  have h := p.placed.links (.inr j) (by
    change 0 < 2 * (D.level (D.over j)-1+1) + 1
    omega)
  rw [e] at h
  exact h.symm

theorem point {i} (e : y (.inl i) = .inl v) {j} (h : D.over j = i) :
    ∃ x, y (.inr j) = .inr (v,x) := by
  have ty := p.placed.typed (.inr j)
  cases r : y (.inr j) with
  | inl w => rw [r] at ty; contradiction
  | inr z =>
    rcases z with ⟨w,x⟩
    have he := p.owner r
    rw [h,e] at he
    exact ⟨x,by rw [Sum.inl.inj he]⟩

theorem up {i} (e : y (.inl i) = .inl v) (pos : 0 < F.level v) :
    y (.inl (D.par i)) = .inl (F.parent v) := by
  rw [p.level e] at pos
  have h := p.placed.links (.inl i) (by change 0 < 2 * D.level i; omega)
  rw [e] at h
  exact h.symm

theorem point_node {x} (h : hasPoint y v x) : hasNode y v ∧ 0 < F.level v := by
  obtain ⟨j,hj⟩ := h
  exact ⟨⟨_,p.owner hj⟩,by rw [p.level (p.owner hj)]; exact p.formed.2.2.2 j⟩

theorem used (w : Name U V) :
    (match w with
      | Sum.inl v => hasNode y v
      | Sum.inr (v,x) => hasPoint y v x) ↔ ∃ i, y i = w := by
  cases w with
  | inl v =>
    refine ⟨fun ⟨i,e⟩ => ⟨.inl i,e⟩,?_⟩
    rintro ⟨i|j,e⟩
    · exact ⟨i,e⟩
    · have t := p.placed.typed (.inr j)
      rw [e] at t
      contradiction
  | inr z =>
    rcases z with ⟨v,x⟩
    refine ⟨fun ⟨j,e⟩ => ⟨.inr j,e⟩,?_⟩
    rintro ⟨i|j,e⟩
    · have t := p.placed.typed (.inl i)
      rw [e] at t
      contradiction
    · exact ⟨j,e⟩

end Placement

variable [LinearOrder I] {K : Menu} {z : Fin D.p → I}

/-- The finite comparisons and named constants are the only
requirements on the new positions of the order parameters. -/
def OrderedAt (F : Frame U I) (D : Description) (z : Fin D.p → I) :=
  Function.Injective z ∧ (∀ i j, z i < z j ↔ D.less i j) ∧
    ∀ n, z (D.cuts n) = F.t (n.val + 1)

structure Sample (F : Frame U I) (K : Menu) (D : Description) (z : Fin D.p → I)
    (y : D.Slots → Name U V) where
  M : Model
  scene : K.Scene M
  t : Fin D.p → ℕ
  x : D.Slots → ℕ
  copy : D.Copy K M t x
  placed : Placed F D y
  order : OrderedAt F D z
  u : ℕ → I
  f : ℕ → Name U V
  g : Name U V → ℕ
  params : ∀ i, u (t i) = z i
  names : ∀ i, f (x i) = y i
  back : ∀ i, g (y i) = x i

def enc (g : Name U V → ℕ) (v : U) (x : V) := g (.inr (v,x))
def dec (f : ℕ → Name U V) (a : ℕ) : Option V :=
  match f a with
  | .inl _ => none
  | .inr (_,x) => some x

def unpack (f : ℕ → Name U V) (W : Finset ℕ) : Finset V :=
  W.biUnion fun z => (dec f z).elim ∅ (fun x => {x})

theorem mem_unpack {f : ℕ → Name U V} {W} {x} :
    x ∈ unpack f W ↔ ∃ a ∈ W, dec f a = some x := by
  rw [unpack,mem_biUnion]
  exact exists_congr fun a => and_congr_right fun _ => by cases dec f a <;> simp [eq_comm]

namespace Sample
variable (s : Sample F K D z y)
include s in
theorem placement : Placement F y := ⟨s.copy.1,s.placed⟩

def home (v : U) := s.g (.inl v)
def name (v : U) := enc s.g v
def push (v : U) (X : Finset V) := X.image (s.name v)

theorem here (w : Name U V) (h : ∃ i, y i = w) : s.f (s.g w) = w := by
  obtain ⟨i,rfl⟩ := h
  rw [s.back,s.names]

theorem restore {x} (h : hasPoint y v x) : dec s.f (s.name v x) = some x := by
  obtain ⟨j,e⟩ := h
  have a : s.f (s.name v x) = Sum.inr (v,x) := s.here _ ⟨.inr j,e⟩
  rw [dec,a]

theorem injective (v : U) : Set.InjOn (s.name v) {x | hasPoint y v x} := by
  intro a ha b hb e
  exact Option.some.inj ((s.restore ha).symm.trans ((congrArg (dec s.f) e).trans (s.restore hb)))

theorem on_node {i} (e : y (.inl i) = .inl v) : s.home v = s.x (.inl i) := by
  rw [home,← e,s.back]

theorem on_point {j a} (e : y (.inr j) = .inr (v,a)) :
    s.name v a = s.x (.inr j) := by
  rw [name,enc,← e,s.back]

theorem member_of {X : Finset V} (h : Within (hasPoint y v) X) {a} (ha : hasPoint y v a) :
    s.name v a ∈ s.push v X ↔ a ∈ X := by
  constructor
  · intro e
    obtain ⟨b,hb,eq⟩ := mem_image.mp e
    exact s.injective v (h b hb) ha eq ▸ hb
  · exact fun e => mem_image_of_mem _ e

theorem pushed {X Y : Finset V} (hx : Within (hasPoint y v) X)
    (hy : Within (hasPoint y v) Y) (e : s.push v X = s.push v Y) : X = Y := by
  apply Subset.antisymm
  · intro a ha
    exact (s.member_of hy (hx _ ha)).mp (e ▸ (s.member_of hx (hx _ ha)).mpr ha)
  · intro a ha
    exact (s.member_of hx (hy _ ha)).mp (e.symm ▸ (s.member_of hy (hy _ ha)).mpr ha)

theorem unpack_push {X : Finset V} (h : Within (hasPoint y v) X) :
    unpack s.f (s.push v X) = X := by
  ext a
  rw [mem_unpack]
  constructor
  · rintro ⟨b,hb,e⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact Option.some.inj ((s.restore (h _ hx)).symm.trans e) ▸ hx
  · exact fun hx => ⟨_,mem_image_of_mem (s.name v) hx,s.restore (h a hx)⟩

theorem typed {i} (e : y (.inl i) = .inl v) : mem s.M (.node (F.level v)) (s.home v) := by
  rw [s.placement.level e,s.on_node e]
  exact s.copy.2.2.1.2.1 i

theorem owned {a} (h : hasPoint y v a) :
    Owned s.M (F.level v - 1) (s.home v) (s.name v a) := by
  obtain ⟨j,hj⟩ := h
  have e := s.placement.owner hj
  rw [s.placement.level e,s.on_node e,s.on_point hj]
  exact s.copy.2.2.1.2.2.2 j

theorem within {X} (h : Within (hasPoint y v) X) :
    Within (Owned s.M (F.level v - 1) (s.home v)) (s.push v X) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact s.owned (h _ hx)

theorem naming {i} (e : y (.inl i) = .inl v) :
    Naming (hasPoint y v) (s.name v) (D.reps s.x i) := by
  refine ⟨s.injective v,fun a => ?_⟩
  rw [Description.mem_reps]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨x,hx⟩ := s.placement.point e hj
    exact ⟨x,⟨j,hx⟩,s.on_point hx⟩
  · rintro ⟨x,⟨j,hj⟩,rfl⟩
    have hi := s.placed.injective ((s.placement.owner hj).trans e.symm)
    exact ⟨j,Sum.inl.inj hi,(s.on_point hj).symm⟩

theorem sub {i X} (e : y (.inl i) = .inl v) (h : Within (hasPoint y v) X) :
    s.push v X ⊆ D.reps s.x i :=
  (s.naming e).image h

def column (v : U) := s.scene.column (F.level v-1) (s.home v)

/-- Restrict to one selected column and rename the representatives.
Unused vertices have the empty fibre, regardless of the default codes
outside the finite list of slots. -/
theorem pull (v : U) :
    ∃ T : Node (Subtype (hasPoint y v)) (K.N (F.level v - 1)),
      (∀ X, Within (hasPoint y v) X → T.d (X.subtype (hasPoint y v)) =
        (s.column v).D.d ((s.push v X).subtype (Owned s.M (F.level v-1) (s.home v)))) ∧
      ∀ X, Within (hasPoint y v) X →
        s.push v (Amalgam.Closure.close T X) = Amalgam.Closure.close (s.column v).D (s.push v X) := by
  by_cases hv : hasNode y v
  · obtain ⟨i,e⟩ := hv
    have inside : Within (Owned s.M (F.level v-1) (s.home v)) (D.reps s.x i) := by
      rw [s.placement.level e,s.on_node e]
      exact s.copy.within i
    have strong : Amalgam.Strong (s.column v).D (D.reps s.x i) := by
      rw [column,s.placement.level e,s.on_node e]
      exact s.copy.strong s.scene i
    exact (s.naming e).numerical (s.column v).D inside strong
  · have hn : ∀ x, ¬hasPoint y v x := fun _ h => hv (s.placement.point_node h).1
    have eq : Naming (hasPoint y v) (s.name v) ∅ := by
      refine ⟨s.injective v,?_⟩
      intro a
      simp [hn]
    exact eq.numerical (s.column v).D (fun x hx => (notMem_empty _ hx).elim)
      (by simpa only [Amalgam.Closure.empty] using Amalgam.Closure.strong (s.column v).D ∅)

def fibre (v : U) := (s.pull v).choose

theorem count {X} (h : Within (hasPoint y v) X) :
    (s.fibre v).d (X.subtype (hasPoint y v)) =
      (s.column v).D.d ((s.push v X).subtype (Owned s.M (F.level v-1) (s.home v))) :=
  (s.pull v).choose_spec.1 X h

theorem closes {X} (h : Within (hasPoint y v) X) :
    s.push v (Amalgam.Closure.close (s.fibre v) X) =
      Amalgam.Closure.close (s.column v).D (s.push v X) :=
  (s.pull v).choose_spec.2 X h

theorem unwrap {X} (h : Within (hasPoint y v) X) :
    Amalgam.Closure.close (s.fibre v) X =
      unpack s.f (Amalgam.Closure.close (s.column v).D (s.push v X)) := by
  rw [← s.closes h,s.unpack_push (Amalgam.Closure.within _ _)]

end Sample
end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.Sample.pull
#print axioms Transfer.Tree.Relabel.Sample.unwrap

