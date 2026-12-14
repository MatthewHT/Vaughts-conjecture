/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRegistry

/-!
# Choosing fresh names for every placed finite request

We first read the parent and owner graph of an admissible request
directly from the elementary diagrams. The graph is ranked by level
and sort. Once the old slots are fixed, we repeatedly name a remaining
slot of least rank, using a fresh successor or a fresh fibre name.
This does not require a bound on the sizes of the initial fibres.
-/

namespace Transfer.Concrete
open Finset
open scoped Classical
noncomputable section

namespace Description
variable (D : Description)

def role : D.Slots → SortId
  | .inl i => .node (D.level i)
  | .inr j => .rep (D.level (D.over j) - 1)

def back : D.Slots → D.Slots
  | .inl i => .inl (D.par i)
  | .inr j => .inl (D.over j)

def weight : SortId → ℕ
  | .node n => 2*n
  | .rep n => 2*(n+1)+1
  | _ => 0

def rank (i : D.Slots) := weight (D.role i)

def Link (M : Model) (x y : ℕ) : SortId → Prop
  | .node n => parent M (n-1) x y
  | .rep n => owner M n x y
  | _ => False

theorem link_unique {M : Model} (sk : Skeleton M) {x y z : ℕ} {s : SortId}
    (a : Link M x y s) (b : Link M x z s) : y = z := by
  cases s with
  | node n => exact (sk.2.2 (n-1)).2.2.1 x y z a b
  | rep n => exact (sk.2.2 n).2.2.2.2.2.1 x y z a b
  | value | row => contradiction

theorem falls (h : D.Formed) (i : D.Slots) (hi : 0 < D.rank i) :
    D.rank (D.back i) < D.rank i := by
  cases i with
  | inl i =>
    change 0 < 2 * D.level i at hi
    change 2 * D.level (D.par i) < 2 * D.level i
    have := h.2.2.1 i (by omega)
    omega
  | inr j =>
    change 2 * D.level (D.over j) < 2 * (D.level (D.over j) - 1 + 1) + 1
    omega

variable {D} {M : Model} {L : Menu} {t : Fin D.p → ℕ} {x : D.Slots → ℕ}

theorem Copy.role (h : D.Copy L M t x) (ty : signature.Typed M) (i : D.Slots) :
    mem M (D.role i) (x i) := by
  cases i with
  | inl i => exact h.2.2.1.2.1 i
  | inr j =>
    exact ty.support (n := 2) ⟨.owner (D.level (D.over j) - 1),rfl⟩
      ![x (.inr j),x (.inl (D.over j))] (h.2.2.1.2.2.2 j) 0

theorem Copy.link (h : D.Copy L M t x) (i) (hi : 0 < D.rank i) :
    Link M (x i) (x (D.back i)) (D.role i) := by
  cases i with
  | inl i =>
    change 0 < 2 * D.level i at hi
    exact h.2.2.1.2.2.1 i (by omega)
  | inr j => exact h.2.2.1.2.2.2 j

theorem Copy.root (h : D.Copy L M t x) (i) (hi : D.rank i = 0) :
    mem M (.node 0) (x i) := by
  cases i with
  | inl i =>
    change 2 * D.level i = 0 at hi
    rw [show 0 = D.level i by omega]
    exact h.2.2.1.2.1 i
  | inr j =>
    change 2 * (D.level (D.over j) - 1 + 1) + 1 = 0 at hi
    omega

end Description

namespace Request

structure Shape (r : Request) : Prop where
  formed : r.Q.Formed
  inj : Function.Injective r.slots
  role : ∀ s, r.Q.role (r.slots s) = r.P.role s
  back : ∀ s, 0 < r.P.rank s → r.Q.back (r.slots s) = r.slots (r.P.back s)
  root : ∀ s, r.Q.rank s = 0 → ∃ i, r.slots i = s

theorem Possible.shape {r : Request} {L : Menu} (h : r.Possible L) : r.Shape := by
  obtain ⟨M,t,y,ty,loc,Q,P⟩ := h
  have inj := Q.2.2.1.1
  have role (i) : r.Q.role (r.slots i) = r.P.role i :=
    ty.unique (Q.role ty _) (P.role ty i)
  refine ⟨Q.1,fun _ _ e => P.2.2.1.1 (congrArg y e),role,?_,?_⟩
  · intro i hi
    have ht : 0 < r.Q.rank (r.slots i) := by rw [Description.rank,role]; exact hi
    have hh := Q.link _ ht
    rw [role] at hh
    exact inj (Description.link_unique loc.1 hh (P.link _ hi))
  · intro s hs
    obtain ⟨i,hi⟩ := P.1.1
    have z : r.P.rank (.inl i) = 0 := by
      change 2 * r.P.level i = 0
      rw [hi,Nat.mul_zero]
    exact ⟨.inl i,inj (loc.1.2.1 _ _ (P.root _ z) (Q.root _ hs))⟩

end Request
end
end Transfer.Concrete

namespace Transfer.Tree
open Finset Concrete Configuration
open scoped Classical
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Predimension.Amalgam.Diagrams V K}
  {test : K 1 → Prop} {Z : Configuration F N J test}

def kind (F : Frame U I) : Name U V → SortId
  | .inl v => .node (F.level v)
  | .inr (v,_) => .rep (F.level v - 1)

def parentName (F : Frame U I) : Name U V → Name U V
  | .inl v => .inl (F.parent v)
  | .inr (v,_) => .inl v

structure Placed (F : Frame U I) (D : Description) (f : D.Slots → Name U V) : Prop where
  injective : Function.Injective f
  typed : ∀ i, kind F (f i) = D.role i
  links : ∀ i, 0 < D.rank i → parentName F (f i) = f (D.back i)

/-- Each vertex has unused successors, even after finitely many
exclusions. Every fibre has the analogous supply of new names. -/
structure Room (Z : Configuration F N J test) : Prop where
  child : ∀ (v : U) (W : Set (Name U V)), W.Finite →
    ∃ w, F.parent w = v ∧ F.level w = F.level v + 1 ∧ ¬Z.board.node w ∧ Sum.inl w ∉ W
  point : ∀ (v : U) (W : Set (Name U V)), W.Finite →
    ∃ x, ¬Z.board.point v x ∧ Sum.inr (v,x) ∉ W

namespace Room

variable {D : Description} (H : Room Z)

omit [LinearOrder I] in
private theorem vertex {z : Name U V} {n} (h : kind F z = .node n) :
    ∃ v, z = .inl v ∧ F.level v = n := by
  rcases z with v | ⟨v,x⟩
  · exact ⟨v,rfl,SortId.node.inj h⟩
  · simp [kind] at h

include H in
theorem fresh (h : D.Formed) (s : D.Slots) (pos : 0 < D.rank s)
    (z : Name U V) (hz : kind F z = D.role (D.back s)) (W : Set (Name U V)) (hw : W.Finite) :
    ∃ y, kind F y = D.role s ∧ parentName F y = z ∧ ¬Z.uses y ∧ y ∉ W := by
  cases s with
  | inl i =>
    change 0 < 2 * D.level i at pos
    change kind F z = .node (D.level (D.par i)) at hz
    obtain ⟨v,rfl,hv⟩ := vertex hz
    obtain ⟨w,e,k,out,fr⟩ := H.child v W hw
    have eq : F.level w = D.level i := k.trans
      ((congrArg Nat.succ hv).trans (h.2.2.1 i (by omega)))
    exact ⟨.inl w,congrArg SortId.node eq,congrArg Sum.inl e,out,fr⟩
  | inr j =>
    change kind F z = .node (D.level (D.over j)) at hz
    obtain ⟨v,rfl,hv⟩ := vertex hz
    obtain ⟨x,out,fr⟩ := H.point v W hw
    refine ⟨.inr (v,x),?_,rfl,out,fr⟩
    exact congrArg SortId.rep (congrArg (fun n => n-1) hv)

/-- A partial assignment, closed downwards in the parent graph.
The previously assigned slots are fixed throughout the construction. -/
private structure Partial (Z : Configuration F N J test) (D : Description)
    (W : Set (Name U V)) (A T : Finset D.Slots) (f : D.Slots → Name U V) : Prop where
  sub : A ⊆ T
  inj : Set.InjOn f ↑T
  typed : ∀ i ∈ T, kind F (f i) = D.role i
  links : ∀ i ∈ T, 0 < D.rank i → D.back i ∈ T ∧ parentName F (f i) = f (D.back i)
  clear : ∀ i ∈ T, i ∉ A → ¬Z.uses (f i) ∧ f i ∉ W

private theorem Partial.extend {W : Set (Name U V)} {A T : Finset D.Slots}
    {f : D.Slots → Name U V} (p : Partial Z D W A T f)
    {s : D.Slots} (hs : s ∉ T) (back : D.back s ∈ T)
    {y : Name U V} (kindY : kind F y = D.role s) (py : parentName F y = f (D.back s))
    (nZ : ¬Z.uses y) (nW : y ∉ W) (new : y ∉ T.image f) :
    ∃ g, Partial Z D W A (insert s T) g ∧ ∀ i ∈ T, g i = f i := by
  let g (i : D.Slots) := if i = s then y else f i
  have same (i) (hi : i ∈ T) : g i = f i := ite_eq_right (fun e : i = s => hs (e ▸ hi))
  have freshY (i) (hi : i ∈ T) : y ≠ f i := fun e =>
    new (mem_image.mpr ⟨i,hi,e.symm⟩)
  have eq : g s = y := ite_eq_left rfl
  refine ⟨g,⟨p.sub.trans (subset_insert _ _),?_,?_,?_,?_⟩,same⟩
  · intro i hi j hj he
    rcases mem_insert.mp hi with ei | it
    · subst i
      rcases mem_insert.mp hj with ej | jt
      · exact ej.symm
      · exact (freshY _ jt (eq.symm.trans (he.trans (same j jt)))).elim
    · rcases mem_insert.mp hj with ej | jt
      · subst j
        exact (freshY _ it (eq.symm.trans (he.symm.trans (same i it)))).elim
      · exact p.inj it jt ((same i it).symm.trans (he.trans (same j jt)))
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · rw [eq]; exact kindY
    · rw [same i h]; exact p.typed i h
  · intro i hi pos
    rcases mem_insert.mp hi with rfl | h
    · rw [eq,same _ back]
      exact ⟨mem_insert_of_mem back,py⟩
    · obtain ⟨hb,k⟩ := p.links i h pos
      rw [same i h,same _ hb]
      exact ⟨mem_insert_of_mem hb,k⟩
  · intro i hi hn
    rcases mem_insert.mp hi with rfl | h
    · rw [eq]; exact ⟨nZ,nW⟩
    · rw [same i h]; exact p.clear _ h hn

variable {W : Set (Name U V)} {A : Finset D.Slots}
include H

private theorem fill (form : D.Formed) (hw : W.Finite)
    (roots : ∀ i, D.rank i = 0 → i ∈ A)
    (T : Finset D.Slots) (f : D.Slots → Name U V) (p : Partial Z D W A T f) :
    ∃ g, Partial Z D W A univ g ∧ ∀ i ∈ T, g i = f i := by
  by_cases done : T = univ
  · exact ⟨f,done ▸ p,fun _ _ => rfl⟩
  have ne : (univ \ T).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => done (Subset.antisymm (subset_univ _) h)
  obtain ⟨s,hs,m⟩ := Finset.exists_min_image (univ \ T) D.rank ne
  have no := (mem_sdiff.mp hs).2
  have pos : 0 < D.rank s :=
    Nat.pos_of_ne_zero (fun h => no (p.sub (roots _ h)))
  have hb : D.back s ∈ T := by
    by_contra negative
    exact (not_le.mpr (D.falls form s pos))
      (m _ (mem_sdiff.mpr ⟨mem_univ _,negative⟩))
  obtain ⟨y,hk,he,nz,out⟩ := H.fresh form s pos _ (p.typed _ hb)
    (W ∪ ↑(T.image f)) (hw.union (T.image f).finite_toSet)
  obtain ⟨g,k,agree⟩ := p.extend no hb hk he nz (fun h => out (Or.inl h)) (fun h => out (Or.inr h))
  have ht := Finset.card_lt_univ_of_notMem no
  obtain ⟨g',k',agree'⟩ := fill form hw roots (insert s T) g k
  exact ⟨g',k',fun i hi => (agree' _ (mem_insert_of_mem hi)).trans (agree _ hi)⟩
termination_by Fintype.card D.Slots - T.card
decreasing_by rw [card_insert_of_notMem no]; omega

theorem assign {r : Request} (shape : r.Shape)
    {x : r.P.Slots → Name U V} (old : Placed F r.P x) (hw : W.Finite) :
    ∃ y : r.Q.Slots → Name U V, Placed F r.Q y ∧ (∀ i, y (r.slots i) = x i) ∧
      ∀ i, Z.uses (y i) ∨ y i ∈ W → ∃ a, x a = y i := by
  obtain ⟨root,hroot⟩ := shape.formed.1
  have meet : Nonempty r.P.Slots := by
    obtain ⟨i,_⟩ := shape.root (.inl root) (by
      change 2 * r.Q.level root = _
      rw [hroot,Nat.mul_zero])
    exact ⟨i⟩
  let f := x ∘ Function.invFun r.slots
  have eq (a) : f (r.slots a) = x a :=
    congrArg x (Function.leftInverse_invFun shape.inj a)
  let S := univ.image r.slots
  have here (a) : r.slots a ∈ S := mem_image_of_mem _ (mem_univ _)
  have partialS : Partial Z r.Q W S S f := by
    refine ⟨Subset.rfl,?_,?_,?_,fun _ h hn => (hn h).elim⟩
    · intro i hi j hj e
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      rw [eq,eq] at e
      exact congrArg _ (old.injective e)
    · intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      rw [eq,shape.role]
      exact old.typed a
    · intro i hi pos
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      rw [Description.rank,shape.role] at pos
      rw [shape.back a pos,eq,eq]
      exact ⟨here _,old.links _ pos⟩
  have roots (i) (hi : r.Q.rank i = 0) : i ∈ S := by
    obtain ⟨a,rfl⟩ := shape.root _ hi
    exact here _
  obtain ⟨y,t,agree⟩ := H.fill shape.formed hw roots S f partialS
  have same (a) : y (r.slots a) = x a := (agree _ (here a)).trans (eq a)
  refine ⟨y,⟨fun i j h => t.inj (mem_univ _) (mem_univ _) h,
    fun i => t.typed i (mem_univ _),fun i pos => (t.links i (mem_univ _) pos).2⟩,same,?_⟩
  intro i hi
  by_cases h : i ∈ S
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨a,(same a).symm⟩
  · have k := t.clear i (mem_univ _) h
    exact (hi.elim k.1 k.2).elim

end Room

namespace Registry
variable (B : Registry F N J test) (L : Menu)

/-- These are properties of the finite tables. The extension field
requires a copy only on the new *finite* diagram, before amalgamation
with the growing model. In particular the placement is arbitrary. -/
structure Tables : Prop where
  address : ∀ D t x R, B.code D t x = some R → Placed F D x
  names : ∀ D t x R, B.code D t x = some R → ∀ w, R.uses w ↔ ∃ i, x i = w
  extension : ∀ r : Request, r.Possible L → ∀ t, B.order r.Q t → ∀ x R,
    B.code r.P (t ∘ r.params) x = some R → ∀ y, Placed F r.Q y →
      (∀ i, y (r.slots i) = x i) → ∃ T, B.code r.Q t y = some T ∧ R.Sub T

theorem available (T : B.Tables L) (h : Room Z) : B.Available L Z := by
  intro r hr t ht x R cr W hw
  obtain ⟨y,hy,eq,clear⟩ := h.assign hr.shape (T.address _ _ _ _ cr) hw
  obtain ⟨A,ca,sub⟩ := T.extension r hr t ht x R cr y hy eq
  refine ⟨y,A,ca,eq,sub,?_⟩
  intro w used avoid
  obtain ⟨i,rfl⟩ := (T.names _ _ _ _ ca w).mp used
  exact (T.names _ _ _ _ cr _).mpr (clear i avoid)

end Registry
end
end Transfer.Tree

#print axioms Transfer.Concrete.Request.Possible.shape
#print axioms Transfer.Tree.Room.assign
#print axioms Transfer.Tree.Registry.available

