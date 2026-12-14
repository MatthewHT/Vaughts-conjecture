/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathCut
import Transfer.RowPresentationMatch

/-!
# Finite closed selections from matched slots

The node and representative slots of a copy form a closed selection
in the ambient model. First recover that selection, then recover the
relation on names and its action on finite tables.
-/

namespace Transfer.Concrete
open Finset
open scoped Classical
noncomputable section

variable {K : Menu} {M N : Model} {w : ℕ → Prop} {e : Scale M N w}
  {m n a b u v : ℕ}

namespace Description

def nodeSet (D : Description) (x : D.Slots → ℕ) := univ.image (fun i => x (.inl i))
def repSet (D : Description) (x : D.Slots → ℕ) := univ.image (fun j => x (.inr j))

theorem slot_iff (D : Description) (x : D.Slots → ℕ) (a : ℕ) :
    a ∈ D.nodeSet x ∪ D.repSet x ↔ ∃ i, x i = a := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨.inl i,hi⟩
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨.inr i,hi⟩
  · rintro ⟨i|j,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

variable {D : Description} {t : Fin D.p → ℕ} {x : D.Slots → ℕ}
  (q : D.Copy K M t x) (p : LocalModel K M)

include q p

theorem slot_node (ha : mem M (.node n) a) (h : ∃ i, x i = a) :
    a ∈ D.nodeSet x := by
  obtain ⟨i|j,rfl⟩ := h
  · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · exact nomatch (show SortId.node _ = .rep _ from
      p.ty.unique ha (p.own (q.2.2.1.2.2.2 j)).1)

theorem selected (wd : Within D w) :
    p.Selection w (D.nodeSet x) (D.repSet x) := by
  have level (i : Fin D.a) {n} (h : mem M (.node n) (x (.inl i))) : D.level i = n :=
    SortId.node.inj (p.ty.unique (q.2.2.1.2.1 i) h)
  have nn (i : Fin D.a) : x (.inl i) ∈ D.nodeSet x :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨D.level i,wd _ (q.1.2.1 i),q.2.2.1.2.1 i⟩
  · intro u hu n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have eq := level i hn
    have h := q.2.2.1.2.2.1 i (by omega)
    rw [eq,Nat.add_sub_cancel] at h
    exact ⟨_,nn _,h⟩
  · obtain ⟨i,hi⟩ := q.1.1
    exact ⟨_,nn i,hi ▸ q.2.2.1.2.1 i⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,_,nn _,q.2.2.1.2.2.2 j⟩
  · intro u hu n
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    by_cases hi : D.level i = n+1
    · let y := x ∘ Sum.inr ∘ Numerical.coord (D.fibre i)
      have hs := q.2.2.2.2.1 i (by omega)
      rw [hi,Nat.add_sub_cancel] at hs
      have eq : (D.repSet x).filter (Owned M n (x (.inl i))) = univ.image y := by
        ext a
        constructor
        · intro ha
          obtain ⟨hr,ho⟩ := mem_filter.mp ha
          obtain ⟨j,hj⟩ := Partial.fibre p q (D.slot_iff x) (mem_union_right _ hr) ho
          exact mem_image.mpr ⟨j,mem_univ _,hj⟩
        · intro ha
          obtain ⟨j,_,rfl⟩ := mem_image.mp ha
          exact mem_filter.mpr ⟨mem_image.mpr
            ⟨Numerical.coord (D.fibre i) j,mem_univ _,rfl⟩,hs.1.1 j⟩
      rw [eq]
      exact ((p.col _ _).strong hs.1).mp hs
    · have empty : (D.repSet x).filter (Owned M n (x (.inl i))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hi (level i (p.own (mem_filter.mp ha).2).2)
      rw [empty]
      unfold Predimension.Amalgam.Strong
      rw [show (∅ : Finset ℕ).subtype (Owned M n (x (.inl i))) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ h => notMem_empty _ (mem_subtype.mp h)]
      exact (p.col n _).D.empty_strong
  · intro n u a b hu ha g
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    have hi := level i (p.own (p.edge_to g).1).2
    have h := q.2.2.2.1 i (by omega) j b
    rw [hi,show n+1+1-2 = n by omega] at h
    obtain ⟨s,_,rfl⟩ := h.mp g
    exact mem_image.mpr ⟨s,mem_univ _,rfl⟩

end Description

namespace Match

def Raw (T : Match K e) (a b : ℕ) := ∃ i, T.x i = a ∧ T.y i = b

namespace Raw
variable {T : Match K e} (h : T.Raw a b)
include h

theorem flip (ty : signature.Typed M) : (T.swap ty).Raw b a :=
  let ⟨i,x,y⟩ := h
  ⟨i,y,x⟩

theorem one (g : T.Raw a v) : b = v := by
  obtain ⟨i,x,y⟩ := h
  obtain ⟨j,r,s⟩ := g
  exact y.symm.trans ((congrArg T.y (T.l.2.2.1.1 (x.trans r.symm))).trans s)

theorem unique (g : T.Raw u b) : a = u := by
  obtain ⟨i,x,y⟩ := h
  obtain ⟨j,r,s⟩ := g
  exact x.symm.trans ((congrArg T.x (T.r.2.2.1.1 (y.trans s.symm))).trans r)

theorem left (tm : signature.Typed M) : Visible M w a := by
  obtain ⟨i,rfl,_⟩ := h
  exact Description.visible tm T.wd T.l i

theorem right (tn : signature.Typed N) : Visible N w b := by
  obtain ⟨i,_,rfl⟩ := h
  exact Description.visible tn T.wd T.r i

theorem ground (tm : signature.Typed M) (tn : signature.Typed N) :
    T.Pair ⟨a,h.left tm⟩ ⟨b,h.right tn⟩ := h

variable (p : LocalModel K M) (q : LocalModel K N)
include p q

theorem node (ha : mem M (.node n) a) : mem N (.node n) b := by
  obtain ⟨i,l,_,y⟩ := (h.ground p.ty q.ty).node p.ty ha
  change T.y _ = b at y
  rw [← y,← l]
  exact T.r.2.2.1.2.1 i

theorem rep (ha : mem M (.rep n) a) : mem N (.rep n) b := by
  obtain ⟨j,l,_,y⟩ := (h.ground p.ty q.ty).rep p.ty ha
  change T.y _ = b at y
  have own := T.r.2.2.1.2.2.2 j
  rw [l,y] at own
  exact q.ty.support (n := 2) ⟨.owner n,rfl⟩ ![b,_] own 0

theorem par (g : T.Raw u v) (ha : parent M n a u) : parent N n b v :=
  (h.ground p.ty q.ty).parent (g.ground p.ty q.ty) p.ty p.skeleton
    (p.ty.support (n := 2) ⟨.parent n,rfl⟩ ![a,u] ha 0) ha

theorem own (g : T.Raw u v) (ha : owner M n a u) : owner N n b v :=
  (h.ground p.ty q.ty).owner (g.ground p.ty q.ty) p.ty p.skeleton (p.own ha).1 ha

theorem ed {c d} (g : T.Raw u v) (i : T.Raw c d) (ha : edge M n a u c) :
    edge N n b v d :=
  (h.ground p.ty q.ty).edge (g.ground p.ty q.ty) (i.ground p.ty q.ty) p.ty
    (p.own (p.edge_to ha).1).2 (p.ty.support (n := 3) ⟨.edge n,rfl⟩ ![a,u,c] ha 1) ha

end Raw

theorem raw_tables {T : Match K e} (p : LocalModel K M) (q : LocalModel K N)
    (n k) {x y : Fin k → ℕ} (xy : ∀ i, T.Raw (x i) (y i)) :
    (∀ d, val M n x d → val N n y d) ∧
    (∀ d, block M n x d → block N n y d) ∧
    ∀ t, deadline M n x t → deadline N n y (e.f t) := by
  cases k with
  | zero => exact ⟨fun _ => id,fun _ => id,fun _ => id⟩
  | succ k =>
    let a := fun i => (⟨x i,(xy i).left p.ty⟩ : Ground M w)
    let b := fun i => (⟨y i,(xy i).right q.ty⟩ : Ground N w)
    have pairs (i) : T.Pair (a i) (b i) := xy i
    have move (loc : Located M n x) :=
      table (n := n) pairs p.ty p.rules
        (fun i => (p.own (loc.choose_spec.1 i)).1) loc
    refine ⟨?_,?_,?_⟩
    · intro d hd
      exact (move ((p.rules.2.2 n).1.2.1 k d x hd)).1 d hd
    · intro d hd
      obtain ⟨listed,z,strong,_⟩ := (p.rules.2.2 n).1.2.2.1 (k+1) d x hd
      exact (move ⟨z,strong.1⟩).2.1 d listed hd
    · intro t ht
      have pending := ((p.rules.2.2 n).2.1.1 (k+1) x).1.mpr ⟨t,ht⟩
      exact (move pending.2.1).2.2 t ht

end Match


end
end Transfer.Concrete

#print axioms Transfer.Concrete.Description.selected
#print axioms Transfer.Concrete.Match.raw_tables

