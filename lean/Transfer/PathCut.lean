/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseSelection
import Transfer.PathSide

/-!
# The finite configuration at a cut of the distinguished path

A selection at level i consists of off-path nodes and representatives.
Add the path itself through level m+1. The closed selections through m
then give a closed finite configuration of the extension scheme.
-/
namespace Transfer.Concrete.Spine
open Finset Predimension Numerical
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {M : Model} {K : Menu} {P : Spine K M} {m n a u : ℕ} {F : ℕ → P.U → Prop}

def Pick (P : Spine K M) (m : ℕ) (F : ℕ → P.U → Prop) (a : ℕ) :=
  (∃ n, n ≤ m+1 ∧ a = P.path n) ∨ ∃ n, n ≤ m ∧ P.Contains (F n) a

namespace Cut
variable (c : P.Cut m F)
include c

theorem finite : Set.Finite {a | P.Pick m F a} := by
  let U : Set ℕ := P.path '' (↑(range (m+2)) : Set ℕ)
  let V (i : Fin (m+1)) : Set ℕ := Subtype.val '' {x | F i.val x}
  have h : U.Finite := (range (m+2)).finite_toSet.image _
  have k : (⋃ i, V i).Finite :=
    Set.finite_iUnion (fun i => (c.1 i.val (Nat.le_of_lt_succ i.isLt)).1.image _)
  apply (h.union k).subset
  rintro a (⟨n,le,rfl⟩ | ⟨n,le,x,hx,rfl⟩)
  · exact Or.inl ⟨n,mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le le⟩,x,hx,rfl⟩)

theorem node (e : mem M (.node (n+1)) a) (ha : P.Pick m F a) :
    n ≤ m ∧ (a = P.path (n+1) ∨ P.Contains (F n) a) := by
  rcases ha with ⟨i,hi,rfl⟩ | ⟨i,hi,x,hx,rfl⟩
  · have eq := SortId.node.inj (P.ty.unique (P.nodes i) e)
    exact ⟨by omega,Or.inl (congrArg _ eq)⟩
  have eq := ((c.1 i hi).2.1 _ hx).symm.trans (P.node_time e)
  subst i
  exact ⟨hi,Or.inr ⟨x,hx,rfl⟩⟩

theorem rep (e : mem M (.rep n) a) (ha : P.Pick m F a) :
    n ≤ m ∧ P.Contains (F n) a := by
  rcases ha with ⟨i,_,rfl⟩ | ⟨i,hi,x,hx,rfl⟩
  · exact nomatch (show SortId.node _ = .rep _ from P.ty.unique (P.nodes i) e)
  have eq := ((c.1 i hi).2.1 _ hx).symm.trans (P.rep_time e)
  subst i
  exact ⟨hi,x,hx,rfl⟩

theorem up (e : mem M (.node (n+1)) a) (ha : P.Pick m F a) :
    ∃ b, P.Pick m F b ∧ mem M (.node n) b ∧ parent M n a b := by
  obtain ⟨le,h⟩ := c.node e ha
  rcases h with rfl | ⟨x,hx,rfl⟩
  · exact ⟨_,Or.inl ⟨n,by omega,rfl⟩,P.nodes n,P.steps n⟩
  obtain ⟨b,hb,p⟩ := P.parent_of e
  refine ⟨b,?_,hb,p⟩
  by_cases same : b = P.path n
  · exact Or.inl ⟨n,by omega,same⟩
  cases n with
  | zero => exact False.elim (same (P.skeleton.2.1 _ _ hb (P.nodes 0)))
  | succ n =>
    obtain ⟨y,rfl,_,_⟩ := P.ofNode hb same
    exact Or.inr ⟨n,by omega,y,(c.2 n le).1 x hx y (P.parent_selected p),rfl⟩

theorem owner_mem (e : owner M n a u) (ha : P.Pick m F a) : P.Pick m F u := by
  obtain ⟨le,x,hx,rfl⟩ := c.rep (P.own e).1 ha
  rcases (c.1 n le).2.2.1 x hx u e with r | r
  · exact Or.inl ⟨n+1,by omega,r⟩
  exact Or.inr ⟨n,le,r⟩

theorem carry {b} (e : edge M n u a b) (hu : P.Pick m F u) (ha : P.Pick m F a) :
    P.Pick m F b := by
  obtain ⟨bown,v,aown,_⟩ := P.edge_to e
  obtain ⟨le,h⟩ := c.node (P.own bown).2 hu
  obtain ⟨_,x,hx,rfl⟩ := c.rep (P.own aown).1 ha
  obtain ⟨y,rfl,_,_⟩ := P.ofRep (P.own bown).1
  have tx := P.rep_time (P.own aown).1
  refine Or.inr ⟨n+1,le,y,?_,rfl⟩
  rcases h with rfl | ⟨z,hz,rfl⟩
  · apply (c.2 n le).2 none (Or.inl rfl) x hx y
    apply (P.step_iff _ _ _).mpr
    rw [tx]
    exact e
  · have eq := (c.1 _ le).2.1 z hz
    have ch : P.child z := by
      unfold child
      rw [eq]
      exact (P.own bown).2
    apply (c.2 n le).2 (some z) (Or.inr ⟨z,hz,ch,rfl⟩) x hx y
    apply (P.step_iff _ _ _).mpr
    rw [tx]
    exact e

omit c in
theorem partition (ha : P.Pick m F a) :
    (∃ n, mem M (.node n) a) ∨ (∃ n, mem M (.rep n) a) := by
  rcases ha with ⟨i,_,rfl⟩ | ⟨i,_,x,_,rfl⟩
  · exact Or.inl ⟨i,P.nodes i⟩
  rcases P.side x with ⟨h,_⟩ | h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,h⟩

def nodes := c.finite.toFinset.filter fun a => ∃ n, mem M (.node n) a
def reps := c.finite.toFinset.filter fun a => ∃ n, mem M (.rep n) a

theorem nodes_iff : a ∈ c.nodes ↔ P.Pick m F a ∧ ∃ n, mem M (.node n) a :=
  mem_filter.trans (and_congr_left' c.finite.mem_toFinset)

theorem reps_iff : a ∈ c.reps ↔ P.Pick m F a ∧ ∃ n, mem M (.rep n) a :=
  mem_filter.trans (and_congr_left' c.finite.mem_toFinset)

theorem selected : a ∈ c.nodes ∪ c.reps ↔ P.Pick m F a := by
  rw [mem_union,c.nodes_iff,c.reps_iff]
  exact ⟨fun h => h.elim And.left And.left,fun h =>
    (partition h).elim (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)⟩

theorem strong (u n : ℕ) :
    Amalgam.Strong (P.col n u).D (c.reps.filter (Owned M n u)) := by
  let X := c.reps.filter (Owned M n u)
  have item : Items M n u (coord X) :=
    ⟨fun i => (mem_filter.mp (coord_mem X i)).2,fun _ _ e => (coord X).injective e⟩
  have eq : univ.image (coord X) = X := by rw [← map_eq_image,coord_eq]
  change Amalgam.Strong (P.col n u).D X
  rw [← eq,← (P.col n u).strong item]
  by_cases le : n ≤ m
  · apply (c.1 n le).2.2.2 _ _ item
    · intro i
      have hr := (mem_filter.mp (coord_mem X i)).1
      exact (c.rep (P.own (item.1 i)).1 (c.reps_iff.mp hr).1).2
    · intro a ha own
      have h := c.reps_iff.mpr ⟨Or.inr ⟨n,le,ha⟩,n,(P.own own).1⟩
      exact coord_hit (mem_filter.mpr ⟨h,own⟩ : a ∈ X)
  apply (P.closed_empty n).2.2.2 _ _ item
  · intro i
    have hr := (mem_filter.mp (coord_mem X i)).1
    exact False.elim (le (c.rep (P.own (item.1 i)).1 (c.reps_iff.mp hr).1).1)
  · rintro _ ⟨_,e,_⟩
    contradiction

theorem selection : P.toLocalModel.Selection (fun n => n ≤ m+1) c.nodes c.reps := by
  refine ⟨⟨?_,?_⟩,?_,?_,fun u _ n => c.strong u n,?_⟩
  · intro a ha
    obtain ⟨h,n,hn⟩ := c.nodes_iff.mp ha
    refine ⟨n,?_,hn⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.succ_le_succ (c.node hn h).1
  · intro a ha n hn
    obtain ⟨b,hb,mem,p⟩ := c.up hn (c.nodes_iff.mp ha).1
    exact ⟨b,c.nodes_iff.mpr ⟨hb,n,mem⟩,p⟩
  · exact ⟨P.path 0,c.nodes_iff.mpr ⟨Or.inl ⟨0,Nat.zero_le _,rfl⟩,0,P.nodes 0⟩,P.nodes 0⟩
  · intro a ha
    obtain ⟨h,n,hn⟩ := c.reps_iff.mp ha
    obtain ⟨u,e⟩ := (P.tree n).2.2.2.1 a hn
    exact ⟨n,u,c.nodes_iff.mpr ⟨c.owner_mem e h,_,(P.own e).2⟩,e⟩
  · intro n u a b hu ha e
    exact c.reps_iff.mpr ⟨c.carry e (c.nodes_iff.mp hu).1 (c.reps_iff.mp ha).1,
      n+1,(P.own (P.edge_to e).1).1⟩

end Cut
end
end Transfer.Concrete.Spine
#print axioms Transfer.Concrete.Spine.Cut.selection


/-!
# Bounded closure along a path

Adjoining the distinguished nodes to a finite selection allows one
to use the ordinary finite-coverage construction. Restricting back
to the remaining items gives bounded enlargement.
-/
namespace Transfer.Concrete.Spine
open Finset Predimension
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {K : Menu} {M : Model} {P : Spine K M} {m n u a : ℕ}
  {Y R : Finset ℕ} {w : ℕ → Prop}

namespace Selected
variable (s : P.toLocalModel.Selection w Y R)
include s

theorem node (e : mem M (.node n) u) (h : u ∈ Y ∪ R) : u ∈ Y := by
  rcases mem_union.mp h with r | r
  · exact r
  obtain ⟨k,_,_,o⟩ := s.here _ r
  exact nomatch (show SortId.node _ = .rep _ from P.ty.unique e (P.own o).1)

theorem rep (e : mem M (.rep n) a) (h : a ∈ Y ∪ R) : a ∈ R := by
  rcases mem_union.mp h with r | r
  · obtain ⟨_,_,b⟩ := s.tree.here _ r
    exact nomatch (show SortId.node _ = .rep _ from P.ty.unique b e)
  · exact r

theorem owned (e : owner M n a u) (h : a ∈ Y ∪ R) : u ∈ Y := by
  obtain ⟨_,_,hu,o⟩ := s.here _ (rep (P := P) s (P.own e).1 h)
  exact (P.unique o e).2 ▸ hu

theorem contains_rep (e : mem M (.rep n) a) :
    P.Contains (P.restrict (Y ∪ R) n) a ↔ a ∈ R := by
  constructor
  · rintro ⟨x,⟨_,h⟩,rfl⟩
    exact rep (P := P) s e h
  · intro h
    obtain ⟨x,rfl,t,_⟩ := P.ofRep e
    exact ⟨x,⟨t,mem_union_right _ h⟩,rfl⟩

theorem layer (n : ℕ) : P.Closed n (P.restrict (Y ∪ R) n) := by
  refine ⟨P.restricted_finite _ _,fun _ h => h.1,?_,?_⟩
  · intro x hx u o
    have hu := owned (P := P) s o hx.2
    by_cases e : u = P.path (n+1)
    · exact Or.inl e
    obtain ⟨z,rfl,t,_⟩ := P.ofNode (P.own o).2 e
    exact Or.inr ⟨z,⟨t,mem_union_left _ hu⟩,rfl⟩
  · intro u k y hy within full
    by_cases sel : u ∈ Y
    · have eq : univ.image y = R.filter (Owned M n u) := by
        ext a
        constructor
        · intro h
          obtain ⟨i,_,rfl⟩ := mem_image.mp h
          exact mem_filter.mpr ⟨(contains_rep (P := P) s (P.own (hy.1 i)).1).mp (within i),hy.1 i⟩
        · intro h
          obtain ⟨ha,e⟩ := mem_filter.mp h
          obtain ⟨i,hi⟩ := full a ((contains_rep (P := P) s (P.own e).1).mpr ha) e
          exact mem_image.mpr ⟨i,mem_univ _,hi⟩
      apply ((P.col n u).strong hy).mpr
      rw [eq]
      exact s.strong u sel n
    apply (P.closed_empty n).2.2.2 _ _ hy
    · intro i
      obtain ⟨_,h,eq⟩ := within i
      exact False.elim (sel (owned (P := P) s (hy.1 i) (eq ▸ h.2)))
    · rintro _ ⟨_,h,_⟩
      contradiction

theorem cut (inc : ∀ n, n ≤ m+1 → P.path n ∈ Y) :
    P.Cut m (P.restrict (Y ∪ R)) := by
  refine ⟨fun n _ => layer (P := P) s n,?_⟩
  intro n hn
  constructor
  · intro z hz x ex
    have e := (P.pred_iff z x).mp ex
    rw [hz.1] at e
    have a : mem M (.node (n+2)) z.val :=
      P.ty.support (n := 2) ⟨.parent (n+1),rfl⟩ ![z.val,x.val] e 0
    have b : mem M (.node (n+1)) x.val :=
      P.ty.support (n := 2) ⟨.parent (n+1),rfl⟩ ![z.val,x.val] e 1
    obtain ⟨u,hu,p⟩ := s.tree.closed _ (node (P := P) s a hz.2) _ a
    have eq := (P.tree _).2.1 _ _ _ p e
    exact ⟨P.node_time b,mem_union_left _ (eq ▸ hu)⟩
  · intro c hc x hx y ey
    have e := (P.step_iff _ _ _).mp ey
    rw [hx.1] at e
    obtain ⟨b,v,a,_⟩ := P.edge_to e
    have hu : P.target c n ∈ Y := by
      rcases hc with rfl | ⟨z,hz,_,rfl⟩
      · exact inc (n+2) (by omega)
      · exact node (P := P) s (P.own b).2 hz.2
    exact ⟨P.rep_time (P.own b).1,mem_union_right _ (s.closed n _ _ _ hu
      (rep (P := P) s (P.own a).1 hx.2) e)⟩

end Selected

theorem bounded (P : Spine K M) (m : ℕ) (F : ℕ → P.U → Prop)
    (fin : ∀ n, n ≤ m → ∃ l : List P.U, ∀ x, F n x → x ∈ l)
    (timed : ∀ n, n ≤ m → ∀ x, F n x → P.time x = n) :
    ∃ G, P.Cut m G ∧ ∀ n, n ≤ m → ∀ x, F n x → G n x := by
  let w := fun n => n ≤ m+1
  have hw : Window w := ⟨Nat.zero_le _,fun sub le => sub.trans le⟩
  have hp : Set.Finite {a | P.Pick m F a} := by
    let B (n : Fin (m+1)) : Set ℕ := Subtype.val '' {x | F n.val x}
    have fb (n : Fin (m+1)) : (B n).Finite := by
      obtain ⟨l,hl⟩ := fin n.val (Nat.le_of_lt_succ n.isLt)
      have f : Set.Finite {x | F n.val x} :=
        l.toFinset.finite_toSet.subset (fun x hx => List.mem_toFinset.mpr (hl x hx))
      exact f.image _
    apply (((range (m+2)).finite_toSet.image P.path).union (Set.finite_iUnion fb)).subset
    rintro a (⟨n,le,rfl⟩ | ⟨n,le,x,hx,rfl⟩)
    · exact Or.inl ⟨n,mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le le⟩,x,hx,rfl⟩)
  let A := hp.toFinset
  have vis (a) (ha : a ∈ A) : Visible M w a := by
    rcases (show P.Pick m F a from hp.mem_toFinset.mp ha) with
      ⟨n,le,rfl⟩ | ⟨n,le,x,hx,rfl⟩
    · exact Or.inl ⟨n,le,P.nodes _⟩
    have e := P.side x
    rw [timed n le x hx] at e
    rcases e with ⟨e,_⟩ | e
    · exact Or.inl ⟨n+1,Nat.succ_le_succ le,e⟩
    · exact Or.inr ⟨n,Nat.succ_le_succ le,e⟩
  obtain ⟨Y,tree,root,hit⟩ := P.forest hw vis
  let R := P.pts Y A
  have sel : P.toLocalModel.Selection w Y R :=
    ⟨tree,root,fun _ h => P.member h,fun _ h _ => P.strong h _,fun _ _ _ _ h g e =>
      P.preserved h g e⟩
  have all (a) (ha : P.Pick m F a) : a ∈ Y ∪ R := by
    have aA : a ∈ A := hp.mem_toFinset.mpr ha
    rcases hit _ aA with e | ⟨_,_,hu,e⟩
    · exact mem_union_left _ e
    exact mem_union_right _ (P.include_seed hu e aA)
  have inc (n) (le : n ≤ m+1) : P.path n ∈ Y :=
    Selected.node (P := P) sel (P.nodes n) (all _ (Or.inl ⟨n,le,rfl⟩))
  exact ⟨_,Selected.cut (P := P) sel inc,fun n le x hx =>
    ⟨timed n le x hx,all _ (Or.inr ⟨n,le,x,hx,rfl⟩)⟩⟩

end
end Transfer.Concrete.Spine
#print axioms Transfer.Concrete.Spine.bounded

