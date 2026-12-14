/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseMatch
import Transfer.NodeConcrete

/-!
# Finite closure on the actual carriers

First take parents and the owners of the prescribed representatives.
At each subsequent level, take strong closure after adding all forward
images into the selected nodes. No inverse images are required.
-/

namespace Transfer.Concrete
open FO Predimension Finset
open scoped Classical
noncomputable section

structure LocalModel (K : Menu) (M : Model) : Prop where
  ty : signature.Typed M
  rules : K.LocalTheory M

structure Window (w : ℕ → Prop) : Prop where
  root : w 0
  down : ∀ {n m}, n ≤ m → w m → w n

variable {M : Model} {K : Menu} {w : ℕ → Prop} {a b n m u v r s : ℕ}

namespace LocalModel
variable (h : LocalModel K M)

include h

theorem skeleton : Skeleton M := h.rules.1
theorem tree (n) : TreeLevel M n := (h.skeleton.2.2 n).2
theorem numerical (n u) : Numerical.Laws M n (K.N n) u :=
  (h.rules.2.2 n).1.1 u

def col (n u : ℕ) : Column M n (K.N n) u := Classical.choice (Numerical.column (h.numerical n u))

theorem own (e : owner M n a u) : mem M (.rep n) a ∧ mem M (.node (n+1)) u :=
  ⟨h.ty.support (n := 2) ⟨.owner n,rfl⟩ ![a,u] e 0,
   h.ty.support (n := 2) ⟨.owner n,rfl⟩ ![a,u] e 1⟩

theorem unique (e : owner M n a u) (g : owner M m a v) : n = m ∧ u = v := by
  have eq : SortId.rep n = .rep m := h.ty.unique (h.own e).1 (h.own g).1
  obtain rfl := SortId.rep.inj eq
  exact ⟨rfl,(h.tree n).2.2.2.2.1 _ _ _ e g⟩

theorem edge_to (e : edge M n u a b) :
    owner M (n+1) b u ∧ ∃ v, owner M n a v ∧ parent M (n+1) u v :=
  (h.tree n).2.2.2.2.2.2 _ _ _ e

theorem parent_of (e : mem M (.node (n+1)) u) :
    ∃ v, mem M (.node n) v ∧ parent M n u v := by
  obtain ⟨v,hv⟩ := (h.tree n).1 u e
  exact ⟨v,h.ty.support (n := 2) ⟨.parent n,rfl⟩ ![u,v] hv 1,hv⟩

def level (M : Model) (u : ℕ) :=
  if e : ∃ n, mem M (.node n) u then e.choose else 0

theorem level_eq (e : mem M (.node n) u) : level M u = n := by
  have p : ∃ n, mem M (.node n) u := ⟨_,e⟩
  unfold level
  rw [dite_eq_left p]
  exact SortId.node.inj (h.ty.unique p.choose_spec e)

structure TreeSet (M : Model) (w : ℕ → Prop) (Y : Finset ℕ) : Prop where
  here : ∀ u ∈ Y, ∃ n, w n ∧ mem M (.node n) u
  closed : ∀ u ∈ Y, ∀ n, mem M (.node (n+1)) u → ∃ v ∈ Y, parent M n u v

omit h in
theorem TreeSet.union {U V : Finset ℕ} (p : TreeSet M w U) (q : TreeSet M w V) :
    TreeSet M w (U ∪ V) where
  here u hu := (mem_union.mp hu).elim (p.here u) (q.here u)
  closed := by
    intro u hu n hn
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨v,hv,e⟩ := p.closed u hu n hn
      exact ⟨v,mem_union_left _ hv,e⟩
    · obtain ⟨v,hv,e⟩ := q.closed u hu n hn
      exact ⟨v,mem_union_right _ hv,e⟩

theorem ancestors (hw : Window w) (wn : w n) (e : mem M (.node n) u) :
    ∃ Y, TreeSet M w Y ∧ u ∈ Y := by
  induction n generalizing u with
  | zero =>
    refine ⟨{u},⟨?_,?_⟩,mem_singleton_self _⟩
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      exact ⟨0,wn,e⟩
    · intro v hv m hm
      obtain rfl := mem_singleton.mp hv
      have bad := (h.level_eq hm).symm.trans (h.level_eq e)
      omega
  | succ n ih =>
    obtain ⟨v,hv,p⟩ := h.parent_of e
    obtain ⟨Y,ok,hy⟩ := ih (hw.down (Nat.le_succ _) wn) hv
    refine ⟨insert u Y,⟨?_,?_⟩,mem_insert_self _ _⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨_,wn,e⟩
      exact ok.here z hz
    · intro z hz m hm
      rcases mem_insert.mp hz with rfl | hz
      · obtain rfl := Nat.succ.inj ((h.level_eq hm).symm.trans (h.level_eq e))
        exact ⟨v,mem_insert_of_mem hy,p⟩
      obtain ⟨y,yY,f⟩ := ok.closed z hz m hm
      exact ⟨y,mem_insert_of_mem yY,f⟩

theorem forest (hw : Window w) {A : Finset ℕ} (ha : ∀ a ∈ A, Visible M w a) :
    ∃ Y, TreeSet M w Y ∧ (∃ u ∈ Y, mem M (.node 0) u) ∧
      ∀ a ∈ A, a ∈ Y ∨ ∃ n u, u ∈ Y ∧ owner M n a u := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨u,e⟩ := h.ty.present (.node 0)
    obtain ⟨Y,p,q⟩ := h.ancestors hw hw.root e
    exact ⟨Y,p,⟨u,q,e⟩,by simp⟩
  | @insert a A _ ih =>
    obtain ⟨Y,p,⟨z,hz,root⟩,hit⟩ := ih (fun x hx => ha x (mem_insert_of_mem hx))
    have add : ∃ V, TreeSet M w V ∧ (a ∈ V ∨ ∃ n u, u ∈ V ∧ owner M n a u) := by
      rcases ha a (mem_insert_self _ _) with ⟨n,wn,e⟩ | ⟨n,wn,e⟩
      · obtain ⟨V,ok,v⟩ := h.ancestors hw wn e
        exact ⟨V,ok,Or.inl v⟩
      · obtain ⟨u,o⟩ := (h.tree n).2.2.2.1 a e
        obtain ⟨V,ok,v⟩ := h.ancestors hw wn (h.own o).2
        exact ⟨V,ok,Or.inr ⟨n,u,v,o⟩⟩
    obtain ⟨V,ok,v⟩ := add
    refine ⟨Y ∪ V,p.union ok,⟨z,mem_union_left _ hz,root⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · rcases v with v | ⟨n,u,b,c⟩
      · exact .inl (mem_union_right _ v)
      · exact .inr ⟨n,u,mem_union_right _ b,c⟩
    rcases hit r hr with v | ⟨n,u,b,c⟩
    · exact .inl (mem_union_left _ v)
    · exact .inr ⟨n,u,mem_union_left _ b,c⟩

def out (M : Model) (n u : ℕ) (R : Finset ℕ) :=
  (R.filter (fun a => ∃ b, edge M n u a b)).image (fun a => if e : ∃ b, edge M n u a b then e.choose else 0)

theorem edge_mem {R : Finset ℕ} (ha : a ∈ R) (e : edge M n u a b) : b ∈ out M n u R := by
  have p : ∃ b, edge M n u a b := ⟨_,e⟩
  apply mem_image.mpr
  refine ⟨a,mem_filter.mpr ⟨ha,p⟩,?_⟩
  rw [dite_eq_left p]
  exact (h.tree n).2.2.2.2.2.1 _ _ _ _ p.choose_spec e

def grow (n u : ℕ) (X : Finset ℕ) :=
  Amalgam.Closure.close (h.col n u).D (X.filter (Owned M n u))

theorem grows {X : Finset ℕ} (e : owner M n a u) (ha : a ∈ X) : a ∈ h.grow n u X :=
  Amalgam.Closure.extensive (h.col n u).D
    (fun _ hz => (mem_filter.mp hz).2) (mem_filter.mpr ⟨ha,e⟩)

theorem grew {X : Finset ℕ} (ha : a ∈ h.grow n u X) : owner M n a u :=
  Amalgam.Closure.within (h.col n u).D _ a ha

variable (Y A : Finset ℕ) 

def pool : ℕ → Finset ℕ
  | 0 => Y.biUnion fun u => h.grow 0 u A
  | n+1 => Y.biUnion fun u => h.grow (n+1) u (A ∪ out M n u (pool n))

def seed : ℕ → ℕ → Finset ℕ
  | 0, _ => A
  | n+1, u => A ∪ out M n u (h.pool Y A n)

theorem pool_eq (n) :
    h.pool Y A n = Y.biUnion (fun u => h.grow n u (h.seed Y A n u)) := by
  cases n <;> rfl

def height (M : Model) (Y : Finset ℕ) := Y.sup (level M)

def pts := (Finset.range (height M Y)).biUnion (h.pool Y A)

variable {Y A}

theorem bound (hu : u ∈ Y) (e : mem M (.node n) u) : n ≤ height M Y := by
  rw [← h.level_eq e]
  exact le_sup (f := level M) hu

theorem pts_iff : a ∈ h.pts Y A ↔ ∃ n u, u ∈ Y ∧ a ∈ h.grow n u (h.seed Y A n u) := by
  constructor
  · intro ha
    obtain ⟨n,_,p⟩ := mem_biUnion.mp ha
    rw [h.pool_eq] at p
    exact ⟨n,mem_biUnion.mp p⟩
  · rintro ⟨n,u,hu,p⟩
    refine mem_biUnion.mpr ⟨n,mem_range.mpr (h.bound hu (h.own (h.grew p)).2),?_⟩
    rw [h.pool_eq]
    exact mem_biUnion.mpr ⟨_,hu,p⟩

theorem member (ha : a ∈ h.pts Y A) : ∃ n u, u ∈ Y ∧ owner M n a u := by
  obtain ⟨n,u,hu,p⟩ := h.pts_iff.mp ha
  exact ⟨n,u,hu,h.grew p⟩

theorem include_seed (hu : u ∈ Y) (e : owner M n a u) (ha : a ∈ A) : a ∈ h.pts Y A := by
  refine h.pts_iff.mpr ⟨n,u,hu,h.grows e ?_⟩
  cases n with
  | zero => exact ha
  | succ => exact mem_union_left _ ha

theorem preserved (hu : u ∈ Y) (ha : a ∈ h.pts Y A) (e : edge M n u a b) :
    b ∈ h.pts Y A := by
  obtain ⟨hb,v,own,_⟩ := h.edge_to e
  obtain ⟨m,w',hw,p⟩ := h.pts_iff.mp ha
  obtain ⟨rfl,rfl⟩ := h.unique (h.grew p) own
  have hpool : a ∈ h.pool Y A m := by
    rw [h.pool_eq]
    exact mem_biUnion.mpr ⟨_,hw,p⟩
  exact h.pts_iff.mpr ⟨_,_,hu,h.grows hb (mem_union_right _ (h.edge_mem hpool e))⟩

theorem strong (hu : u ∈ Y) (n : ℕ) :
    Amalgam.Strong (h.col n u).D ((h.pts Y A).filter (Owned M n u)) := by
  have eq : (h.pts Y A).filter (Owned M n u) = h.grow n u (h.seed Y A n u) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,own⟩ := mem_filter.mp ha
      obtain ⟨m,v,_,p⟩ := h.pts_iff.mp ha
      obtain ⟨rfl,rfl⟩ := h.unique (h.grew p) own
      exact p
    · intro p
      exact mem_filter.mpr ⟨h.pts_iff.mpr ⟨n,u,hu,p⟩,h.grew p⟩
  rw [eq]
  exact Amalgam.Closure.strong _ _

end LocalModel
end
end Transfer.Concrete
#print axioms Transfer.Concrete.LocalModel.strong

