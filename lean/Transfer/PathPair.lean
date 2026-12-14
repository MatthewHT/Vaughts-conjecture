/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathCut

/-!
# Matching two paths up to a finite level

Facts on a tuple record the numerical table, the block symbols,
deadlines in common coordinates, and the owner relation. Next-level
transport is handled separately. The distinguished nodes are paired
by their levels and do not use any additional coordinates.
-/
namespace Transfer.Concrete.Spine
open Finset PathLifting
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {K : Menu} {M N : Model} {P : Spine K M} {Q : Spine K N}
  {n m k a b : ℕ}

structure Facts where
  counts : ℕ → Prop
  blocks : ℕ → Prop
  times : ℕ → Prop
  onPath : Prop
  owns : Prop

def Owns (M : Model) (n : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → Prop
  | 2, x => owner M n (x 0) (x 1)
  | _, _ => False

def facts (P : Spine K M) (t : ℕ → ℕ) (n k : ℕ) (x : Fin k → P.U) : Facts where
  counts := val M n (Subtype.val ∘ x)
  blocks := block M n (Subtype.val ∘ x)
  times z := ∃ a, deadline M n (Subtype.val ∘ x) a ∧ t a = z
  onPath := ∀ i, owner M n (x i).val (P.path (n+1))
  owns := Owns M n (Subtype.val ∘ x)

abbrev Pairs (P : Spine K M) (Q : Spine K N) := ℕ → P.U → Q.U → Prop

def src (g : Pairs P Q) (n : ℕ) (x : P.U) := ∃ y, g n x y
def dst (g : Pairs P Q) (n : ℕ) (y : Q.U) := ∃ x, g n x y

def Graph (m : ℕ) (g : Pairs P Q) (a b : ℕ) :=
  (∃ n, n ≤ m+1 ∧ P.path n = a ∧ Q.path n = b) ∨
  ∃ n, n ≤ m ∧ ∃ x y, g n x y ∧ x.val = a ∧ y.val = b

structure Compatible (m : ℕ) (g : Pairs P Q) (l r : ℕ → ℕ) : Prop where
  left : P.Cut m (src g)
  right : Q.Cut m (dst g)
  single : ∀ n, n ≤ m → ∀ x y z, g n x y → g n x z → y = z
  unique : ∀ n, n ≤ m → ∀ x y z, g n x z → g n y z → x = y
  child : ∀ n, n ≤ m → ∀ x y, g n x y → (P.child x ↔ Q.child y)
  data : ∀ n, n ≤ m → ∀ k (x : Fin k → P.U) (y : Fin k → Q.U),
    (∀ i, g n (x i) (y i)) → P.facts l n k x = Q.facts r n k y
  parent : ∀ n, n < m → ∀ x y, g (n+1) x y → Rel (g n) (P.pred x) (Q.pred y)
  path : ∀ n, n < m → ∀ x y, g n x y → Rel (g (n+1)) (P.step none x) (Q.step none y)
  side : ∀ n, n < m → ∀ z t, g (n+1) z t → P.child z → ∀ x y, g n x y →
    Rel (g (n+1)) (P.step (some z) x) (Q.step (some t) y)

structure TransportIso (P : Spine K M) (Q : Spine K N) (l r : ℕ → ℕ) where
  map : P.U → Q.U
  inj : ∀ x y, map x = map y → x = y
  onto : ∀ y, ∃ x, map x = y
  time : ∀ x, Q.time (map x) = P.time x
  child : ∀ x, P.child x ↔ Q.child (map x)
  data : ∀ n k (xs : Fin k → P.U), (∀ i, P.time (xs i) = n) →
    P.facts l n k xs = Q.facts r n k (map ∘ xs)
  parent : ∀ z, 0 < P.time z → (P.pred z).map map = Q.pred (map z)
  path : ∀ x, (P.step none x).map map = Q.step none (map x)
  side : ∀ z x, P.child z → P.time z = P.time x + 1 →
    (P.step (some z) x).map map = Q.step (some (map z)) (map x)

namespace Compatible
variable {g : Pairs P Q} {l r : ℕ → ℕ} (c : Compatible m g l r)
include c

theorem times {x y} (hn : n ≤ m) (xy : g n x y) :
    P.time x = n ∧ Q.time y = n :=
  ⟨(c.left.1 n hn).2.1 x ⟨y,xy⟩,(c.right.1 n hn).2.1 y ⟨x,xy⟩⟩

theorem symm : Compatible m (fun n y x => g n x y) r l where
  left := c.right
  right := c.left
  single n hn x y z a b := c.unique n hn y z x a b
  unique n hn x y z a b := c.single n hn z x y a b
  child n hn x y a := (c.child n hn y x a).symm
  data n hn k x y a := (c.data n hn k y x a).symm
  parent n hn x y a := (c.parent n hn y x a).symm
  path n hn x y a := (c.path n hn y x a).symm
  side n hn z t a ht x y b :=
    (c.side n hn t z a ((c.child _ hn _ _ a).mpr ht) y x b).symm

omit c in
theorem flip (h : Graph m g a b) : Graph m (fun n y x => g n x y) b a := by
  rcases h with ⟨i,hi,j,k⟩ | ⟨i,hi,x,y,p,hx,hy⟩
  · exact Or.inl ⟨i,hi,k,j⟩
  · exact Or.inr ⟨i,hi,y,x,p,hy,hx⟩

omit c in
theorem graph_iff : P.Pick m (src g) a ↔ ∃ b, Graph m g a b := by
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,x,⟨y,e⟩,rfl⟩)
    · exact ⟨_,Or.inl ⟨i,hi,rfl,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨i,hi,x,y,e,rfl,rfl⟩⟩
  · rintro ⟨_,⟨i,hi,rfl,rfl⟩ | ⟨i,hi,x,y,e,rfl,rfl⟩⟩
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨i,hi,x,⟨y,e⟩,rfl⟩

omit c in
theorem path_unique (i) (h : Graph m g (P.path i) b) : b = Q.path i := by
  rcases h with ⟨j,_,eq,rfl⟩ | ⟨_,_,x,_,_,eq,_⟩
  · have n := P.nodes j
    rw [eq] at n
    exact congrArg Q.path (SortId.node.inj (P.ty.unique n (P.nodes i)))
  · exact False.elim (P.off x i eq)

theorem one {b'} (h : Graph m g a b) (h' : Graph m g a b') : b = b' := by
  rcases h with ⟨i,_,rfl,rfl⟩ | ⟨i,hi,x,y,e,rfl,rfl⟩
  · exact (path_unique i h').symm
  rcases h' with ⟨j,_,ex,_⟩ | ⟨j,hj,z,t,p,ex,rfl⟩
  · exact False.elim (P.off x _ ex.symm)
  obtain rfl := Subtype.ext ex
  obtain rfl := ((c.times hi e).1).symm.trans (c.times hj p).1
  exact congrArg Subtype.val (c.single _ hi _ _ _ e p)

theorem node (h : Graph m g a b) (ha : mem M (.node n) a) :
    n ≤ m+1 ∧ mem N (.node n) b := by
  rcases h with ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,x,y,e,rfl,rfl⟩
  · obtain rfl := SortId.node.inj (P.ty.unique ha (P.nodes i))
    exact ⟨hi,Q.nodes _⟩
  have ch : P.child x := by
    rcases P.split x with ch | ⟨_,r⟩
    · exact ch.1
    · exact nomatch (show SortId.node _ = .rep _ from P.ty.unique ha r)
  have eq := SortId.node.inj (P.ty.unique ha ch)
  have hc := (c.child i hi x y e).mp ch
  unfold Spine.child at hc
  rw [(c.times hi e).2] at hc
  rw [eq,(c.times hi e).1]
  exact ⟨Nat.succ_le_succ hi,hc⟩

theorem rep (h : Graph m g a b) (ha : mem M (.rep n) a) :
    n ≤ m ∧ ∃ x y, g n x y ∧ x.val = a ∧ y.val = b ∧ mem N (.rep n) b := by
  rcases h with ⟨i,_,rfl,_⟩ | ⟨i,hi,x,y,e,rfl,rfl⟩
  · exact nomatch (show SortId.rep _ = .node _ from P.ty.unique ha (P.nodes i))
  obtain rfl := (P.rep_time ha).symm.trans (c.times hi e).1
  have ch : ¬P.child x := fun hx =>
    nomatch (show SortId.node _ = .rep _ from P.ty.unique hx ha)
  have v := (Q.split y).resolve_left (fun hy => ch ((c.child _ hi _ _ e).mpr hy.1))
  exact ⟨hi,x,y,e,rfl,rfl,(c.times hi e).2 ▸ v.2⟩

theorem par {a' b'} (h : Graph m g a b) (j : Graph m g a' b')
    (ha : Concrete.parent M n a a') : Concrete.parent N n b b' := by
  have ma : mem M (.node (n+1)) a :=
    P.ty.support (n := 2) ⟨.parent n,rfl⟩ ![a,a'] ha 0
  have ma' : mem M (.node n) a' :=
    P.ty.support (n := 2) ⟨.parent n,rfl⟩ ![a,a'] ha 1
  obtain ⟨le,mq⟩ := c.node h ma
  rcases h with ⟨i,_,rfl,rfl⟩ | ⟨i,hi,x,y,hxy,rfl,rfl⟩
  · have eq := SortId.node.inj (P.ty.unique (P.nodes i) ma)
    subst i
    have ep := (P.tree n).2.1 _ _ _ ha (P.steps n)
    subst a'
    rw [path_unique n j]
    exact Q.steps n
  have tx := P.node_time ma
  have ty := Q.node_time mq
  have eq := (c.times hi hxy).1.symm.trans tx
  subst i
  obtain ⟨v,mv,pv⟩ := Q.parent_of mq
  suffices eq : v = b' by rwa [← eq]
  by_cases hp : a' = P.path n
  · subst a'
    rw [path_unique n j]
    by_contra ne
    cases n with
    | zero => exact ne (Q.skeleton.2.1 _ _ mv (Q.nodes 0))
    | succ n =>
      obtain ⟨z,rfl,_,_⟩ := Q.ofNode mv ne
      have rel := c.parent n hi x y hxy
      rw [P.parent_unassigned ha rfl,Q.parent_selected pv] at rel
      exact rel
  cases n with
  | zero => exact False.elim (hp (P.skeleton.2.1 _ _ ma' (P.nodes 0)))
  | succ n =>
    obtain ⟨z,rfl,_,_⟩ := P.ofNode ma' hp
    have rel := c.parent n hi x y hxy
    rw [P.parent_selected ha] at rel
    cases e : Q.pred y with
    | none =>
      rw [e] at rel
      exact False.elim rel
    | some t =>
      rw [e] at rel
      have et := (Q.pred_iff _ _).mp e
      rw [ty] at et
      exact ((Q.tree _).2.1 _ _ _ pv et).trans
        (c.one (Or.inr ⟨n,by omega,z,t,rel,rfl,rfl⟩) j)

theorem own {a' b'} (h : Graph m g a b) (j : Graph m g a' b')
    (ha : owner M n a a') : owner N n b b' := by
  obtain ⟨ma,ma'⟩ := P.own ha
  obtain ⟨hi,x,y,p,rfl,rfl,_⟩ := c.rep h ma
  rcases j with ⟨i,_,rfl,rfl⟩ | ⟨i,le,z,t,q,rfl,rfl⟩
  · have eq := SortId.node.inj (P.ty.unique (P.nodes i) ma')
    subst i
    have e := congrArg Facts.onPath (c.data n hi 1 (fun _ => x) (fun _ => y) (fun _ => p))
    have b := Eq.mp e (show (P.facts l n 1 (fun _ => x)).onPath from fun _ => ha)
    exact b 0
  · have eq := (c.times le q).1.symm.trans (P.node_time ma')
    subst i
    have e := congrArg Facts.owns (c.data n hi 2 ![x,z] ![y,t]
      (by intro i; fin_cases i; exact p; exact q))
    exact Eq.mp e ha

theorem along {a' b' z} (h : Graph m g a b) (j : Graph m g a' b')
    (ha : edge M n a a' z) : ∃ t, edge N n b b' t ∧ Graph m g z t := by
  obtain ⟨oz,_,oa,_⟩ := P.edge_to ha
  obtain ⟨hi,x,y,p,rfl,rfl,_⟩ := c.rep j (P.own oa).1
  obtain ⟨le,_⟩ := c.node h (P.own oz).2
  have lt : n < m := Nat.le_of_succ_le_succ le
  obtain ⟨v,rfl,_,_⟩ := P.ofRep (P.own oz).1
  have aux (d : Option P.U) (f : Option Q.U)
      (de : P.target d n = a) (fe : Q.target f n = b)
      (rr : Rel (g (n+1)) (P.step d x) (Q.step f y)) :
      ∃ t, edge N n b y.val t ∧ Graph m g v.val t := by
    have eq : P.step d x = some v := by
      apply (P.step_iff _ _ _).mpr
      rwa [(c.times hi p).1,de]
    rw [eq] at rr
    cases et : Q.step f y with
    | none =>
      rw [et] at rr
      exact False.elim rr
    | some t =>
      rw [et] at rr
      have ey := (Q.step_iff _ _ _).mp et
      rw [(c.times hi p).2,fe] at ey
      exact ⟨_,ey,Or.inr ⟨n+1,lt,v,t,rr,rfl,rfl⟩⟩
  rcases h with ⟨i,_,rfl,rfl⟩ | ⟨i,li,s,t,q,rfl,rfl⟩
  · have eq := SortId.node.inj (P.ty.unique (P.nodes i) (P.own oz).2)
    subst i
    exact aux none none rfl rfl (c.path n lt x y p)
  · have eq := (c.times li q).1.symm.trans (P.node_time (P.own oz).2)
    subst i
    have ch : P.child s := by
      unfold Spine.child
      rw [(c.times li q).1]
      exact (P.own oz).2
    exact aux (some s) (some t) rfl rfl (c.side n lt s t q ch x y p)

end Compatible
end
end Transfer.Concrete.Spine

