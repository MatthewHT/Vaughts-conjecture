/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeAmalgam
import Transfer.TreeAmalgam

/-!
# Decorating the tree amalgam

The two boards use the same ambient names for the intersection. Each
fibre may be countably infinite and only the common fibre has to be
finite. The table of a merged node is computed by renaming auxiliary
symbols independently at that node. No edge needs to map these symbols.
-/

namespace Transfer.Tree
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

universe u

variable {U V I : Type} {K : ℕ → Type u} {F : Frame U I}
  {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {B : Board U V K} {S : Bool → Board U V K} {d : Bool → Table U V I}

/-- Actual numerical nodes and their decorated block predicates. -/
structure Numeric (F : Frame U I) (N : ℕ → ℕ) (J : ℕ → Diagrams V K)
    (B : Board U V K) where
  D : ∀ v, Node (Subtype (B.point v)) (N (F.level v))
  valid : ∀ v, Decorated (J (F.level v)) (D v) (B.block v) (B.code v)
  closure : ∀ v X, B.In v X → B.close v X = Closure.close (D v) X

/-- The tree and edge requirements, without the local node tests. -/
structure Edges (B : Board U V K) (F : Frame U I) : Prop where
  support : ∀ {v x}, B.point v x → B.node v
  parent : ∀ {v}, B.Edge F v → B.node (F.parent v)
  next : ∀ {v x y}, B.Edge F v → B.point (F.parent v) x →
    B.edge v x = some y → B.point v y
  map : ∀ {v W}, B.Edge F v → B.block (F.parent v) W → B.Transports F v W

theorem Numeric.board_valid (P : Numeric F N J B) (e : Edges B F) : B.Valid F where
  support := e.support
  parent := e.parent
  next := e.next
  map := e.map
  internal {_ _} h := (P.valid _).internal _ h
  nonempty {_ _} h := (P.valid _).nonempty _ h
  empty v := (P.closure v ∅ (fun x hx => (notMem_empty x hx).elim)).trans (Closure.empty _)
  inside {v X Y} hy sub := by
    have h := (P.valid v).rules
    rw [P.closure v X ((h.internal Y hy).mono sub)]
    exact h.inside hy sub
  closed {v X} hx := by
    rw [P.closure v X hx]
    exact Closure.within _ _

/-- Agreement on a common strong induced part. -/
structure Common (P : ∀ a, Numeric F N J (S a)) where
  A : U → Finset V
  common : ∀ v x, x ∈ A v ↔ (S true).point v x ∧ (S false).point v x
  strong : ∀ a v, Strong ((P a).D v) (A v)
  tables : ∀ v X, X ⊆ A v →
    ((P true).D v).d (X.subtype ((S true).point v)) =
      ((P false).D v).d (X.subtype ((S false).point v))
  blocks : ∀ v X, X ⊆ A v → ((S true).block v X ↔ (S false).block v X)

namespace Common
variable {P : ∀ a, Numeric F N J (S a)} (H : Common P)
include H

/-- A nonempty slice of a block across the two sides is a subblock.
This is the condition needed on edges present on only one side. -/
theorem cut (a b : Bool) (v) (W) (h : (S a).block v W)
    (ne : (W.filter ((S b).point v)).Nonempty) :
    (S b).block v (W.filter ((S b).point v)) := by
  by_cases e : a = b
  · subst b
    rw [filter_eq_self.mpr ((P a).valid v |>.internal W h)]
    exact h
  cases a <;> cases b
  · exact (e rfl).elim
  · exact ((P false).valid v).rules.cross
      (fun x => (H.common v x).trans and_comm) (H.strong false v)
      (fun X hx => (H.blocks v X hx).symm) h ne
  · exact ((P true).valid v).rules.cross
      (H.common v) (H.strong true v) (H.blocks v) h ne
  · exact (e rfl).elim

theorem compatible
    (finite : {v | (S true).node v ∧ (S false).node v}.Finite)
    (maps : ∀ a b v x, (S a).Edge F v → (S b).Edge F v →
      (S a).point (F.parent v) x → (S b).point (F.parent v) x →
      (S a).edge v x = (S b).edge v x)
    (codes : ∀ a b v n (x : Fin (n+1) → V), (∀ j, (S a).point v (x j)) →
      (∀ j, (S b).point v (x j)) → (S a).code v n x = (S b).code v n x)
    (deadlines : ∀ a b v T, (S a).Pending v T → (S b).Pending v T → d a v T = d b v T) :
    Compatible F S d := ⟨finite,H.cut,maps,codes,deadlines⟩

omit H in
theorem bool_or (p : Bool → Prop) : (∃ a, p a) ↔ p true ∨ p false := by
  constructor
  · rintro ⟨a,h⟩
    cases a
    · exact Or.inr h
    · exact Or.inl h
  · exact fun h => h.elim (fun q => ⟨true,q⟩) (fun q => ⟨false,q⟩)

def united (S : Bool → Board U V K) (v : U) (x : V) := ∃ a, (S a).point v x

/-- Form all numerical amalgams. This does not require any choice of
new edge map, new block or new diagram. -/
theorem fibres [Countable V] (v : U) :
    ∃ D : Node (Subtype (united S v)) (N (F.level v)),
      ∀ a, Extension ((P a).D v) D := by
  obtain ⟨D,hL,hR⟩ := Predimension.Amalgam.amalgamate
    (P := united S v) ((P true).D v) ((P false).D v)
    (fun x => bool_or (fun a => (S a).point v x)) (H.common v) (H.strong true v)
    (H.strong false v) (H.tables v)
  exact ⟨D,fun a => by cases a; exact hR; exact hL⟩

/-- Supply the closure parameter of the map and deadline construction,
and show that its union board has precisely the required numerical data. -/
theorem numerical [Countable V] (g : Compatible F S d) :
    ∃ (M : Merge S) (Q : Numeric F N J (M.board F)),
      ∀ a v, Extension ((P a).D v) (Q.D v) := by
  choose D ext using H.fibres
  let M : Merge S :=
    { close := fun v => Closure.close (D v)
      onSide := fun a v T ht => ((ext v a).closure ht).trans ((P a).closure v T ht).symm
      onUnion := fun v T _ => Closure.within (D v) T }
  have dec (v) : Decorated (J (F.level v)) (D v) ((M.board F).block v)
      ((M.board F).code v) := by
    apply ((P true).valid v).merge ((P false).valid v) (ext v true) (ext v false)
    · exact fun X => bool_or (fun a => (S a).block v X)
    · exact fun _ _ hx => M.on_code g hx
    · exact fun _ _ hx => M.on_code g hx
  exact ⟨M,⟨D,dec,fun _ _ _ => rfl⟩,fun a v => ext v a⟩

end Common

/-- All finite diagrams and forward decisions on the old side are fixed,
including absences on included edges. The codomain may be infinite. -/
structure StrongCopy {B R : Board U V K} (P : Numeric F N J B)
    (Q : Numeric F N J R) (old new : Table U V I) : Prop where
  nodes : ∀ v, B.node v → R.node v
  points : ∀ v x, B.point v x → R.point v x
  numeric : ∀ v, Extension (P.D v) (Q.D v)
  blocks : ∀ v X, B.In v X → (R.block v X ↔ B.block v X)
  closure : ∀ v X, B.In v X → R.close v X = B.close v X
  codes : ∀ v n (x : Fin (n+1) → V), (∀ i, B.point v (x i)) → R.code v n x = B.code v n x
  transport : ∀ v x, B.Edge F v → B.point (F.parent v) x → R.edge v x = B.edge v x
  plus : ∀ v X, B.Edge F v → B.In (F.parent v) X → R.plus v X = B.plus v X
  pending : ∀ v X, B.In v X → (R.Pending v X ↔ B.Pending v X)
  deadlines : ∀ v X, B.Pending v X → new v X = old v X

namespace Common
variable {P : ∀ a, Numeric F N J (S a)} (H : Common P)
include H

theorem merge_blocks {M : Merge S} (a : Bool) (v : U) (X : Finset V)
    (h : (S a).In v X) : (M.board F).block v X ↔ (S a).block v X := by
  change (∃ b, (S b).block v X) ↔ _
  rw [bool_or]
  cases a
  · exact or_comm.trans (Decorated.restrict_iff ((P true).valid v)
      (fun x => (H.common v x).trans and_comm) (fun Y hy => (H.blocks v Y hy).symm) h)
  · exact Decorated.restrict_iff ((P false).valid v) (H.common v) (H.blocks v) h

variable [LinearOrder I]

/-- Amalgamation of actual countable fibres with decorations, tree
transports and deadlines over the prescribed finite common part. -/
theorem amalgamate [Countable V] (g : Compatible F S d)
    (maps : ∀ a, Edges (S a) F) (legal : ∀ a, (S a).Legal F (d a))
    (up : ∀ t : I, ∃ s, t < s) :
    ∃ (M : Merge S) (Q : Numeric F N J (M.board F)) (f : Table U V I),
      (M.board F).Valid F ∧ (M.board F).Legal F f ∧
        ∀ a, StrongCopy (P a) Q (d a) f := by
  obtain ⟨M,Q,ext⟩ := H.numerical g
  have ok := fun a => (P a).board_valid (maps a)
  obtain ⟨f,hf,keep⟩ := M.assignment g ok legal up
  refine ⟨M,Q,f,M.valid g ok,hf,?_⟩
  intro a
  exact ⟨fun _ h => ⟨a,h⟩,fun _ _ h => ⟨a,h⟩,ext a,
    H.merge_blocks (M := M) a,M.onSide a,
    fun _ _ _ h => M.on_code g h,fun _ _ he hx => M.on_edge g he hx,
    fun _ _ he h => M.plus_side g ok he h,
    fun _ _ h => M.pending_iff g h,keep a⟩

end Common

/-- Two embeddings have already been renamed so that exactly the common
part is shared. Finiteness is required only on this part. -/
structure Span {A : Board U V K} (P₀ : Numeric F N J A)
    (P : ∀ a, Numeric F N J (S a)) (d₀ : Table U V I) (d : Bool → Table U V I) : Prop where
  copy : ∀ a, StrongCopy P₀ (P a) d₀ (d a)
  nodes : ∀ v, A.node v ↔ (S true).node v ∧ (S false).node v
  points : ∀ v x, A.point v x ↔ (S true).point v x ∧ (S false).point v x
  finite : {v | A.node v}.Finite
  fibres : ∀ v, {x | A.point v x}.Finite

namespace Span
variable {A : Board U V K} {P₀ : Numeric F N J A}
  {P : ∀ a, Numeric F N J (S a)} {d₀ : Table U V I}
  (h : Span P₀ P d₀ d)
include h

theorem in_both {v X} (hL : (S true).In v X) (hR : (S false).In v X) :
    A.In v X :=
  fun x hx => (h.points v x).mpr ⟨hL x hx,hR x hx⟩

def common : Common P where
  A v := (h.fibres v).toFinset
  common v x := (h.fibres v).mem_toFinset.trans (h.points v x)
  strong a v := by
    let X := (h.fibres v).toFinset
    have inside : Within (A.point v) X := fun x hx => (h.fibres v).mem_toFinset.mp hx
    apply ((h.copy a).numeric v).strong_iff_within inside |>.mpr
    intro Y sub ne
    exact (ne (Subset.antisymm sub (fun x _ => mem_subtype.mpr
      ((h.fibres v).mem_toFinset.mpr x.property)))).elim
  tables v X hx := by
    have inside : Within (A.point v) X :=
      fun x hX => (h.fibres v).mem_toFinset.mp (hx hX)
    exact (((h.copy true).numeric v).table X inside).trans
      (((h.copy false).numeric v).table X inside).symm
  blocks v X hx := by
    have inside : A.In v X := fun x hX => (h.fibres v).mem_toFinset.mp (hx hX)
    exact ((h.copy true).blocks _ X inside).trans ((h.copy false).blocks _ X inside).symm

omit h in
private theorem two {p : Bool → Prop} {a b : Bool} (ne : a ≠ b) (u : p a) (v : p b) :
    p true ∧ p false := by
  cases a <;> cases b
  · exact (ne rfl).elim
  · exact ⟨v,u⟩
  · exact ⟨u,v⟩
  · exact (ne rfl).elim

theorem compatible : Compatible F S d := by
  apply h.common.compatible
  · exact h.finite.subset (fun v hv => (h.nodes v).mpr hv)
  · intro a b v x ea eb xa xb
    by_cases e : a = b
    · subst b; rfl
    have edge : A.Edge F v :=
      ⟨(h.nodes v).mpr (two (p := fun c => (S c).node v) e ea.1 eb.1),ea.2⟩
    have point := (h.points _ x).mpr
      (two (p := fun c => (S c).point (F.parent v) x) e xa xb)
    exact ((h.copy a).transport v x edge point).trans
      ((h.copy b).transport v x edge point).symm
  · intro a b v n x xa xb
    by_cases e : a = b
    · subst b; rfl
    have points (j) := (h.points v (x j)).mpr
      (two (p := fun c => (S c).point v (x j)) e (xa j) (xb j))
    exact ((h.copy a).codes v n x points).trans ((h.copy b).codes v n x points).symm
  · intro a b v T ha hb
    by_cases e : a = b
    · subst b; rfl
    have inside : A.In v T := fun x hx => (h.points v x).mpr
      (two (p := fun c => (S c).point v x) e (ha.1 x hx) (hb.1 x hx))
    have pend := ((h.copy a).pending v T inside).mp ha
    exact ((h.copy a).deadlines v T pend).trans ((h.copy b).deadlines v T pend).symm

/-- The tree amalgamation lemma for two named sides. All hypotheses of
compatibility used by the local calculations follow from the two strong
embeddings and the identities of the intersections. -/
theorem amalgamate [Countable V] [LinearOrder I]
    (maps : ∀ a, Edges (S a) F) (legal : ∀ a, (S a).Legal F (d a))
    (up : ∀ t : I, ∃ s, t < s) :
    ∃ (M : Merge S) (Q : Numeric F N J (M.board F)) (f : Table U V I),
      (M.board F).Valid F ∧ (M.board F).Legal F f ∧
        ∀ a, StrongCopy (P a) Q (d a) f :=
  h.common.amalgamate h.compatible maps legal up

end Span
end
end Transfer.Tree

#print axioms Transfer.Tree.Common.numerical
#print axioms Transfer.Tree.Span.amalgamate

