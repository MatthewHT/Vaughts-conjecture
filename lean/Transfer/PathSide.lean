/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseDescription
import Transfer.PathData

/-!
# Coordinates relative to a distinguished path

The path itself stays fixed when a partial map is extended. The
remaining items are the other nodes and *all* representatives, including
those over the path. Index n corresponds to positive level n+1.
-/
namespace Transfer.Concrete
open Finset
open scoped Classical
noncomputable section

structure Spine (K : Menu) (M : Model) extends LocalModel K M where
  path : ℕ → ℕ
  nodes : ∀ n, mem M (.node n) (path n)
  steps : ∀ n, parent M n (path (n+1)) (path n)

namespace Spine
variable {K : Menu} {M : Model} (P : Spine K M)

def Side (n a : ℕ) :=
  (mem M (.node (n+1)) a ∧ a ≠ P.path (n+1)) ∨ mem M (.rep n) a

abbrev U := {a : ℕ // ∃ n, P.Side n a}

def time (x : P.U) := x.property.choose

theorem side (x : P.U) : P.Side (P.time x) x.val := x.property.choose_spec

def child (x : P.U) := mem M (.node (P.time x+1)) x.val

theorem time_eq {x : P.U} {n} (e : P.Side n x.val) : P.time x = n := by
  rcases P.side x with ⟨a,_⟩ | a <;> rcases e with ⟨b,_⟩ | b
  · exact Nat.succ.inj (SortId.node.inj (P.ty.unique a b))
  · exact nomatch (show SortId.node _ = .rep _ from P.ty.unique a b)
  · exact nomatch (show SortId.rep _ = .node _ from P.ty.unique a b)
  · exact SortId.rep.inj (P.ty.unique a b)

theorem split (x : P.U) :
    (P.child x ∧ x.val ≠ P.path (P.time x+1)) ∨ (¬P.child x ∧ mem M (.rep (P.time x)) x.val) := by
  rcases P.side x with a | a
  · exact Or.inl a
  exact Or.inr ⟨(fun b => nomatch (show SortId.node _ = .rep _ from P.ty.unique b a)),a⟩

theorem off (x : P.U) (n : ℕ) : x.val ≠ P.path n := by
  intro e
  have hn : mem M (.node n) x.val := e ▸ P.nodes n
  rcases P.side x with ⟨a,b⟩ | a
  · have eq := SortId.node.inj (P.ty.unique hn a)
    exact b (eq ▸ e)
  exact nomatch (show SortId.rep _ = .node _ from P.ty.unique a hn)

theorem ofNode {n a : ℕ} (m : mem M (.node (n+1)) a) (off : a ≠ P.path (n+1)) :
    ∃ x : P.U, x.val = a ∧ P.time x = n ∧ P.child x := by
  have e : P.Side n a := Or.inl ⟨m,off⟩
  let x : P.U := ⟨a,n,e⟩
  have eq := P.time_eq (x := x) e
  exact ⟨x,rfl,eq,by unfold child; rw [eq]; exact m⟩

theorem ofRep {n a : ℕ} (m : mem M (.rep n) a) :
    ∃ x : P.U, x.val = a ∧ P.time x = n ∧ ¬P.child x := by
  have e : P.Side n a := Or.inr m
  let x : P.U := ⟨a,n,e⟩
  have eq := P.time_eq (x := x) e
  exact ⟨x,rfl,eq,fun h => nomatch (show SortId.node _ = .rep _ from P.ty.unique h m)⟩

def lookup {α : Type} (p : α → Prop) : Option α :=
  if h : ∃ x, p x then some h.choose else none

theorem lookup_eq {α : Type} (p : α → Prop) (u : ∀ x y, p x → p y → x = y) (a) :
    lookup p = some a ↔ p a := by
  unfold lookup
  split
  · rename_i e
    exact ⟨fun eq => (Option.some.inj eq) ▸ e.choose_spec,
      fun ha => congrArg some (u _ _ e.choose_spec ha)⟩
  · rename_i e
    exact iff_of_false (by simp) (fun h => e ⟨a,h⟩)

def pred (x : P.U) : Option P.U :=
  lookup fun y => parent M (P.time x) x.val y.val

theorem pred_iff (x y : P.U) :
    P.pred x = some y ↔ parent M (P.time x) x.val y.val :=
  lookup_eq _ (fun _ _ a b => Subtype.ext ((P.tree _).2.1 _ _ _ a b)) _

def target (c : Option P.U) (n : ℕ) : ℕ := c.elim (P.path (n+2)) Subtype.val

def step (c : Option P.U) (x : P.U) : Option P.U :=
  lookup fun y => edge M (P.time x) (P.target c (P.time x)) x.val y.val

theorem step_iff (c : Option P.U) (x y : P.U) :
    P.step c x = some y ↔ edge M (P.time x) (P.target c (P.time x)) x.val y.val :=
  lookup_eq _ (fun _ _ a b => Subtype.ext ((P.tree _).2.2.2.2.2.1 _ _ _ _ a b)) _

def Contains (A : P.U → Prop) (a : ℕ) := ∃ x, A x ∧ x.val = a

def Closed (n : ℕ) (A : P.U → Prop) :=
  Set.Finite {x | A x} ∧ (∀ x, A x → P.time x = n) ∧
  (∀ x, A x → ∀ u, owner M n x.val u → u = P.path (n+1) ∨ P.Contains A u) ∧
  ∀ u {k} (y : Fin k → ℕ), Items M n u y →
    (∀ i, P.Contains A (y i)) →
    (∀ a, P.Contains A a → owner M n a u → ∃ i, y i = a) →
    Strong M n (K.N n) u y

/-- A bounded, closed selection with the designated path included. -/
def Cut (m : ℕ) (F : ℕ → P.U → Prop) :=
  (∀ n, n ≤ m → P.Closed n (F n)) ∧
  ∀ n, n < m →
    (∀ z, F (n+1) z → ∀ x, P.pred z = some x → F n x) ∧
    (∀ c, (c = none ∨ ∃ z, F (n+1) z ∧ P.child z ∧ c = some z) →
      ∀ x, F n x → ∀ y, P.step c x = some y → F (n+1) y)

def restrict (A : Finset ℕ) (n : ℕ) (x : P.U) := P.time x = n ∧ x.val ∈ A

theorem rep_time {x : P.U} {n} (e : mem M (.rep n) x.val) : P.time x = n :=
  P.time_eq (Or.inr e)

theorem node_time {x : P.U} {n} (e : mem M (.node (n+1)) x.val) : P.time x = n :=
  P.time_eq (Or.inl ⟨e,P.off x _⟩)

theorem closed_empty (n) : P.Closed n (fun _ => False) := by
  refine ⟨by simp,fun _ e => e.elim,fun _ e => e.elim,?_⟩
  intro u k y hy he _
  apply ((P.col n u).strong hy).mpr
  have eq : univ.image y = ∅ := by
    ext a
    simp only [full_image,notMem_empty,iff_false]
    rintro ⟨i,_⟩
    obtain ⟨_,e,_⟩ := he i
    exact e
  rw [eq]
  unfold Predimension.Amalgam.Strong
  rw [show (∅ : Finset ℕ).subtype (Owned M n u) = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ h => notMem_empty _ (mem_subtype.mp h)]
  exact (P.col n u).D.empty_strong

theorem finite {n A} (h : P.Closed n A) : ∃ l : List P.U, ∀ x, A x → x ∈ l :=
  ⟨h.1.toFinset.toList,fun _ hx => mem_toList.mpr (h.1.mem_toFinset.mpr hx)⟩

theorem restricted_finite (A : Finset ℕ) (n) :
    Set.Finite {x | P.restrict A n x} := by
  apply Set.Finite.subset (A.finite_toSet.preimage
    (show Set.InjOn (fun x : P.U => x.val) _ from Subtype.val_injective.injOn))
  exact fun _ h => h.2

theorem parent_unassigned {x : P.U} {n v} (p : parent M n x.val v)
    (e : v = P.path n) : P.pred x = none := by
  have m : mem M (.node (n+1)) x.val :=
    P.ty.support (n := 2) ⟨.parent n,rfl⟩ ![x.val,v] p 0
  cases hx : P.pred x with
  | none => rfl
  | some y =>
    have hy := (P.pred_iff x y).mp hx
    rw [P.node_time m] at hy
    exact False.elim (P.off y n (((P.tree n).2.1 _ _ _ hy p).trans e))

theorem parent_selected {x y : P.U} {n} (p : parent M n x.val y.val) :
    P.pred x = some y := by
  have m : mem M (.node (n+1)) x.val :=
    P.ty.support (n := 2) ⟨.parent n,rfl⟩ ![x.val,y.val] p 0
  apply (P.pred_iff x y).mpr
  rwa [P.node_time m]

theorem step_time {c : Option P.U} {x y : P.U} (e : P.step c x = some y) :
    P.time y = P.time x + 1 :=
  P.rep_time (P.own (P.edge_to ((P.step_iff _ _ _).mp e)).1).1

end Spine
end
end Transfer.Concrete
#print axioms Transfer.Concrete.Spine.closed_empty

