/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelLists

/-!
# Countable codes for the residual finite cases

A finite nonempty semilattice has a largest vertex and the finite
diagram there records the entire structure. With infinitely many
vertices but finitely many labels, one vertex already carries all of
the labels. Its table suffices for comparison of the two label limits.
We keep these two cases separate and reserve a third code for the empty
vertex quotient.
-/

namespace Transfer.DiagramTypes.Principal

open Normal Function
open scoped Classical
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {V W : Type} [SemilatticeSup V] [SemilatticeSup W]
    (P : Principal c V) (Q : Principal c W)

/-- A map of labelled diagrams. The two tables are required on every
tuple, including the empty tuple. -/
structure Iso where
  vertex : V ≃ W
  label : P.Y ≃ Q.Y
  order : ∀ u v, u ≤ v ↔ vertex u ≤ vertex v
  names : ∀ v, (P.names v).map label = Q.names (vertex v)
  base : Preserves P.M Q.M label
  extra : Preserves P.E Q.E label

/-- One finite table represents the label limit when the latter is finite. -/
structure AllLabels (d : Entry c) where
  label : Fin d.val.m ≃ P.Y
  atoms : d.val.atoms = (pull P.M label,pull P.E label)

/-- A largest vertex also sees every vertex. -/
structure AllVertices (d : Entry c) extends P.AllLabels d where
  vertex : Fin d.val.n ≃ V
  order : ∀ i j, d.val.r i j ↔ vertex i ≤ vertex j
  lists : ∀ i, (d.val.l i).map label = P.names (vertex i)

variable {P Q} {d : Entry c}

private theorem identified {A B I : Type} {S : ℕ → Type v}
    {M : Table S A} {N : Table S B} {e : I ≃ A} {f : I ≃ B}
    (h : pull M e = pull N f) : Preserves M N (e.symm.trans f) := by
  intro n r x
  have k := congrFun (congrFun (congrFun h n) r) (e.symm ∘ x)
  exact iff_of_eq (by simpa only [pull,comp_def,Equiv.apply_symm_apply,Equiv.trans_apply] using k)

theorem AllLabels.base (p : P.AllLabels d) (q : Q.AllLabels d) :
    Preserves P.M Q.M (p.label.symm.trans q.label) :=
  identified (congrArg Prod.fst (p.atoms.symm.trans q.atoms))

theorem AllLabels.extra (p : P.AllLabels d) (q : Q.AllLabels d) :
    Preserves P.E Q.E (p.label.symm.trans q.label) :=
  identified (congrArg Prod.snd (p.atoms.symm.trans q.atoms))

def AllVertices.iso (p : P.AllVertices d) (q : Q.AllVertices d) : P.Iso Q where
  vertex := p.vertex.symm.trans q.vertex
  label := p.label.symm.trans q.label
  order u v := by
    obtain ⟨i,rfl⟩ := p.vertex.surjective u
    obtain ⟨j,rfl⟩ := p.vertex.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (p.order i j).symm.trans (q.order i j)
  names v := by
    obtain ⟨i,rfl⟩ := p.vertex.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,← p.lists,← q.lists,List.map_map,
      comp_def]
  base := p.toAllLabels.base q.toAllLabels
  extra := p.toAllLabels.extra q.toAllLabels

variable (P)

theorem labels_at (v : V) (h : ∀ y, y ∈ P.names v) : Nonempty (P.AllLabels (P.d v)) := by
  have onto : Surjective (P.put v) := fun y => (P.in_names v y).mp (h y)
  exact ⟨⟨Equiv.ofBijective _ ⟨(P.put v).injective,onto⟩,P.atoms v⟩⟩

theorem vertices_at (v : V) (h : ∀ u, u ≤ v) : Nonempty (P.AllVertices (P.d v)) := by
  have onto : Surjective (P.vertex v) := fun u => (P.vertices v u).mp (h u)
  have all : Surjective (P.put v) := by
    intro y
    obtain ⟨u,hu⟩ := P.covered y
    exact (P.in_names v y).mp (P.mono (h u) y hu)
  exact ⟨⟨⟨Equiv.ofBijective _ ⟨(P.put v).injective,all⟩,P.atoms v⟩,
    Equiv.ofBijective _ ⟨(P.vertex v).injective,onto⟩,P.order v,P.lists v⟩⟩

abbrev Code (c : Codes σ) := Option (Bool × Entry c)

def Coded : Code c → Prop
  | none => IsEmpty V
  | some (false,d) => Nonempty (P.AllVertices d)
  | some (true,d) => Infinite V ∧ Nonempty (P.AllLabels d)

theorem exists_code (h : ¬ (Infinite V ∧ Infinite P.Y)) :
    ∃ z, P.Coded z := by
  cases isEmpty_or_nonempty V with
  | inl he => exact ⟨none,he⟩
  | inr hn =>
    cases finite_or_infinite V with
    | inl hf =>
      obtain ⟨v,hv⟩ := (Set.finite_univ (α := V)).bddAbove
      exact ⟨some (false,P.d v),P.vertices_at v (fun u => hv (Set.mem_univ u))⟩
    | inr hi =>
      have hy : Finite P.Y := by
        cases finite_or_infinite P.Y with
        | inl hs => exact hs
        | inr hs => exact (h ⟨hi,hs⟩).elim
      obtain ⟨v,hv⟩ := cover_finite P.system.labels_mono P.system.covered (Set.finite_univ (α := P.Y))
      exact ⟨some (true,P.d v),hi,P.labels_at v
        (fun y => (P.in_names v y).mpr (hv (Set.mem_univ y)))⟩

/-- The alternative requiring only an isomorphism of the label limits
applies when both diagrams have infinitely many vertices. -/
def Related (P : Principal c V) (Q : Principal c W) : Prop :=
  (IsEmpty V ∧ IsEmpty W) ∨ Nonempty (P.Iso Q) ∨
    (Infinite V ∧ Infinite W ∧ ∃ e : P.Y ≃ Q.Y, Preserves P.M Q.M e)

variable {P}

theorem related_of_code {z : Code c} (p : P.Coded z) (q : Q.Coded z) : P.Related Q := by
  rcases z with _|⟨(_|_),d⟩
  · exact .inl ⟨p,q⟩
  · obtain ⟨a⟩ := p
    obtain ⟨b⟩ := q
    exact .inr (.inl ⟨a.iso b⟩)
  · obtain ⟨h,⟨a⟩⟩ := p
    obtain ⟨k,⟨b⟩⟩ := q
    exact .inr (.inr ⟨h,k,_,a.base b⟩)

end
end Transfer.DiagramTypes.Principal

#print axioms Transfer.DiagramTypes.Principal.exists_code
#print axioms Transfer.DiagramTypes.Principal.related_of_code
