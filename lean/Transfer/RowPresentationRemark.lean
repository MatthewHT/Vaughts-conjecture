/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationFamily

/-!
# Realizing new paths without changing any non-mark relation

One countable model with the required base suffices to realize all
paths through that base. We keep its numbering, tower, and complete
representative tables, changing only the unary ball predicates.
-/

namespace Transfer.Rows
open Concrete VaughtChallenge Recovery Sorted.Signature

namespace Coordinates

variable {M : Model} {B : Base} {A : ℕ → Type} (C : Coordinates M B A)
  {S : Tower B.parent A (⊤ : WithTop B.I)} {F : Marking S B.prec}
  (G : Marking S B.prec)

@[instance_reducible] def changeMarks (M : Model) (g : ℕ → ℕ → Prop) : Model where
  funMap := M.funMap
  RelMap := fun {_} r x => match r with
    | .inr ⟨.mark j,h⟩ => g j (x (Fin.cast h (0 : Fin 1)))
    | _ => M.RelMap r x

@[instance_reducible] def changed : Model :=
  changeMarks M (fun n z => ∃ a : A (n+1), C.a (n+1) a = z ∧ G.C (n+1) a)

def Unchanged (M N : Model) : Prop :=
  (∀ i z, mem N i z ↔ mem M i z) ∧
  ∀ s : Symbol, (∀ n, s ≠ .mark n) → ∀ x, atom N s x ↔ atom M s x

theorem unchanged : Unchanged M (C.changed G) := by
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  intro s diff x
  cases s <;> first | exact Iff.rfl | exact (diff _ rfl).elim

theorem support : signature.Typed (C.changed G) := by
  refine ⟨C.typed.present,C.typed.unique,?_⟩
  rintro n ⟨s,rfl⟩ x h j
  by_cases hm : ∃ i, s = .mark i
  · obtain ⟨i,rfl⟩ := hm
    change Fin 1 at j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨a,ha,_⟩ := (show ∃ a, C.a (i+1) a = x (0 : Fin 1) ∧ G.C (i+1) a from h)
    exact (C.ranA (i+1) _).mpr ⟨a,ha⟩
  · exact C.typed.support ⟨s,rfl⟩ x
      (((C.unchanged G).2 s (fun i e => hm ⟨i,e⟩) x).mp h) j

def newCoordinates : Coordinates (C.changed G) B A where
  typed := C.support G
  i := C.i
  x := C.x
  a := C.a
  injI := C.injI
  injX := C.injX
  injA := C.injA
  ranI := C.ranI
  ranX := C.ranX
  ranA := C.ranA
  order := C.order
  constants := C.constants
  tree := C.tree

theorem change_valid (h : C.Interprets S F) :
    (C.newCoordinates G).Interprets S G := by
  refine ⟨h.projections,?_,h.metric,?_⟩
  · rintro (_|n)
    · exact h.labels 0
    · exact h.labels (n+1)
  · rintro (_|n) a
    · exact iff_of_true (C.ma 0 a) (root_marked G B.finite a)
    · change (∃ x, C.a (n+1) x = C.a (n+1) a ∧ G.C (n+1) x) ↔ G.C (n+1) a
      exact ⟨fun ⟨x,eq,k⟩ => C.injA _ eq ▸ k,fun k => ⟨a,rfl,k⟩⟩

set_option maxHeartbeats 1200000 in
theorem remain {K : Menu} (h : K.Remaining M) : K.Remaining (C.changed G) := by
  obtain ⟨l,e⟩ := h
  refine ⟨fun i => ⟨?_,?_,?_⟩,?_⟩
  · exact (l i).1
  · exact (l i).2.1
  · exact (l i).2.2
  · exact e

variable {K : Menu} {N : NatModel K.theory} (C' : Coordinates N.val B A)

theorem still_model (h : C'.Interprets S F) :
    FO.sat (C'.changed G) K.theory := by
  obtain ⟨_,⟨sk,_,l⟩,ext⟩ := (K.models_iff N.val).mp N.property
  have r := C'.remain G (K := K) ⟨l,ext⟩
  exact (K.models_iff _).mpr
    ⟨C'.support G,⟨sk,(C'.change_valid G h).valid,r.1⟩,r.2⟩

theorem realize_path (h : C'.Interprets S F) (co : Cofinal ⊤ B.prec)
    {u} (hu : Path B.parent u) :
    ∃ (G : Marking S B.prec) (W : Readout.Input K.theory),
      W.val.val = C'.changed G ∧ Unchanged N.val W.val.val ∧
      (Clean W.val ↔ Clean N) ∧ ∀ n, Readout.row.path W n = C'.x n (u n) := by
  obtain ⟨G,a,w⟩ := mark_path B.finite B.mono S u hu
  let E : Expansion B := ⟨A,fun n => (C'.injA n).countable,S,G⟩
  have reads : E.row.Reads u := fun n =>
    ⟨a n,fun k => (E.at_level n k _).mpr (w.2.2.1 n k),w.2.1 n⟩
  let W : NatModel K.theory := ⟨C'.changed G,C'.still_model G h⟩
  let p := Readout.ofCoordinates (M := W) (E := E)
    (C'.newCoordinates G) (C'.change_valid G h)
  have ok : W ∈ Readout.row.good K.theory := p.good_iff.mpr
    ⟨co,fun n => by obtain ⟨x,hx,_⟩ := reads n; exact ⟨x,hx⟩⟩
  exact ⟨G,⟨W,ok⟩,rfl,C'.unchanged G,Iff.rfl,p.path_eq ok reads⟩

end Coordinates
end Transfer.Rows

#print axioms Transfer.Rows.Coordinates.realize_path


namespace Transfer.Concrete.Menu
open VaughtChallenge Rows Recovery Sorted.Signature

/-- A cofinal model realizes all paths by varying just the marked sets.
All labels in the conclusion are the original natural-number names. -/
theorem mark_path (K : Menu) (M : NatModel K.theory)
    (co : Cofinal ⊤ (K.sortedBase M).prec)
    {u} (hu : Path (K.sortedBase M).parent u) :
    ∃ N : Readout.Input K.theory, Coordinates.Unchanged M.val N.val.val ∧
      (Clean N.val ↔ Clean M) ∧
      ∀ n, Readout.row.path N n = (u n : Skeleton.Level M.val n).val := by
  obtain ⟨_,N,_,same,clean,path⟩ := Coordinates.realize_path
    (N := M) (Skeleton.coordinates (K.parts M).1 (K.parts M).2.1)
    (Skeleton.reads (K.parts M).1 (K.parts M).2.1 (K.parts M).2.2) co hu
  exact ⟨N,same,clean,path⟩

end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.mark_path

