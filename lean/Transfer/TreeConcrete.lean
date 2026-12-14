/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeAgreement
import Transfer.TreeNormalized

/-!
# A registry for the enumerated admissible diagrams

A diagram is admitted at a placement precisely when there is a local
model witnessing it, together with a relabelling of its finitely many
coordinates. There is no extension hypothesis in this definition.
Independence of the chosen witness permits two nested copies to be
read in the same local model. Their numerical tables, closures, and
decisions on old edges therefore agree.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open Normal (Formula Codes)
open DiagramTypes
open _root_.Transfer.Tree
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {U V I : Type} [LinearOrder I] (F : Frame U I) (base : TupleCode V Colour)
  {D : Description} {z : Fin D.p → I} {y : D.Slots → Name U V}

abbrev Space := Configuration F C.menu.scale (C.menu.treeDiagrams V) Prod.snd

def realize (s : Sample F C.menu D z y) : Space C F (V := V) :=
  ⟨s.board base,s.time,s.numeric base C.laws,s.valid base C.laws,
    C.tree_geometry (s.numeric base C.laws),s.legal base C.laws⟩

theorem uses (s : Sample F C.menu D z y) (w : Name U V) :
    (realize C F base s).uses w ↔ ∃ i, y i = w := by
  cases w with
  | inl v => exact s.placement.used (.inl v)
  | inr a => rcases a with ⟨v,x⟩; exact s.placement.used (.inr (v,x))

theorem small (s : Sample F C.menu D z y) : (realize C F base s).Small := by
  apply (Set.finite_range y).subset
  exact fun w => (uses C F base s w).mp

theorem follows (s : Sample F C.menu D z y) : Follows (realize C F base s) base :=
  ⟨fun _ _ h => (s.placement.point_node h).2,fun _ _ _ => s.background base C.laws⟩

theorem reads (s t : Sample F C.menu D z y) :
    (t.diagram base).Agrees (realize C F base s) := by
  constructor
  · intro v X h
    change (s.fibre v).d (X.subtype (hasPoint y v)) = _
    rw [s.same_fibre t]
    exact t.count h
  · intro v X h
    change Amalgam.Closure.close (s.fibre v) X = _
    rw [s.same_fibre t]
    exact t.unwrap h
  · intro v X h
    exact (s.same_mark t base C.laws).trans (and_iff_right h)
  · intro v n x h
    exact s.same_code t base C.laws x h
  · intro v x e h
    exact s.same_edge t base e h
  · intro v X h
    exact s.same_deadline t base C.laws h

def encode (D : Description) (z : Fin D.p → I) (y : D.Slots → Name U V) :
    Option (Space C F (V := V)) :=
  if h : Nonempty (Sample F C.menu D z y) then
    some (realize C F base (Classical.choice h)) else none

theorem sample_of {Q} (e : encode C F base D z y = some Q) :
    ∃ s : Sample F C.menu D z y, Q = realize C F base s := by
  unfold encode at e
  split at e
  · exact ⟨_,(Option.some.inj e).symm⟩
  · contradiction

def registry : Registry F C.menu.scale (C.menu.treeDiagrams V) Prod.snd where
  order := OrderedAt F
  code := encode C F base
  small D z y Q e := by
    obtain ⟨s,rfl⟩ := sample_of C F base e
    exact small C F base s

def records (M : Model) (u : ℕ → I) (f : ℕ → Name U V) (g : Name U V → ℕ) :
    LocalTables U V I Colour :=
  if a : C.menu.Scene M then raw F a u f g base
  else ⟨fun _ _ => 0,fun _ _ => ∅,fun _ _ => False,fun _ => base,fun _ _ => none,
    fun _ _ => F.t 0⟩

def uniform : (registry C F base).Uniform C.menu where
  address D t x Q e := by
    obtain ⟨s,rfl⟩ := sample_of C F base e
    exact s.placed
  order D t x Q e := by
    obtain ⟨s,rfl⟩ := sample_of C F base e
    exact s.order
  names D t x Q e := by
    obtain ⟨s,rfl⟩ := sample_of C F base e
    exact uses C F base s
  tables := records C F base
  represents M ty loc D t x h u f g order placed inv := by
    let a : C.menu.Scene M := loc.scene ty
    let s : Sample F C.menu D (u ∘ t) (f ∘ x) :=
      ⟨M,a,t,x,h,placed,order,u,f,g,fun _ => rfl,fun _ => rfl,inv⟩
    have e : Nonempty (Sample F C.menu D (u ∘ t) (f ∘ x)) := ⟨s⟩
    refine ⟨realize C F base (Classical.choice e),?_,?_⟩
    · change encode C F base _ _ _ = _
      rw [encode,dite_eq_left e]
    · rw [records,dite_eq_left a]
      exact reads C F base (Classical.choice e) s

theorem tables : (registry C F base).Tables C.menu :=
  (uniform C F base).finite_tables

theorem responses (q : (registry C F base).Index C.menu) (Q)
    (h : ((registry C F base).job C.menu q).response Q) : Follows Q base := by
  obtain ⟨y,e,_⟩ := h
  obtain ⟨s,rfl⟩ := sample_of C F base e
  exact follows C F base s

end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.tables
#print axioms Transfer.Tree.Relabel.responses

