/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationRead
import Transfer.RowPresentationCompare
import Transfer.ExtensionTheory
import Transfer.ModelBorel

/-!
# The family on the actual countable models of the sorted theory

We use the canonical coordinates of each input model. No uniform choice
of an isomorphic copy of its base or of its row is involved. For the
reverse direction the representatives can have arbitrary carriers.
The selected path is read back at the newly assigned natural numbers.
-/

namespace Transfer.Concrete.Menu
open VaughtChallenge Rows Sorted.Signature

noncomputable section

variable (K : Menu)

theorem parts (M : NatModel K.theory) :
    signature.Typed M.val ∧ Skeleton M.val ∧ RowTheory M.val :=
  let h := (K.models_iff M.val).mp M.property
  ⟨h.1,h.2.1.1,h.2.1.2.1⟩

def sortedBase (M : NatModel K.theory) : Base :=
  Skeleton.base (K.parts M).1 (K.parts M).2.1

def presented (M : NatModel K.theory) : Rows.Presentation (K.sortedBase M) :=
  Skeleton.presentation (K.parts M).1 (K.parts M).2.1 (K.parts M).2.2

def encoding (M : NatModel K.theory) : (K.presented M).Encoding M.val :=
  Skeleton.encoding (K.parts M).1 (K.parts M).2.1 (K.parts M).2.2

/-- The only hypothesis here is the extension of maps of entire
orders to the representative structure. -/
def interpretation (h : Rows.Presentation.Extends K.presented) :
    Readout.Interpretation K.theory where
  family := Rows.Presentation.family K.presented h
  explains M := Readout.ofCoordinates (M := M) (E := (K.presented M).row)
    (Skeleton.coordinates (K.parts M).1 (K.parts M).2.1)
    (Skeleton.reads (K.parts M).1 (K.parts M).2.1 (K.parts M).2.2)
  equivalence M N := ((K.encoding M).equivalent_iff (K.encoding N)).symm

/-- Finite matches only require transitivity on one last node of
the finite prefix, together with matching the retained base structure. -/
def Homogeneous : Prop :=
  ∀ (M N : NatModel K.theory) (m : ℕ)
    (o : (K.sortedBase M).I ≃o (K.sortedBase N).I),
    (∀ i, i < m → o ((K.sortedBase M).t i) = (K.sortedBase N).t i) →
      ∀ x : (K.sortedBase M).X m, ∀ y : (K.sortedBase N).X m,
      ∃ e : Rows.Prefix (K.sortedBase M) (K.sortedBase N) m, ∃ f,
        (K.presented M).reps.Initial (K.presented N).reps e f ∧
          e.order = o ∧ e.labels m le_rfl x = y

theorem segments (h : K.Homogeneous) (M N : NatModel K.theory) (m : ℕ) :
    signature.Prefix M.val N.val m :=
  (K.encoding M).of_homogeneous (K.encoding N) m (h M N m)

/-- Once a presentation is numbered, what remains to check is just
the local data at the representative sorts and the extension scheme. -/
def Remaining (M : Model) : Prop :=
  (∀ n, K.Blocks M n ∧ K.Deadlines M n ∧ K.Transport M n) ∧ K.Extensions M

theorem numbered_iff {B : Base} (P : Rows.Presentation B) {J} (e : P.Numbering J) :
    FO.sat (P.model e) K.theory ↔ K.Remaining (P.model e) := by
  rw [K.models_iff]
  exact ⟨fun h => ⟨h.2.1.2.2,h.2.2⟩,
    fun h => ⟨P.typed e,⟨P.skeleton e,P.valid e,h.1⟩,h.2⟩⟩

/-- The semantic path agrees at every level with the Borel path
on the table sent to the challenge. -/
theorem read_numbering {B : Base} (P : Rows.Presentation B) (e : P.Numbering Empty)
    (valid : K.Remaining (P.model e)) (good : P.row.Good) :
    ∃ M : Readout.Input K.theory, M.val.val = P.model e ∧ Clean M.val ∧
      ∀ n, Readout.row.path M n = P.x e n (P.row.path good n) := by
  let N : NatModel K.theory := ⟨P.model e,(K.numbered_iff P e).mpr valid⟩
  let r := Readout.ofCoordinates (M := N) (E := P.row) (P.coordinates e) (P.interprets e)
  have hn : N ∈ Readout.row.good K.theory := r.good_iff.mpr good
  exact ⟨⟨N,hn⟩,rfl,P.clean e,fun n => r.path_eq hn (P.row.reads good) n⟩

theorem realize_path {B : Base} (R : Representatives B)
    (co : Recovery.Cofinal ⊤ B.prec) {u} (hu : Recovery.Path B.parent u)
    (valid : ∀ (P : Rows.Presentation B) (_ : P.reps = R)
      (e : P.Numbering Empty), K.Remaining (P.model e)) :
    ∃ (P : Rows.Presentation B) (e : P.Numbering Empty) (M : Readout.Input K.theory),
      P.reps = R ∧ M.val.val = P.model e ∧ Clean M.val ∧
      ∀ n, Readout.row.path M n = P.x e n (u n) := by
  obtain ⟨P,e,g,hr,path,_⟩ := Rows.Presentation.realize R co hu
  obtain ⟨M,eq,cl,read⟩ := K.read_numbering P e (valid P hr e) g
  exact ⟨P,e,M,hr,eq,cl,path ▸ read⟩

end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.interpretation
#print axioms Transfer.Concrete.Menu.segments
#print axioms Transfer.Concrete.Menu.realize_path

