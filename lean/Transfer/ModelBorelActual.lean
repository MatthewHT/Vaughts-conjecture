/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelNumbered
import Transfer.NodeConcreteTree

/-!
# The two remaining path statements for the actual theory

All paths here are obtained from the concrete graph predicates by
`actualPath`. Both statements use the same finite menus and global
numbering as the extension axioms. The first concerns the lifting of a
decorated diagram isomorphism. The second concerns construction of a
model containing the original path with its finite block predicates.
-/

namespace Transfer.Concrete.Readout

open Normal Normal.Admission DiagramTypes Sorted.Signature
open VaughtChallenge

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c)

def Lifts : Prop :=
  ∀ M N : Input C.menu.theory,
    (actualPath C M).principal.Iso (actualPath C N).principal →
      C.menu.semantic.matchPath M N

def Retains : Prop :=
  ∀ a : Relational.models σ, ∀ X : Representation c a,
    ∃ M : Input C.menu.theory, Clean M.val ∧ (actualPath C M).Retained X

/-- The two path assertions supply the comparison and realization
fields. The other fields follow from the initial segments, the row
classification and the quotient readout. -/
noncomputable def actualFamily (hl : Lifts C) (hr : Retains C) : PathFamily C :=
  PathFamily.of_retained (actualPath C) hl hr

theorem presentation_of_actual (hl : Lifts C) (hr : Retains C) :
    Nonempty (Presentation (Relational.models σ) (Relational.iso σ)) :=
  (actualFamily C hl hr).presentation

theorem construction_of_actual
    (h : ∀ (c : Codes σ) (D : Coding c), (Relational.models σ).Nonempty →
      Lifts D ∧ Retains D) :
    Transfer.Construction R σ := by
  apply of_menus
  intro c D hn
  exact ⟨actualFamily D (h c D hn).1 (h c D hn).2⟩

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.construction_of_actual
