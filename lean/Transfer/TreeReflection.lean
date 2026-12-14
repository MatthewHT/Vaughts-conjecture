/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeTarget
import Transfer.TreeReflectEdge
import Transfer.TreeTargetTables

/-!
# Reflection of placed finite diagrams

A local model with coordinates has a closed copy of every placed
fragment that is strongly embedded in its tree. The countable
genericity of the tree therefore implies every first-order extension
sentence, with its original value parameters.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Predimension.Amalgam Configuration
open Normal (Formula Codes)
open DiagramTypes
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {U V I : Type} [LinearOrder I] (F : Frame U I) (base : TupleCode V Colour)

theorem reflects : (uniform C F base).Reflects := by
  intro M ty loc Y d D t ht y Q e sub agree
  obtain ⟨s,rfl⟩ := sample_of C F base e
  let q := target C F base d ty loc ht s sub agree
  exact ⟨s.copy.1,q.images,q.closed,q.tables C.laws⟩

theorem models {Y : Space C F (V := V)} {M : Model}
    (d : (uniform C F base).Coordinates Y M) (ty : signature.Typed M) (loc : C.menu.LocalTheory M)
    (generic : Y.Generic ((registry C F base).job C.menu)) : sat M C.menu.theory :=
  d.satisfies ty loc (reflects C F base) generic

end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.reflects
#print axioms Transfer.Tree.Relabel.models

