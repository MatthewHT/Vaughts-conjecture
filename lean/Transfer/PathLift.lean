/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelActual
import Transfer.PathCompare
import Transfer.PathMatchLift
import Transfer.NodeConcreteCanon

/-!
# Lifting an isomorphism on the decoded diagram

Use the ordered set decoded on the target as the common set of labels.
The two cofinal sequences of thresholds determine isomorphic orders.
At each finite cut the lifted pairs form a partial map. Their union
supplies the coherent map used in the row classification.
-/

namespace Transfer.Concrete.Readout
open Normal Normal.Admission DiagramTypes

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c)

theorem lifts : Lifts C := by
  intro A B iso
  obtain ⟨e⟩ := scale A B
  obtain ⟨g⟩ := Spine.transport A.val.property B.val.property e
    (actualUses C B A iso.carries e.f) (selfUses C B id)
  exact g.match_path e (fun _ _ _ _ h => h) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.lifts

