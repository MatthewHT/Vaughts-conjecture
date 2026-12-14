/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ExtensionTheory

/-!
# A countable list of all placed finite extension requests

The value parameters and old slots are named before the visit. No index
is needed for witnesses to existential clauses in the larger diagram.
At a visit the new slots may be chosen afresh.
-/

namespace Transfer.Concrete
open FO
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

deriving instance Countable for Description
deriving instance Countable for Request

/-- Forgetting a placement means discarding just its parameter values
and old names. A representative has both an owner and a local name. -/
structure Placement (U V I : Type) where
  req : Request
  t : Fin req.Q.p → I
  old : req.P.Slots → U ⊕ (U × V)
  deriving Countable

variable {U V I : Type} (K : Menu)

abbrev Placement.Valid (good : Placement U V I → Prop) :=
  {d : Placement U V I // d.req.Possible K ∧ good d}

theorem Placement.countable [Countable U] [Countable V] [Countable I]
    (good : Placement U V I → Prop) : Countable (Placement.Valid K good) := inferInstance

end
end Transfer.Concrete
#print axioms Transfer.Concrete.Placement.countable

