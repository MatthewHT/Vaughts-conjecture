/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.FromAFK
import Transfer.Conclusion

/-!
# Application to the infinitary density sentence

This target imports the original AFK proof. The finite construction for the
normalized sentence is an explicit argument of both theorems.
-/
namespace Transfer
open VaughtConjecture

theorem complete_of_afk
    (build : Construction baseLanguage.{0}.Relations afkFormula) :
    CompleteCounterexample :=
  transfer_of_construction afkFormula afkNormalized build

theorem challenge_of_afk
    (build : Construction baseLanguage.{0}.Relations afkFormula) :
    VaughtChallenge.Counterexample :=
  (complete_of_afk build).counterexample

end Transfer

#print axioms Transfer.challenge_of_afk
