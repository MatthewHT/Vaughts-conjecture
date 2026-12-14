/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Principle
import Transfer.Application

/-!
# The finitary counterexample

The source is the density sentence with its proved spectrum. The target
is the complete theory of a structure on the natural numbers, in a
countable language. The statement of the challenge refers to the
topology of the original tables of functions and relations.
-/

namespace Transfer
open FirstOrder Language VaughtConjecture baseLanguage

theorem density_spectrum :
    Cardinal.mk (Quotient (Relational.iso afkFormula)) = Cardinal.aleph 1 := by
  exact (Translate.spectrum densitySentence.{0}
    (K := ModelsOf densitySentence.{0}) (r := isoSetoid densitySentence.{0})
    (fun _ => Iff.rfl) (fun _ _ => isoSetoid_r_iff)).trans
    MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels.1

theorem complete_spectrum : CompleteSpectrum.{1} (Cardinal.aleph 1) :=
  density_spectrum ▸ transfer_spectrum afkFormula afkNormalized

theorem complete : CompleteCounterexample :=
  complete_of_afk (construction afkFormula)

end Transfer

namespace VaughtChallenge

theorem challenge : Counterexample :=
  Transfer.challenge_of_afk (Transfer.construction _)

theorem not_complete : ¬ CompleteStatement :=
  Transfer.complete.refutes

theorem not_statement : ¬ Statement :=
  counterexample_iff.mp challenge

end VaughtChallenge

#check Transfer.transfer
#check Transfer.complete
#check Transfer.complete_spectrum
#check VaughtChallenge.challenge
#print axioms Transfer.complete
#print axioms Transfer.complete_spectrum
#print axioms VaughtChallenge.challenge
#print axioms VaughtChallenge.not_complete
#print axioms VaughtChallenge.not_statement

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  for name in [``Transfer.transfer, ``Transfer.complete, ``Transfer.complete_spectrum,
      ``VaughtChallenge.challenge, ``VaughtChallenge.not_complete, ``VaughtChallenge.not_statement] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  logInfo "All six final statements passed the axiom check."

