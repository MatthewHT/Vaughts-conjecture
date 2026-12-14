-- Modified for the finitary Vaught project. Adapted the AFK challenge statement as the premise Input and proved conditional transfer results.
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

-- The following notice applies to the changes and new proofs in this file.
/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import AFKCheck.Reference
import Transfer.Conclusion
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Endpoints with the original comparator's input statement

The AFK statement is an argument of these proofs, so this module can be
checked with Mathlib alone. Transfer.Application instead imports the AFK
proof. Both approaches require the first-order construction.
-/
namespace PalomarChallenge
open Transfer

def Input : Prop :=
  ∃ (R : ℕ → Type 1) (_ : Countable (Σ n, R n)) (φ : (language R).Sentenceω),
    Cardinal.mk (IsoClasses R φ) = Cardinal.aleph 1 ∧
    NoFiniteModels R φ ∧ NoPerfectAntichain R φ

def Build : Prop :=
  ∀ (R : ℕ → Type 1) [Countable (Σ n, R n)] (φ : (language R).Sentenceω),
    NoFiniteModels R φ → Construction R (Translate.translate φ id)

theorem complete_of_input (src : Input) (build : Build) : CompleteCounterexample := by
  obtain ⟨R,hR,p,hcard,hfinite,hthin⟩ := src
  have h := normalizedReference p Cardinal.aleph0_lt_aleph_one hcard hthin
  exact @transfer_of_construction R hR (Translate.translate p id) h (build R p hfinite)

theorem counterexample_of_input (src : Input) (build : Build) :
    VaughtChallenge.Counterexample :=
  (complete_of_input src build).counterexample

theorem neg_complete_of_input (src : Input) (build : Build) :
    ¬ VaughtChallenge.CompleteStatement :=
  (complete_of_input src build).refutes

end PalomarChallenge

#print axioms PalomarChallenge.counterexample_of_input
#print axioms PalomarChallenge.neg_complete_of_input
