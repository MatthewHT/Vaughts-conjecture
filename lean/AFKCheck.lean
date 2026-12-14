/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer
import AFKCheck.Result

namespace PalomarChallenge
open Transfer

/-- It now suffices to build the sorted theory with the local data of
Transfer.Sorted.Signature.DiagramData. -/
def SortedBuild : Prop :=
  ∀ (R : ℕ → Type 1) [Countable (Σ n, R n)] (φ : (language R).Sentenceω),
    NoFiniteModels R φ → SortedConstruction R (Translate.translate φ id)

theorem build_of_sorted (h : SortedBuild) : Build :=
  fun R _ φ hf => of_sorted_construction (h R φ hf)

theorem complete_of_sorted (src : Input) (h : SortedBuild) : CompleteCounterexample :=
  complete_of_input src (build_of_sorted h)

theorem counterexample_of_sorted (src : Input) (h : SortedBuild) :
    VaughtChallenge.Counterexample :=
  (complete_of_sorted src h).counterexample


/-- The transfer proof applies to the comparator sentence in its
original relational language, uniformly in the signature. -/
theorem build : Build := fun _ _ φ _ => Transfer.construction (Translate.translate φ id)

theorem complete (src : Input) : CompleteCounterexample :=
  complete_of_input src build

theorem challenge (src : Input) : VaughtChallenge.Counterexample :=
  (complete src).counterexample

theorem refutation (src : Input) : ¬ VaughtChallenge.CompleteStatement :=
  (complete src).refutes

end PalomarChallenge

#check PalomarChallenge.build
#check PalomarChallenge.complete
#check PalomarChallenge.challenge
#print axioms PalomarChallenge.build
#print axioms PalomarChallenge.complete
#print axioms PalomarChallenge.challenge
#print axioms PalomarChallenge.refutation

#check PalomarChallenge.complete_of_input
#check PalomarChallenge.counterexample_of_input
#check PalomarChallenge.complete_of_sorted
#check PalomarChallenge.counterexample_of_sorted
#print axioms PalomarChallenge.counterexample_of_input
#print axioms PalomarChallenge.neg_complete_of_input
#print axioms PalomarChallenge.counterexample_of_sorted

/- Audit the entire project import closure, including helper declarations
and the four upstream syntax and semantics modules. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut axioms : NameSet := {}
  for modName in env.header.moduleNames do
    if [`Transfer, `AFKCheck, `InfinitaryLogic, `TauCeti].any (·.isPrefixOf modName) then
      let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
      let d := env.header.moduleData[idx.toNat]!
      modules := modules + 1
      for name in d.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{modName} declaration {name} depends on {ax}"
          axioms := axioms.insert ax
  unless modules > 0 ∧ count > 0 do throwError "Empty project audit"
  logInfo m!"Audited {count} declarations in {modules} imported project modules. Axioms {axioms.toList}."

