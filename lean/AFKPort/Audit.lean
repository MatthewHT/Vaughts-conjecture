/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Application

/-! The full AFK application, checked independently of the two interfaces
whose density-spectrum theorem is only a hypothesis. -/
#check VaughtConjecture.MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels
#check Transfer.afkSource
#check Transfer.afkNormalized
#check Transfer.complete_of_afk
#check Transfer.challenge_of_afk

#print axioms VaughtConjecture.MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels
#print axioms Transfer.afkSource
#print axioms Transfer.afkNormalized
#print axioms Transfer.complete_of_afk
#print axioms Transfer.challenge_of_afk

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut axioms : NameSet := {}
  for modName in env.header.moduleNames do
    if [`AFKPort.Abstract, `AFKPort.Direct].contains modName then
      throwError "An interface check leaked into the full proof"
    if [`Transfer, `AFKBatch, `VaughtConjecture, `TauCeti, `ComputableModelTheory,
        `InfinitaryLogic].any (·.isPrefixOf modName) then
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
