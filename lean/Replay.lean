/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Lean.Replay
import ComputableModelTheory.Classical
import InfinitaryLogic.Descriptive.BFScatteredSentence
import InfinitaryLogic.Descriptive.CodeTransport
import InfinitaryLogic.Descriptive.PerfectSetDichotomy
import InfinitaryLogic.Descriptive.SatisfactionBorel
import InfinitaryLogic.Descriptive.ScottDefinability
import InfinitaryLogic.Descriptive.StructureIsoSetoid
import InfinitaryLogic.Karp.CarrierTheorem
import InfinitaryLogic.Karp.CountableCorollary
import InfinitaryLogic.Lomega1omega.CountableIndex
import InfinitaryLogic.Lomega1omega.FiniteQuantification
import InfinitaryLogic.Lomega1omega.OpenBoundsSemantics
import InfinitaryLogic.Lomega1omega.QuantifierRank
import InfinitaryLogic.Lomega1omega.Semantics
import InfinitaryLogic.OrdinalCountability
import InfinitaryLogic.Scott.AtomicDiagram
import InfinitaryLogic.Scott.GradedMatching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Denumerable
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Lex
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.LanguageMap
import Mathlib.ModelTheory.PartialEquiv
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Substructures
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Types
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Order.InitialSeg
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Lattice
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.SupClosed
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Descriptive.Tree
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Order
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Perfect
import Std

/-!
# Kernel replay of the local proof

Only the external dependencies are imported above. The kernel must
reconstruct the declarations from the project object files. The
target declarations must be absent from the starting environment and
present in the result. Lean.Replay checks the constructors and recursors
it reconstructs from the inductive definitions.
-/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets : List Name := [`Transfer.transfer,`Transfer.transfer_spectrum,`Transfer.construction,`Transfer.AllModels.precise_transfer,`Transfer.AllModels.transfer,`Transfer.AllModels.transfer_spectrum,`VaughtConjecture.MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels,`Transfer.complete,`Transfer.complete_spectrum,`VaughtChallenge.challenge,`VaughtChallenge.not_complete,`VaughtChallenge.not_statement]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for line in (← IO.FS.lines "replay-modules.txt") do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let mut obj ← findOLean line.toName
    -- A direct build can have several object roots for one namespace.
    if !(← obj.pathExists) then
      for root in (← searchPathRef.get) do
        let candidate := modToFilePath root line.toName "olean"
        if ← candidate.pathExists then
          obj := candidate
          break
    let mut files := #[obj]
    for level in [OLeanLevel.server,OLeanLevel.private] do
      let f := level.adjustFileName obj
      if ← f.pathExists then files := files.push f
    let parts ← readModuleDataParts files
    let some (data,_) := parts.back? | throwError "No module data for {line}"
    modules := modules + 1
    for ci in data.constants do
      if !ci.isUnsafe && !ci.isPartial then checked := checked + 1
      constants := constants.insert ci.name ci
  for n in targets do
    if env.contains n then throwError "Already imported {n}"
    unless constants.contains n do throwError "Missing target {n}"
  let result ← env.toKernelEnv.replay constants
  for n in targets do
    let some (.thmInfo _) := result.find? n | throwError "Failed to replay {n}"
    logInfo m!"Kernel replay accepted {n}."
  logInfo m!"Read {modules} modules, {checked} safe total declarations before deduplication."
