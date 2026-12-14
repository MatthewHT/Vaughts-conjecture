/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.CodeTopology
import Transfer.FullTransfer
import Transfer.Conclusion
import Transfer.Infinitary
import Transfer.Assign
import Transfer.Simultaneous
import Transfer.BallModel
import Transfer.FiniteLift
import Transfer.Generic
import Transfer.Orders
import Transfer.Realization
import Transfer.PathData
import Transfer.AssemblyCharts

/-!
# From an infinitary sentence to a complete first-order theory

The aggregate checks all components of the transfer independently of
the proof of the specific infinitary spectrum. VaughtSolution imports
the actual Ackerman–Freer–Knight proof for the application.
-/

#print Transfer.Construction
#print Transfer.SortedConstruction
#print Transfer.Presentation
#print Transfer.counterexample_of_construction
#print axioms Transfer.counterexample_of_construction
#print axioms Transfer.of_sorted_construction
#print axioms Transfer.Normal.Construction.construct
#print axioms Transfer.Normal.Lists.read_model
#print axioms Transfer.Normal.Lift.isomorphic
#print axioms Transfer.Normal.Admission.Glue.can_glue
#print axioms Transfer.Normal.Admission.Glue.present
#print axioms Transfer.Normal.Admission.recovers
#print axioms Transfer.Normal.Admission.represent
#print axioms Transfer.Normal.Admission.Representation.matches_iff
#print axioms Transfer.Predimension.Node.simultaneous
#print axioms Audit.Deadlines.Schedule.with_extra
#print axioms Transfer.Generic.Catalogue.countable_extension
#print axioms Transfer.Generic.Catalogue.FiniteAP.exists_model
#print axioms Transfer.Generic.Catalogue.Match.isomorphism
#print axioms Transfer.Generic.Catalogue.Extension.prefix
#print axioms Transfer.Orders.classify
#print axioms Transfer.Orders.finite_iso
#print axioms Transfer.Orders.three_classes
#print axioms Audit.Ideals.System.OrderedBlocks.order
#print axioms Transfer.Joint.Data.finite_joint
#print axioms Transfer.Joint.Data.reading
#print axioms Transfer.Realization.exists_identity_path
#print axioms Transfer.Realization.Extension.decoded
#print axioms Transfer.Realization.Extension.labels
#print axioms Audit.Ideals.System.Reading.matchRun
#print axioms Transfer.PathLifting.forth
#print axioms Transfer.PathLifting.lift
#print axioms Transfer.PathLifting.lift_from_tables
#print axioms Transfer.PathLifting.Decorated.lift
#print axioms Transfer.Recovery.countableTower
#print axioms Transfer.Recovery.Row.finite_lift
#print axioms Transfer.Recovery.Row.classification
#print axioms Transfer.Recovery.Exception.countable
#print axioms Transfer.Occurrences.enumerate
#print axioms Transfer.Occurrences.read_measurable
#print axioms Transfer.Readout.Labels.decoding
#print axioms Transfer.Sorted.Signature.iso_iff
#print axioms Transfer.Sorted.Signature.reconstruct
#print axioms Transfer.Sorted.Signature.DiagramData.presentation

#print axioms Transfer.Concrete.Numerical.laws_iff
#print axioms Transfer.Concrete.Fiber.Lists.closure
#print axioms Transfer.Concrete.Menu.localTheory_elementary
#print axioms Transfer.Concrete.Menu.models_iff
#print axioms Transfer.Concrete.Skeleton.reads
#print axioms Transfer.Concrete.Match.limit
#print axioms Transfer.Concrete.LocalModel.covered
#print axioms Transfer.Rows.Coordinates.row_iff
#print axioms Transfer.Concrete.Readout.sorted
#print axioms Transfer.Concrete.Partial.extend
#print axioms Transfer.Concrete.Readout.lifts
#check Transfer.transfer
#print axioms Transfer.transfer
#print axioms Transfer.transfer_spectrum
#print axioms Transfer.Concrete.Readout.retains
#check Transfer.AllModels.transfer
#print axioms Transfer.AllModels.transfer
#check Transfer.AllModels.precise_transfer
#print axioms Transfer.AllModels.precise_transfer
#print axioms Transfer.AllModels.transfer_spectrum
