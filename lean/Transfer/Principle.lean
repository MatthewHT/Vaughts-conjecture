/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathLift
import Transfer.ModelBorelRetains
import Transfer.TreeConcreteRun
import Transfer.TreeReflection
import Transfer.TreeNumbering
import Transfer.TreeTransport
import Transfer.Spectrum

/-!
# From an infinitary sentence to a complete first-order theory

The two directions use the same first-order theory. To realize a fixed
input, take its generic tree over the rational order and put the marks
on the given path. In the converse direction use the common decoded
diagram and lift the path comparison. The Borel decoding then transfers
the isomorphism spectrum and the perfect-set obstruction.
-/
namespace Transfer
open Normal Relational

universe u
variable {R : ℕ → Type u} {σ : Formula R 0}

namespace Concrete.Readout
open DiagramTypes _root_.Transfer.Tree

variable {c : Codes σ} (C : Coding c)

theorem presents : PresentsTree C := by
  intro base Y present bg generic nodes
  apply present.realize Coding.thresholds_inc nodes Coding.thresholds_cofinal
  intro M E
  have s := E.scene_of_encoding C
  exact E.models s (E.agrees_of_off s bg.off)
    (Relabel.reflects C Coding.frame base) generic

theorem retains : Retains C :=
  retains_of_coordinates C (presents C)

end Concrete.Readout

theorem construction (σ : Formula R 0) : Construction R σ :=
  Concrete.Readout.construction_of_actual fun _ D _ =>
    ⟨Concrete.Readout.lifts D,Concrete.Readout.retains D⟩

theorem transfer [Countable (Σ n, R n)] (σ : Formula R 0)
    (h : ThinSource (models σ) (iso σ)) : CompleteCounterexample :=
  transfer_of_construction σ h (construction σ)

theorem transfer_spectrum [Countable (Σ n, R n)] (σ : Formula R 0)
    (h : ThinSource (models σ) (iso σ)) :
    CompleteSpectrum (Cardinal.mk (Quotient (iso σ))) :=
  spectrum_of_construction σ h (construction σ)

end Transfer

#print axioms Transfer.Concrete.Readout.retains
#print axioms Transfer.construction
#print axioms Transfer.transfer
#print axioms Transfer.transfer_spectrum

