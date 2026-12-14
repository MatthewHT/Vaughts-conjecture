/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.SortedBijection
import Transfer.Principle

namespace Transfer.Concrete.Readout
open VaughtChallenge DiagramTypes Normal Sorted.Signature
open Transfer.ModelBorel

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}

/-- Borel classification on the models with no unused elements. -/
theorem sorted_transfer (C : Coding c) :
    let T := C.menu.theory
    let D := sortedDomain C T
    MeasurableSet D ∧ MeasurableSet (tables '' D) ∧
    D ⊆ {M | Clean M} ∧
    (∀ M N : NatModel T, Isomorphic M N → (M ∈ D ↔ N ∈ D)) ∧
    (cls '' ({M : NatModel T | Clean M} \ D)).Countable ∧
    ∃ f : D → Relational.models σ, Measurable f ∧
      (∀ x y : D, Isomorphic x.val y.val ↔ (Relational.iso σ).r (f x) (f y)) ∧
      (∀ a, ∃ x, (Relational.iso σ).r (f x) a) ∧
      ∃ e : Quotient (sortedIso C T) ≃ Quotient (Relational.iso σ),
        ∀ x : D, e (Quotient.mk _ x) = Quotient.mk (Relational.iso σ) (f x) :=
  sorted_bijection C (lifts C) (retains C)

end Transfer.Concrete.Readout
#print axioms Transfer.Concrete.Readout.sorted_transfer

