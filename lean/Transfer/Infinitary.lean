/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Source
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Spectrum of the infinitary input

The AFK result counts classes of models with respect to a setoid on the
subtype of models. Its perfect-set assertion uses a setoid on the ambient
space. This lemma transports both clauses, keeping the topology on the
ambient space throughout. See `Transfer.FromAFK` for the specialization.
-/

namespace Transfer

universe u

theorem fromSpectrum {X : Type u} [TopologicalSpace X] {K : Set X}
    {r : Setoid K} (ambient : Setoid X)
    (compat : ∀ x y : K, r.r x y ↔ ambient.r x.val y.val)
    {κ : Cardinal.{u}} (large : Cardinal.aleph0 < κ)
    (spectrum : Cardinal.mk (Quotient r) = κ ∧
      ¬ ∃ P : Set X, Perfect P ∧ P.Nonempty ∧ P ⊆ K ∧
        ∀ x ∈ P, ∀ y ∈ P, ambient.r x y → x = y) :
    ThinSource K r := by
  constructor
  · exact Cardinal.aleph0_lt_mk_iff.mp
      (by rw [spectrum.1]; exact large)
  · rintro ⟨P, hK, hne, hp, hanti⟩
    apply spectrum.2
    refine ⟨P, hp, hne, hK, ?_⟩
    intro x hx y hy hxy
    let a : K := ⟨x, hK hx⟩
    let b : K := ⟨y, hK hy⟩
    exact congrArg Subtype.val (hanti a b hx hy ((compat a b).mpr hxy))

end Transfer
