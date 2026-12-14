/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Counting
import Transfer.Completion
import Transfer.Diagrams

/-!
# The implication from a first-order presentation to the challenge

The missing existence assertion is stated separately as 'Construction'. It
concerns sentences already in the relational syntax, requires only countably
many full diagrams at each arity and does not assume a spectrum for the input.
-/
open FirstOrder VaughtChallenge
namespace Transfer

universe u

structure Presentation {X : Type u} [MeasurableSpace X] (K : Set X) (r : Setoid K) where
  language : Language.{0,0}
  countable : Countable language.Symbols
  axioms : language.Theory
  level : language.Symbols → ℕ
  reducts : ∀ M N : NatModel axioms, ∀ k, ∃ e, Match level k M.val N.val e
  decoding : Decoding axioms K r

theorem Presentation.complete {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} {r : Setoid K}
    (p : Presentation K r) (h : ThinSource K r) : CompleteCounterexample := by
  have := p.countable
  exact completion p.reducts (p.decoding.many h) (p.decoding.thin h)

open Relational

def Construction (R : ℕ → Type u) (σ : Normal.Formula R 0) : Prop :=
  (∀ m, (⋃ x : Fin m → ℕ, Set.range (induced σ x)).Countable) →
    (models σ).Nonempty → Nonempty (Presentation (models σ) (iso σ))

/-- Conditional transfer for an individual sentence. -/
theorem transfer_of_construction {R : ℕ → Type u} [Countable (Σ n, R n)]
    (σ : Normal.Formula R 0) (h : ThinSource (models σ) (iso σ))
    (build : Construction R σ) : CompleteCounterexample := by
  have := h.many
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quotient (iso σ)))
  obtain ⟨p⟩ := build (countable_induced σ h) ⟨q.out.val, q.out.property⟩
  have : PolishSpace (Code R) := polish
  have : BorelSpace (Code R) := borel
  exact p.complete h

theorem counterexample_of_construction {R : ℕ → Type u} [Countable (Σ n, R n)]
    (σ : Normal.Formula R 0) (h : ThinSource (models σ) (iso σ))
    (build : Construction R σ) : VaughtChallenge.Counterexample :=
  (transfer_of_construction σ h build).counterexample

end Transfer
#print axioms Transfer.transfer_of_construction
#print axioms Transfer.counterexample_of_construction
