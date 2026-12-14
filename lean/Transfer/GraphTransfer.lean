/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Principle
import Transfer.GraphSyntax
import Transfer.GraphSpace

/-!
# Transfer for the original infinitary syntax with functions

Use the graph of each function with its value in the first coordinate.
This also covers constants and nullary relations. Both the input
topology and the isomorphism relation use the actual function tables.
-/

namespace Transfer.Graph
open FirstOrder Normal Relational
noncomputable section
universe u v
variable {L : Language.{u,v}} [Countable L.Symbols]

def modelsOf (p : L.Sentenceω) : Set (Tables L) :=
  {x | holds (structureOf x) Fin.elim0 p}

def isomorphism (p : L.Sentenceω) : Setoid (modelsOf p) where
  r x y := Nonempty (@Language.Equiv L ℕ ℕ (structureOf x.val) (structureOf y.val))
  iseqv := by
    constructor
    · intro x
      exact ⟨@Language.Equiv.refl L ℕ (structureOf x.val)⟩
    · rintro x y ⟨e⟩
      exact ⟨@Language.Equiv.symm L ℕ ℕ (structureOf x.val) (structureOf y.val) e⟩
    · rintro x y z ⟨e⟩ ⟨f⟩
      exact ⟨@Language.Equiv.comp L ℕ ℕ (structureOf x.val) (structureOf y.val) ℕ
        (structureOf z.val) f e⟩

theorem reduction (p : L.Sentenceω) :
    ∃ σ : Formula (Symbol L) 0,
      (∀ c ∈ Relational.models σ, Good c) ∧
      ∀ z, relationalize z ∈ Relational.models σ ↔ z ∈ modelsOf p := by
  obtain ⟨q,hq⟩ := sentence p
  obtain ⟨a,ha⟩ := graph_axioms (L := L)
  refine ⟨Translate.and₂ a q,?_,?_⟩
  · intro c h
    exact (ha c).mp ((Translate.eval_and₂ (read c) a q Fin.elim0).mp h).1
  · intro z
    have hz : Good (relationalize z) := (good_iff _).mpr ⟨z,rfl⟩
    change (Translate.and₂ a q).eval (read (relationalize z)) Fin.elim0 ↔ _
    rw [Translate.eval_and₂,ha,and_iff_right hz,read_graphs,hq] <;> rfl

theorem transfer (p : L.Sentenceω)
    (h : ThinSource (modelsOf p) (isomorphism p)) : CompleteCounterexample := by
  obtain ⟨σ,hg,hs⟩ := reduction p
  exact Transfer.transfer σ (thin σ h hg hs (fun _ _ => Iff.rfl))

end
end Transfer.Graph

#print axioms Transfer.Graph.transfer

