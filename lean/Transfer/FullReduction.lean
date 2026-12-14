/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.AllModels

/-!
# Recovering the original structures from the graph language

The natural map has precisely the infinite structures in its range.
A missing class has a representative on a finite carrier, so the
complement of the range on the quotient is countable.
-/

namespace Transfer.AllModels
open FirstOrder Relational
universe u v
variable {L : Language.{u,v}} [hL : Countable L.Symbols]
set_option maxHeartbeats 1100000

theorem graph_inclusion (p : L.Sentenceω) (h : ThinSource (models p) (iso p)) :
    ∃ σ : Normal.Formula (Graph.Symbol L) 0,
    ThinSource (Relational.models σ) (Relational.iso σ) ∧
    ∃ f : Relational.models σ → models p, Measurable f ∧
      (∀ x y, (Relational.iso σ).r x y ↔ (iso p).r (f x) (f y)) ∧
      {q : Quotient (iso p) | ¬ ∃ x, Quotient.mk (iso p) (f x) = q}.Countable := by
  obtain ⟨σ,hg,hs⟩ := Graph.reduction p
  let r (x : Relational.models σ) : Graph.Domain L := ⟨x.val,hg _ x.property⟩
  let g (x : Relational.models σ) := Graph.recover (r x)
  have inv (x) : Graph.relationalize (g x) = x.val := Graph.recover_right (r x)
  have mem (x) : g x ∈ Graph.modelsOf p := (hs _).mp ((inv x).symm ▸ x.property)
  let f : Relational.models σ → models p := fun x => ⟨.inl (g x),mem x⟩
  refine ⟨σ,Graph.thin σ (infinite_part p h) hg hs (fun _ _ => Iff.rfl),f,?_,?_,?_⟩
  · have : Countable (Σ n, L.Functions n) :=
      @Function.Injective.countable _ _ hL _ Sum.inl_injective
    have : Countable (Σ n, L.Relations n) :=
      @Function.Injective.countable _ _ hL _ Sum.inr_injective
    have : Countable (Query L.Functions) := query_countable
    have : Countable (Query L.Relations) := query_countable
    have : BorelSpace (Code (Graph.Symbol L)) := borel
    have : BorelSpace (Graph.Tables L) := by unfold Graph.Tables; infer_instance
    have hc : Continuous r := continuous_subtype_val.subtype_mk _
    have hm : Measurable g := (Graph.continuous_recover.comp hc).measurable
    have mi : Measurable (Sum.inl : Graph.Tables L → Codes L) := measurable_inl
    exact (mi.comp hm).subtype_mk
  · intro x y
    have e := Graph.equiv_iff (g x) (g y)
    rw [inv, inv] at e
    exact e.symm
  · let F := Σ k : ℕ, FiniteModels.models p (k+1)
    have : ∀ k, Countable (FiniteModels.models p (k+1)) :=
      fun k => (finite_countable p h k).to_subtype
    have : Countable F := by unfold F; infer_instance
    let t : F → Quotient (iso p) := fun a =>
      Quotient.mk _ ⟨.inr ⟨a.1,a.2.val⟩,a.2.property⟩
    apply (Set.countable_range t).mono
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨z | ⟨k,z⟩,hz⟩ hq
    · exfalso
      apply hq
      let x : Relational.models σ := ⟨Graph.relationalize z,(hs _).mpr hz⟩
      refine ⟨x,congrArg (Quotient.mk (iso p)) (Subtype.ext ?_)⟩
      exact congrArg Sum.inl (Graph.relationalize_injective (inv x))
    · exact ⟨⟨k,⟨z,hz⟩⟩,rfl⟩

end Transfer.AllModels
#print axioms Transfer.AllModels.graph_inclusion
