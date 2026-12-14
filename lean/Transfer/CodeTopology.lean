/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.AllModels

/-!
# The Borel structure of the input

The sum of the product σ-algebras used for the decoding agrees with
the Borel σ-algebra of the topology used in the perfect-set hypothesis.
-/
namespace Transfer.AllModels
open FirstOrder Topology MeasurableSpace

private theorem sum_borel {A : Type*} {B : ℕ → Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [∀ i, TopologicalSpace (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] :
    BorelSpace (A ⊕ Sigma B) := by
  let f : A → A ⊕ Sigma B := Sum.inl
  let g (i) : B i → A ⊕ Sigma B := fun b => .inr ⟨i,b⟩
  have hf : IsClosedEmbedding f := IsClosedEmbedding.inl
  have hg (i) : IsClosedEmbedding (g i) := IsClosedEmbedding.inr.comp IsClosedEmbedding.sigmaMk
  constructor
  ext s
  have parts : MeasurableSet s ↔
      MeasurableSet (f ⁻¹' s) ∧ ∀ i, MeasurableSet (g i ⁻¹' s) := by
    rw [measurableSet_sum_iff]
    exact and_congr_right fun _ => measurableSet_iInf
  rw [parts]
  letI := borel (A ⊕ Sigma B)
  haveI : BorelSpace (A ⊕ Sigma B) := ⟨rfl⟩
  constructor
  · rintro ⟨h,k⟩
    have eq : s = (f '' (f ⁻¹' s)) ∪ ⋃ i, g i '' (g i ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        rcases z with a | ⟨i,b⟩
        · exact .inl ⟨a,hz,rfl⟩
        · exact .inr (Set.mem_iUnion.mpr ⟨i,b,hz,rfl⟩)
      · rintro (⟨a,ha,rfl⟩ | hz)
        · exact ha
        · obtain ⟨i,b,hb,rfl⟩ := Set.mem_iUnion.mp hz
          exact hb
    rw [eq]
    exact (hf.measurableEmbedding.measurableSet_image.mpr h).union
      (MeasurableSet.iUnion fun i => (hg i).measurableEmbedding.measurableSet_image.mpr (k i))
  · intro h
    exact ⟨hf.continuous.measurable h, fun i => (hg i).continuous.measurable h⟩

universe u v
private theorem at_arity {B : ℕ → Type*} [Countable (Σ n, B n)] (n : ℕ) :
    Countable (B n) :=
  Function.Injective.countable (f := (Sigma.mk n : B n → Σ i, B i))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem codes_borel (L : Language.{u,v}) [hL : Countable L.Symbols] :
    BorelSpace (Codes L) := by
  have : Countable (Σ n, L.Functions n) :=
    @Function.Injective.countable _ _ hL _ Sum.inl_injective
  have : Countable (Σ n, L.Relations n) :=
    @Function.Injective.countable _ _ hL _ Sum.inr_injective
  have : Countable (Relational.Query L.Functions) := Relational.query_countable
  have : Countable (Relational.Query L.Relations) := Relational.query_countable
  have : ∀ n, Countable (L.Functions n) := at_arity
  have : ∀ n, Countable (L.Relations n) := at_arity
  have : BorelSpace (Graph.Tables L) := by unfold Graph.Tables; infer_instance
  have : ∀ k, BorelSpace (FiniteModels.X L (k+1)) := by
    intro k
    unfold FiniteModels.X
    infer_instance
  exact sum_borel (A := Graph.Tables L) (B := fun k => FiniteModels.X L (k+1))

end Transfer.AllModels

#print axioms Transfer.AllModels.codes_borel
