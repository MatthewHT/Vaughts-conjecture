/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Perfect antichains under Borel decoding

A Borel injection from an uncountable Borel subspace into a Polish space
has a nonempty perfect subset of its range. This can be seen by refining the
topology on the domain until the map is continuous, embedding Cantor space,
and taking a perfect subset of the resulting compact image. Only the
topology of the codomain is relevant to the conclusion.
-/

open Set Function

namespace Transfer

private theorem cantor_uncountable : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro g hg
  obtain ⟨n, hn⟩ := hg (fun k => !(g k k))
  have h := congrFun hn n
  change g n n = !(g n n) at h
  cases he : g n n <;> simp [he] at h

private theorem uncountable_of_cantor {X : Type*} {s : Set X}
    {f : (ℕ → Bool) → X} (h : range f ⊆ s) (hi : Injective f) : ¬ s.Countable := by
  let := cantor_uncountable
  intro hc
  exact Set.not_countable_univ (α := ℕ → Bool)
    ((hc.preimage hi).mono fun x _ => h (mem_range_self x))

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Remove countably many exceptions and fix a single value of a countable
invariant on an uncountable Borel part of a nonempty perfect set. -/
theorem uncountable_piece {ι : Type*} [Countable ι] {P E : Set X}
    (hp : Perfect P) (hn : P.Nonempty) (he : E.Countable)
    (S : ι → Set X) (hm : ∀ i, MeasurableSet (S i)) (hc : P ⊆ E ∪ ⋃ i, S i) :
    ∃ i, MeasurableSet (P ∩ S i) ∧ ¬ (P ∩ S i).Countable := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨f, hsub, _, hi⟩ := hp.exists_nat_bool_injection hn
  by_contra h
  have hsmall : ∀ i, (P ∩ S i).Countable := by
    intro i
    by_contra hu
    exact h ⟨i, hp.closed.measurableSet.inter (hm i), hu⟩
  apply uncountable_of_cantor hsub hi
  apply (he.union (countable_iUnion hsmall)).mono
  intro x hx
  rcases hc hx with hxE | hxS
  · exact Or.inl hxE
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
    exact Or.inr (mem_iUnion.mpr ⟨i, hx, hxi⟩)

private theorem perfect_range {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [Uncountable Z] (f : Z → Y) (hf : Measurable f) (hi : Injective f) :
    ∃ P : Set Y, P ⊆ Set.range f ∧ P.Nonempty ∧ Perfect P := by
  let := upgradeStandardBorel Z
  obtain ⟨t, _, hfc, ht⟩ := hf.exists_continuous
  obtain ⟨g, _, hgc, hgi⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (α := Z) Set.not_countable_univ
  have hclosed : IsClosed (range (f ∘ g)) := (isCompact_range (hfc.comp hgc)).isClosed
  have hunc := uncountable_of_cantor (Subset.refl _) (hi.comp hgi)
  obtain ⟨P, hp, hn, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hclosed hunc
  refine ⟨P, hsub.trans ?_, hn, hp⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, rfl⟩

/-- A measurable injection on an uncountable Borel domain contains a
nonempty perfect set in its range, in the original topology of `Y`. -/
theorem perfect_image {s : Set X} (hs : MeasurableSet s) (hu : ¬ s.Countable)
    (f : s → Y) (hf : Measurable f) (hi : Function.Injective f) :
    ∃ P : Set Y, P ⊆ Set.range f ∧ P.Nonempty ∧ Perfect P := by
  let : StandardBorelSpace s := hs.standardBorel
  let : Uncountable s := not_countable_iff.mp hu
  exact perfect_range f hf hi

end Transfer

