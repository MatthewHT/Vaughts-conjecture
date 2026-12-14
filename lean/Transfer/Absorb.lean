/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Relational
import Mathlib.Basic.Denumerable

/-!
# Adding countably many classes to a Borel classification

Remove a countably infinite family of classes from the range of the
classification, then assign their preimages bijectively to that family
together with the omitted classes. The modification is Borel since the
preimage of each reassigned class is Borel.
-/

namespace Transfer

private theorem fill_range {A B : Type*} [Infinite A] (j : A → B)
    (hj : Function.Injective j) (hc : (Set.range j)ᶜ.Countable) :
    ∃ C : Set A, C.Countable ∧ ∃ k : A ≃ B, ∀ x, x ∉ C → k x = j x := by
  classical
  obtain ⟨C,_,hC,iC⟩ := (Set.infinite_univ (α := A)).exists_subset_countable_infinite
  let D := j '' C ∪ (Set.range j)ᶜ
  have hD : D.Countable := (hC.image j).union hc
  have iD : D.Infinite := (iC.image hj.injOn).mono (fun _ h => Or.inl h)
  have : Countable C := hC.to_subtype
  have : Infinite C := iC.to_subtype
  have : Countable D := hD.to_subtype
  have : Infinite D := iD.to_subtype
  obtain ⟨e⟩ := (inferInstance : Nonempty (C ≃ D))
  let k (x : A) : B := if h : x ∈ C then (e ⟨x,h⟩).val else j x
  have kin (x : A) (hx : x ∈ C) : k x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have kout (x : A) (hx : x ∉ C) : k x = j x := dite_eq_right hx
  have separate (x : A) (hx : x ∉ C) : j x ∉ D := by
    rintro (⟨y,hy,h⟩ | h)
    · exact hx ((hj h) ▸ hy)
    · exact h ⟨x,rfl⟩
  have inj : Function.Injective k := by
    intro x y h
    by_cases hx : x ∈ C
    · rw [kin x hx] at h
      by_cases hy : y ∈ C
      · rw [kin y hy] at h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
      · rw [kout y hy] at h
        exact False.elim (separate y hy (h ▸ (e ⟨x,hx⟩).property))
    · rw [kout x hx] at h
      by_cases hy : y ∈ C
      · rw [kin y hy] at h
        exact False.elim (separate x hx (h.symm ▸ (e ⟨y,hy⟩).property))
      · rw [kout y hy] at h
        exact hj h
  have surj : Function.Surjective k := by
    intro y
    by_cases hy : y ∈ D
    · obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x.val,(kin _ x.property).trans (congrArg Subtype.val hx)⟩
    · have mem : y ∈ Set.range j := not_not.mp (fun h => hy (Or.inr h))
      obtain ⟨x,rfl⟩ := mem
      exact ⟨x,kout x (fun h => hy (Or.inl ⟨x,h,rfl⟩))⟩
  exact ⟨C,hC,Equiv.ofBijective k ⟨inj,surj⟩,kout⟩

theorem absorb_countable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : Setoid X) (s : Setoid Y) (h : Uncountable (Quotient r))
    (ho : ∀ x, MeasurableSet {y | r.r x y})
    (f : X → Y) (hf : Measurable f)
    (hr : ∀ x x', r.r x x' ↔ s.r (f x) (f x'))
    (hc : {q : Quotient s | ¬ ∃ x, Quotient.mk s (f x) = q}.Countable) :
    ∃ g : X → Y, Measurable g ∧ (∀ x x', r.r x x' ↔ s.r (g x) (g x')) ∧
      (∀ y, ∃ x, s.r (g x) y) := by
  classical
  let j (q : Quotient r) := Quotient.mk s (f q.out)
  have hj : Function.Injective j := by
    intro a b eq
    have e : r.r a.out b.out := (hr _ _).mpr (@Quotient.exact _ s _ _ eq)
    exact a.out_eq.symm.trans ((@Quotient.sound _ r _ _ e).trans b.out_eq)
  have jm (x : X) : j (Quotient.mk r x) = Quotient.mk s (f x) :=
    @Quotient.sound _ s _ _ ((hr _ _).mp (@Quotient.exact _ r _ _ (Quotient.mk r x).out_eq))
  have small : (Set.range j)ᶜ.Countable := by
    apply hc.mono
    rintro q hq ⟨x,hx⟩
    exact hq ⟨Quotient.mk r x,(jm x).trans hx⟩
  obtain ⟨C,hC,k,hk⟩ := fill_range j hj small
  let g (x : X) := if Quotient.mk r x ∈ C then (k (Quotient.mk r x)).out else f x
  have law (x : X) : Quotient.mk s (g x) = k (Quotient.mk r x) := by
    unfold g
    split
    · exact Quotient.out_eq _
    · rename_i hx
      exact ((hk _ hx).trans (jm x)).symm
  refine ⟨g,?_,?_,?_⟩
  · have orbit (q : Quotient r) : MeasurableSet {x | Quotient.mk r x = q} := by
      have eq : {x | Quotient.mk r x = q} = {x | r.r q.out x} := by
        ext x
        exact ⟨fun hx => @Quotient.exact _ r _ _ (q.out_eq.trans (Eq.symm hx)),
          fun hx => (@Quotient.sound _ r _ _ hx).symm.trans q.out_eq⟩
      rw [eq]
      exact ho _
    have moved (U : Set (Quotient r)) (hU : U.Countable) :
        MeasurableSet {x | Quotient.mk r x ∈ U} := by
      have : Countable U := hU.to_subtype
      have eq : {x | Quotient.mk r x ∈ U} = ⋃ q : U, {x | Quotient.mk r x = q.val} := by
        ext x
        rw [Set.mem_iUnion]
        exact ⟨fun hx => ⟨⟨_,hx⟩,rfl⟩,fun ⟨q,hq⟩ => show Quotient.mk r x ∈ U from (Eq.symm hq) ▸ q.property⟩
      rw [eq]
      exact MeasurableSet.iUnion fun q => orbit q.val
    intro V hV
    let U := {q : Quotient r | q ∈ C ∧ (k q).out ∈ V}
    have hU : U.Countable := hC.mono (fun _ hx => hx.1)
    have eq : g ⁻¹' V = {x | Quotient.mk r x ∈ U} ∪
        ({x | Quotient.mk r x ∈ C}ᶜ ∩ (f ⁻¹' V)) := by
      ext x
      by_cases hx : Quotient.mk r x ∈ C <;> simp [g,U,hx]
    rw [eq]
    exact (moved U hU).union ((moved C hC).compl.inter (hf hV))
  · intro x y
    constructor
    · intro hxy
      apply @Quotient.exact _ s
      rw [law,law,@Quotient.sound _ r _ _ hxy]
    · intro hxy
      apply @Quotient.exact _ r
      apply k.injective
      rw [← law,← law]
      exact @Quotient.sound _ s _ _ hxy
  · intro y
    obtain ⟨q,hq⟩ := k.surjective (Quotient.mk s y)
    refine ⟨q.out,@Quotient.exact _ s _ _ ?_⟩
    rw [law,q.out_eq,hq]

end Transfer

#print axioms Transfer.absorb_countable
