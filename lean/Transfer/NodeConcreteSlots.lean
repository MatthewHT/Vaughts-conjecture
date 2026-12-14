/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteGeometry
import Transfer.ExtensionTheory

/-!
# The fibres and tables of a closed first-order copy

The slots of a description name actual representatives. Every injective
enumeration of any nonempty subset of a selected fibre is one of its
table rows. Its image on an included edge remains selected.
-/

namespace Transfer.Concrete.Description
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

def reps (D : Description) (x : D.Slots → ℕ) (i : Fin D.a) :=
  (D.fibre i).image (x ∘ Sum.inr)

variable {D : Description} {K : Menu} {M : Model} {t : Fin D.p → ℕ} {x : D.Slots → ℕ}
    {i : Fin D.a} {s : ℕ}

theorem mem_reps : s ∈ D.reps x i ↔ ∃ r, D.over r = i ∧ x (.inr r) = s := by
  simp only [reps,fibre,mem_image,mem_filter,mem_univ,true_and,Function.comp_apply]

namespace Copy
variable (h : D.Copy K M t x)
include h

theorem within (i : Fin D.a) :
    Within (Owned M (D.level i - 1) (x (.inl i))) (D.reps x i) := by
  intro z hz
  obtain ⟨r,rfl,rfl⟩ := mem_reps.mp hz
  exact h.2.2.1.2.2.2 r

theorem strong (a : K.Scene M) (i : Fin D.a) :
    Amalgam.Strong (a.column (D.level i - 1) (x (.inl i))).D (D.reps x i) := by
  by_cases pos : 0 < D.level i
  · have st := h.2.2.2.2.1 i pos
    have hn := ((a.column _ _).strong st.1).mp st
    change Amalgam.Strong _ (univ.image ((x ∘ Sum.inr) ∘ Numerical.coord (D.fibre i))) at hn
    rwa [slice_image] at hn
  · have empty : D.reps x i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨r,rfl,_⟩ := mem_reps.mp hz
      exact pos (h.1.2.2.2 r)
    rw [empty]
    simpa only [Amalgam.Closure.empty] using
      Amalgam.Closure.strong (a.column (D.level i - 1) (x (.inl i))).D ∅

omit h in
theorem listing (i : Fin D.a) {k : ℕ} (f : Fin k → ℕ) (inj : Function.Injective f)
    (sub : univ.image f ⊆ D.reps x i) :
    ∃ r : Fin k → Fin D.b, Function.Injective r ∧
      (∀ j, D.over (r j) = i) ∧ ∀ j, x (.inr (r j)) = f j := by
  choose r hr he using fun j => mem_reps.mp (sub ((full_image _ _).mpr ⟨j,rfl⟩))
  exact ⟨r,fun j l e => inj ((he j).symm.trans
    ((congrArg (x ∘ Sum.inr) e).trans (he l))),hr,he⟩

theorem table (a : K.Scene M) (i : Fin D.a) {k : ℕ} (f : Fin k → ℕ) (pos : 0 < k)
    (inj : Function.Injective f) (sub : univ.image f ⊆ D.reps x i) :
    ∃ (kk : k < D.b+1) (r : Fin k → Fin D.b),
      Function.Injective r ∧ (∀ j, D.over (r j) = i) ∧ (∀ j, x (.inr (r j)) = f j) ∧
      (a.column (D.level i-1) (x (.inl i))).D.d
        ((univ.image f).subtype (Owned M (D.level i-1) (x (.inl i)))) = D.size ⟨k,kk⟩ r ∧
      (∀ c : ↥(K.list (D.level i-1)), block M (D.level i-1) f c.val.2 ↔
        c.val.2 ∈ D.labels ⟨k,kk⟩ r) ∧
      ∀ s, deadline M (D.level i-1) f s ↔
        ∃ j, D.time ⟨k,kk⟩ r = some j ∧ s = t j := by
  obtain ⟨r,hr,ho,he⟩ := listing i f inj sub
  have bound : k ≤ D.b := by simpa using Fintype.card_le_of_injective _ hr
  let kk := Nat.lt_succ_of_le bound
  have row := h.2.2.2.2.2 i ⟨k,kk⟩ r ⟨pos,hr,ho⟩
  have eq : x ∘ Sum.inr ∘ r = f := funext he
  have it : Items M (D.level i-1) (x (.inl i)) f :=
    ⟨fun j => h.within i _ (sub ((full_image _ _).mpr ⟨j,rfl⟩)),fun _ _ e => inj e⟩
  refine ⟨kk,r,hr,ho,he,((a.column _ _).count _ it _).mp ?_,?_⟩
  · rw [← eq]
    exact row.1
  · rw [← eq]
    exact row.2

theorem edge_target (a : K.Scene M) (i : Fin D.a) (hi : 2 ≤ D.level i)
    {r : Fin D.b} {s : ℕ}
    (e : edge M (D.level i-2) (x (.inl i)) (x (.inr r)) s) :
    s ∈ D.reps x i := by
  obtain ⟨j,_,rfl⟩ := (h.2.2.2.1 i hi r s).mp e
  have ho := h.2.2.1.2.2.2 j
  have ht := ((a.tree _).2.2.2.2.2.2 _ _ _ e).1
  have lev : D.level (D.over j)-1 = D.level i-2+1 := SortId.rep.inj (a.typed.unique
    (a.typed.support (n := 2) ⟨.owner (D.level (D.over j)-1),rfl⟩
      ![x (.inr j),x (.inl (D.over j))] ho 0)
    (a.typed.support (n := 2) ⟨.owner (D.level i-2+1),rfl⟩
      ![x (.inr j),x (.inl i)] ht 0))
  rw [lev] at ho
  have own := (a.tree _).2.2.2.2.1 _ _ _ ho ht
  exact mem_reps.mpr ⟨j,Sum.inl.inj (h.2.2.1.1 own),rfl⟩

end Copy
end
end Transfer.Concrete.Description

#print axioms Transfer.Concrete.Description.Copy.table
#print axioms Transfer.Concrete.Description.Copy.strong
#print axioms Transfer.Concrete.Description.Copy.edge_target

