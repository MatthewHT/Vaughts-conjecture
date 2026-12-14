/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Predimension
import Mathlib.Basic.Countable.Basic

/-! Simultaneous representation on a countable node from local token counts. -/
namespace Transfer.Predimension.Node
open Finset
variable {V : Type} {N : ℕ} (D : Node V N)

def Represents (E : Finset V) (s : V → Finset ℕ) : Prop :=
  ∀ X ⊆ E, D.d X = (X.biUnion s).card

/-- Extend a prescribed representation on the smaller finite set. -/
theorem extend_representation {E F : Finset V} (h : E ⊆ F) {s : V → Finset ℕ}
    (hs : D.Represents E s) :
    ∃ t : V → Finset ℕ, D.Represents F t ∧ ∀ x ∈ E, t x = s x := by
  classical
  obtain ⟨U,dec,R,_,hr⟩ := D.symbols F
  let J := F.biUnion R
  let e := Fintype.equivFin ↥J
  let b := (E.biUnion s).sup id
  let g := fun u : U => if hu : u ∈ J then b + 1 + (e ⟨u,hu⟩).val else 0
  have hg : Set.InjOn g (↑J : Set U) := by
    intro u hu v hv eq
    change u ∈ J at hu
    change v ∈ J at hv
    simp only [g,dite_eq_left hu,dite_eq_left hv,Nat.add_left_cancel_iff] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  have fresh : ∀ u ∈ (↑J : Set U), ∀ t ∈ E.biUnion s, g u ≠ id t := by
    intro u hu t ht
    change u ∈ J at hu
    have bound : t ≤ b := Finset.le_sup (f := id) ht
    simp only [g,dite_eq_left hu,id_eq]
    omega
  obtain ⟨m,hm,agree,_⟩ := Patterns.extend (S := s) (R := R) (E := E)
    (fun X hx => (hs X hx).symm.trans (hr X (hx.trans h)))
    id Function.injective_id g (↑J : Set U) hg fresh
  refine ⟨fun x => (R x).image m,?_,fun x hx => by simpa using agree x hx⟩
  intro X hx
  rw [hr X hx, ← biUnion_image]
  exact (card_image_of_injOn (hm.mono
    (show (↑(X.biUnion R) : Set U) ⊆ ↑J from
      fun _ ha => biUnion_subset_biUnion_of_subset_left R hx ha))).symm

/-- The finite representations need not have come with coherent renamings.
The conclusion gives one family of actual auxiliary sets for all vertices. -/
theorem simultaneous [Countable V] :
    ∃ s : V → Finset ℕ, (∀ x, (s x).card ≤ N) ∧ ∀ X, D.d X = (X.biUnion s).card := by
  classical
  have empty : D.d ∅ = 0 := by simpa using D.d_upper ∅
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨fun _ => ∅,fun _ => by simp,fun X => ?_⟩
    have e : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x => isEmptyElim x
    simp [e,empty]
  | inr h =>
    obtain ⟨f,hf⟩ := exists_surjective_nat V
    choose k hk using hf
    let E (n : ℕ) := (range n).image f
    have inc {i j} (ij : i ≤ j) : E i ⊆ E j := image_subset_image (range_mono ij)
    have mem (x : V) : x ∈ E (k x + 1) :=
      mem_image.mpr ⟨k x,mem_range.mpr (Nat.lt_succ_self _),hk x⟩
    let State (n : ℕ) := {s // D.Represents (E n) s}
    have init : D.Represents (E 0) (fun _ => ∅) := by
      intro X hx
      have e : X = ∅ := by simpa [E] using hx
      simp [e,empty]
    have step (i : ℕ) (s : State i) : ∃ t : State (i+1), ∀ x ∈ E i, t.val x = s.val x := by
      obtain ⟨t,ht,eq⟩ := D.extend_representation (inc (Nat.le_succ i)) s.property
      exact ⟨⟨t,ht⟩,eq⟩
    let Z : ∀ n, State n := Nat.rec (motive := State) ⟨_,init⟩ fun i s => (step i s).choose
    let s (x : V) := (Z (k x + 1)).val x
    have stable (x : V) (i : ℕ) (hi : k x + 1 ≤ i) : (Z i).val x = s x := by
      induction hi with
      | refl => rfl
      | @step j hj ih =>
        exact ((step j (Z j)).choose_spec x (inc hj (mem x))).trans ih
    have total (X : Finset V) : D.d X = (X.biUnion s).card := by
      let i := X.sup (fun x => k x + 1)
      have ub : ∀ x ∈ X, k x + 1 ≤ i := fun _ h => le_sup (f := fun x => k x + 1) h
      rw [(Z i).property X (fun x h => inc (ub x h) (mem x))]
      congr 1
      ext t
      simp only [mem_biUnion]
      exact exists_congr fun x => and_congr_right fun h => by rw [stable x i (ub x h)]
    refine ⟨s,fun x => ?_,total⟩
    have bound := D.d_upper {x}
    rw [total] at bound
    simpa using bound

end Transfer.Predimension.Node

#print axioms Transfer.Predimension.Node.simultaneous
