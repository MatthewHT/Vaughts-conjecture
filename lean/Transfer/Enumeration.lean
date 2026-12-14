/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Nat.Find

/-!
# Borel enumeration of the quotient of a changing set of occurrences

The natural numbers can index vertices at distinct levels, or positions in
different lists. Both the set of available indices and the identifications
may depend on a real parameter. No invariant enumeration is assumed.
-/
namespace Transfer
open Set
open scoped Classical
universe u v
variable {X : Type u} [MeasurableSpace X]

structure Occurrences (X : Type u) [MeasurableSpace X] where
  valid : X → ℕ → Prop
  same : X → ℕ → ℕ → Prop
  mv : ∀ i, MeasurableSet {x | valid x i}
  ms : ∀ i j, MeasurableSet {x | same x i j}
  eqv : ∀ x, Equivalence (fun a b : {i // valid x i} => same x a b)

namespace Occurrences
variable (D : Occurrences X)

def relation (x : X) : Setoid {i // D.valid x i} :=
  ⟨_,D.eqv x⟩

def first (x : X) (i : ℕ) : Prop :=
  D.valid x i ∧ ∀ j, j < i → ¬ (D.valid x j ∧ D.same x j i)

def large (x : X) : Prop := ∀ n, ∃ i, n ≤ i ∧ D.first x i

theorem first_borel (i : ℕ) : MeasurableSet {x | D.first x i} := by
  unfold first
  change MeasurableSet ({x | D.valid x i} ∩
    {x | ∀ j, j < i → ¬ (D.valid x j ∧ D.same x j i)})
  apply (D.mv i).inter
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact ((D.mv j).inter (D.ms j i)).compl

theorem large_borel : MeasurableSet {x | D.large x} := by
  unfold large
  simp only [ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => ?_
  exact (MeasurableSet.const (n ≤ i)).inter (D.first_borel i)

theorem unique {x : X} {a b : ℕ} (ha : D.first x a) (hb : D.first x b)
    (h : D.same x a b) : a = b := by
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (hb.2 _ hlt ⟨ha.1,h⟩).elim
  · exact he
  · exact (ha.2 _ hgt ⟨hb.1,(D.eqv x).symm (x := ⟨a,ha.1⟩) (y := ⟨b,hb.1⟩) h⟩).elim

theorem representative (x : X) (a : {i // D.valid x i}) :
    ∃ i, D.first x i ∧ D.same x i a := by
  have h : ∃ i, D.valid x i ∧ D.same x i a := ⟨a,a.property,(D.eqv x).refl a⟩
  obtain ⟨hv,hs⟩ := Nat.find_spec h
  refine ⟨Nat.find h,⟨hv,?_⟩,hs⟩
  rintro j hj ⟨vj,sj⟩
  exact Nat.find_min h hj ⟨vj,(D.eqv x).trans (x := ⟨j,vj⟩) (y := ⟨_,hv⟩) (z := a) sj hs⟩

abbrev Domain := {x : X // D.large x}

noncomputable def enum (x : D.Domain) : ℕ → ℕ
  | 0 => Nat.find (x.property 0)
  | n+1 => Nat.find (x.property (enum x n + 1))

theorem enum_first (x : D.Domain) (n : ℕ) : D.first x (D.enum x n) := by
  cases n with
  | zero => rw [enum]; exact (Nat.find_spec (x.property 0)).2
  | succ n => rw [enum]; exact (Nat.find_spec (x.property (D.enum x n + 1))).2

theorem enum_step (x : D.Domain) (n : ℕ) : D.enum x n < D.enum x (n+1) := by
  rw [enum.eq_2]
  exact (Nat.find_spec (x.property (D.enum x n + 1))).1

theorem enum_onto (x : D.Domain) {a : ℕ} (ha : D.first x a) :
    ∃ n, D.enum x n = a := by
  have ge : ∀ n, n ≤ D.enum x n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (D.enum_step x n)
  have h : ∃ n, a ≤ D.enum x n := ⟨a,ge a⟩
  refine ⟨Nat.find h, le_antisymm ?_ (Nat.find_spec h)⟩
  generalize hn : Nat.find h = k
  cases k with
  | zero => rw [enum]; exact Nat.find_min' _ ⟨Nat.zero_le _,ha⟩
  | succ k =>
    have prev := Nat.lt_of_not_ge (Nat.find_min h (show k < Nat.find h by omega))
    rw [enum.eq_2]
    exact Nat.find_min' _ ⟨prev,ha⟩

theorem enum_measurable (n : ℕ) : Measurable (fun x : D.Domain => D.enum x n) := by
  induction n with
  | zero =>
    simp only [enum]
    apply measurable_find
    intro i
    exact (MeasurableSet.const (0 ≤ i)).inter (measurable_subtype_coe (D.first_borel i))
  | succ n ih =>
    simp only [enum]
    apply measurable_find
    intro i
    have h := ih ((Set.to_countable {k : ℕ | k+1 ≤ i}).measurableSet)
    exact h.inter (measurable_subtype_coe (D.first_borel i))

noncomputable def enumerate (x : D.Domain) : ℕ ≃ Quotient (D.relation x) := by
  let f : ℕ → Quotient (D.relation x) :=
    fun n => Quotient.mk (D.relation x) ⟨_,(D.enum_first x n).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have h := @Quotient.exact _ (D.relation x)
      ⟨_,(D.enum_first x i).1⟩ ⟨_,(D.enum_first x j).1⟩ hij
    exact (strictMono_nat_of_lt_succ (D.enum_step x)).injective
      (D.unique (D.enum_first x i) (D.enum_first x j) h)
  · intro q
    obtain ⟨i,hi,he⟩ := D.representative x q.out
    obtain ⟨n,rfl⟩ := D.enum_onto x hi
    exact ⟨n,(@Quotient.sound _ (D.relation x)
      ⟨_,(D.enum_first x n).1⟩ q.out he).trans q.out_eq⟩

/-- Read a relation at the least representatives of a tuple. -/
theorem read_measurable {Y : Type v} [MeasurableSpace Y] {n : ℕ}
    (test : X → (Fin n → ℕ) → Y) (hm : ∀ t, Measurable (fun x => test x t))
    (a : Fin n → ℕ) :
    Measurable (fun x : D.Domain => test x (D.enum x ∘ a)) := by
  have h : Measurable (fun z : X × (Fin n → ℕ) => test z.1 z.2) :=
    measurable_from_prod_countable_left hm
  exact h.comp (measurable_subtype_coe.prodMk
    (measurable_pi_iff.mpr fun i => D.enum_measurable (a i)))

end Occurrences
end Transfer
