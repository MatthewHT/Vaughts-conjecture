/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.ModelTheory.Semantics

/-!
# Finitary schemes on presentations

A semantic predicate on a tuple is accompanied by a Mathlib formula.
The carrier ℕ is the one used in the challenge. The parameter type for
a conjunction or for a block of variables must be finite. An arbitrary
index type is permitted only at the outer level of a theory.
-/
open FirstOrder Language
namespace Transfer.FO

abbrev Str (L : Language.{0,0}) := L.Structure ℕ
abbrev Pred (L : Language.{0,0}) (α : Type) := Str L → (α → ℕ) → Prop
variable {L : Language.{0,0}} {α β : Type}

def realizes (M : Str L) (φ : L.Formula α) (v : α → ℕ) :=
  let : L.Structure ℕ := M
  φ.Realize v

def Def (P : Pred L α) : Prop :=
  ∃ φ : L.Formula α, ∀ (M : Str L) v, realizes M φ v ↔ P M v

abbrev sat (M : Str L) (T : L.Theory) : Prop := @Theory.Model L ℕ M T

def Elementary (P : Str L → Prop) : Prop :=
  ∃ T : L.Theory, ∀ M, sat M T ↔ P M

namespace Def
variable {P Q : Pred L α}

theorem congr (p : Def P) (h : ∀ M v, P M v ↔ Q M v) : Def Q := by
  obtain ⟨φ,eq⟩ := p
  exact ⟨φ,fun M v => (eq M v).trans (h M v)⟩

theorem var (i j : α) : Def (L := L) (fun _ v => v i = v j) := by
  refine ⟨(Term.var i).equal (Term.var j),?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_equal

theorem rel {n} (r : L.Relations n) (i : Fin n → α) :
    Def (L := L) (fun M v => @Structure.RelMap L ℕ M n r (v ∘ i)) := by
  refine ⟨r.formula (fun a => .var (i a)),?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_rel

theorem imp (p : Def P) (q : Def Q) : Def (fun M v => P M v → Q M v) := by
  obtain ⟨φ,hφ⟩ := p
  obtain ⟨ψ,hψ⟩ := q
  refine ⟨φ.imp ψ,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_imp.trans (imp_congr (hφ M v) (hψ M v))

theorem and (p : Def P) (q : Def Q) : Def (fun M v => P M v ∧ Q M v) := by
  obtain ⟨φ,hφ⟩ := p
  obtain ⟨ψ,hψ⟩ := q
  refine ⟨φ ⊓ ψ,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_inf.trans (and_congr (hφ M v) (hψ M v))

theorem iff (p : Def P) (q : Def Q) : Def (fun M v => P M v ↔ Q M v) := by
  obtain ⟨φ,hφ⟩ := p
  obtain ⟨ψ,hψ⟩ := q
  refine ⟨φ.iff ψ,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_iff.trans (iff_congr (hφ M v) (hψ M v))

theorem neg (p : Def P) : Def (fun M v => ¬ P M v) := by
  obtain ⟨φ,hφ⟩ := p
  refine ⟨φ.not,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_not.trans (not_congr (hφ M v))

theorem or (p : Def P) (q : Def Q) : Def (fun M v => P M v ∨ Q M v) :=
  (p.neg.imp q).congr (fun _ _ => or_iff_not_imp_left.symm)

theorem const (p : Prop) : Def (L := L) (α := α) (fun _ _ => p) := by
  have h : Def (L := L) (α := α) (fun _ _ => False) := by
    refine ⟨⊥,?_⟩
    intro M v
    let : L.Structure ℕ := M
    exact Formula.realize_bot
  by_cases hp : p
  · exact h.neg.congr (by simp [hp])
  · exact h.congr (by simp [hp])

theorem pull (p : Def P) (i : α → β) : Def (fun M v => P M (v ∘ i)) := by
  obtain ⟨φ,hφ⟩ := p
  refine ⟨φ.relabel i,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_relabel.trans (hφ M _)

theorem allFin [Finite β] {P : Str L → (α → ℕ) → β → Prop}
    (h : ∀ b, Def (fun M v => P M v b)) : Def (fun M v => ∀ b, P M v b) := by
  unfold Def at h
  choose φ eq using h
  refine ⟨Formula.iInf φ,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_iInf.trans (forall_congr' fun b => eq b M v)

theorem allTuple [Finite β] {P : Str L → (α → ℕ) → (β → ℕ) → Prop}
    (h : Def (fun M (v : α ⊕ β → ℕ) => P M (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Def (fun M v => ∀ b, P M v b) := by
  obtain ⟨φ,eq⟩ := h
  refine ⟨φ.iAlls β,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_iAlls.trans (forall_congr' fun y => eq M (Sum.elim v y))

theorem all {P : Str L → (α → ℕ) → ℕ → Prop}
    (h : Def (fun M (v : α ⊕ Unit → ℕ) => P M (v ∘ Sum.inl) (v (.inr ())))) :
    Def (fun M v => ∀ b, P M v b) := by
  apply (allTuple (β := Unit) (P := fun M v y => P M v (y ())) h).congr
  intro M v
  exact ⟨fun z a => z (fun _ => a),fun z y => z (y ())⟩

theorem exFin [Finite β] {P : Str L → (α → ℕ) → β → Prop}
    (h : ∀ b, Def (fun M v => P M v b)) : Def (fun M v => ∃ b, P M v b) := by
  unfold Def at h
  choose φ eq using h
  refine ⟨Formula.iSup φ,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_iSup.trans (exists_congr fun b => eq b M v)

theorem exTuple [Finite β] {P : Str L → (α → ℕ) → (β → ℕ) → Prop}
    (h : Def (fun M (v : α ⊕ β → ℕ) => P M (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Def (fun M v => ∃ b, P M v b) := by
  obtain ⟨φ,eq⟩ := h
  refine ⟨φ.iExs β,?_⟩
  intro M v
  let : L.Structure ℕ := M
  exact Formula.realize_iExs.trans (exists_congr fun y => eq M (Sum.elim v y))

theorem ex {P : Str L → (α → ℕ) → ℕ → Prop}
    (h : Def (fun M (v : α ⊕ Unit → ℕ) => P M (v ∘ Sum.inl) (v (.inr ())))) :
    Def (fun M v => ∃ b, P M v b) := by
  apply (exTuple (β := Unit) (P := fun M v y => P M v (y ())) h).congr
  intro M v
  exact ⟨fun ⟨y,hy⟩ => ⟨y (),hy⟩,fun ⟨a,ha⟩ => ⟨fun _ => a,ha⟩⟩

theorem sentence {P : Str L → Prop}
    (h : Def (α := Empty) (fun M _ => P M)) : Elementary P := by
  obtain ⟨φ,eq⟩ := h
  refine ⟨{φ},?_⟩
  intro M
  let : L.Structure ℕ := M
  constructor
  · intro hs
    exact (eq M _).mp (hs.realize_of_mem φ (Set.mem_singleton φ))
  · intro hp
    refine ⟨?_⟩
    rintro ψ hψ
    obtain rfl := Set.mem_singleton_iff.mp hψ
    exact (eq M _).mpr hp

end Def

namespace Elementary
variable {P Q : Str L → Prop}

theorem congr (p : Elementary P) (h : ∀ M, P M ↔ Q M) : Elementary Q := by
  obtain ⟨T,e⟩ := p
  exact ⟨T,fun M => (e M).trans (h M)⟩

theorem and (p : Elementary P) (q : Elementary Q) :
    Elementary (fun M => P M ∧ Q M) := by
  obtain ⟨T,et⟩ := p
  obtain ⟨S,es⟩ := q
  refine ⟨T ∪ S,?_⟩
  intro M
  let : L.Structure ℕ := M
  change sat M (T ∪ S) ↔ P M ∧ Q M
  rw [← et,← es]
  constructor
  · intro h
    exact ⟨⟨fun φ hφ => h.realize_of_mem φ (Or.inl hφ)⟩,⟨fun φ hφ => h.realize_of_mem φ (Or.inr hφ)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun φ hφ => Or.elim hφ (a.realize_of_mem φ) (b.realize_of_mem φ)⟩

theorem scheme {ι : Type*} {P : Str L → ι → Prop}
    (h : ∀ i, Elementary (fun M => P M i)) : Elementary (fun M => ∀ i, P M i) := by
  unfold Elementary at h
  choose T et using h
  refine ⟨⋃ i, T i,?_⟩
  intro M
  let : L.Structure ℕ := M
  constructor
  · intro hm i
    exact (et i M).mp ⟨fun φ hφ => hm.realize_of_mem φ (Set.mem_iUnion.mpr ⟨i,hφ⟩)⟩
  · intro hp
    refine ⟨fun φ hφ => ?_⟩
    obtain ⟨i,hφ⟩ := Set.mem_iUnion.mp hφ
    exact ((et i M).mpr (hp i)).realize_of_mem φ hφ

end Elementary
end Transfer.FO

