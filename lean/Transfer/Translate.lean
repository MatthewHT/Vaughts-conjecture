/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import InfinitaryLogic.Lomega1omega.Semantics
import Transfer.Relational

/-!
# From the infinitary language of AFK to the relational normal form

AFK quantifies the last variable. The relational syntax in `Transfer.Normal`
quantifies the first. A map ρ records the index in the new context of each
variable in the old one. Free variables are absent throughout.
-/

namespace Transfer.Translate

open FirstOrder
open Normal

universe u v w

variable {L : Language.{u,v}} [L.IsRelational] {A : Type w} {n : ℕ}

def index : L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => e.elim
  | .var (.inr i) => i
  | .func f _ => isEmptyElim f

def lift (ρ : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.snoc (fun i => (ρ i).succ) 0

theorem lift_eval (x : Fin n → A) (a : A) (ρ : Fin n → Fin n) :
    Fin.cons a x ∘ lift ρ = Fin.snoc (x ∘ ρ) a := by
  funext i
  cases i using Fin.lastCases <;> simp [lift]

def and₂ {R : ℕ → Type v} (p q : Formula R n) : Formula R n :=
  .conj fun i => if i = 0 then p else q

theorem eval_and₂ {R : ℕ → Type v} (M : Table R A) (p q : Formula R n)
    (x : Fin n → A) : (and₂ p q).eval M x ↔ p.eval M x ∧ q.eval M x := by
  simp only [and₂, Formula.eval]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hp, hq⟩ i
    split <;> assumption

def translate : ∀ {n}, L.BoundedFormulaInf ℕ Empty n →
    (Fin n → Fin n) → Formula L.Relations n
  | _, .falsum, _ => .ex (.neg (.eq 0 0))
  | _, .equal t u, ρ => .eq (ρ (index t)) (ρ (index u))
  | _, .rel r ts, ρ => .rel r (fun i => ρ (index (ts i)))
  | _, .imp p q, ρ => .neg (and₂ (translate p ρ) (.neg (translate q ρ)))
  | _, .all p, ρ => .neg (.ex (.neg (translate p (lift ρ))))
  | _, .iSup ps, ρ => .neg (.conj fun i => .neg (translate (ps i) ρ))
  | _, .iInf ps, ρ => .conj fun i => translate (ps i) ρ

def table (L : Language.{u,v}) (A : Type w) [L.Structure A] : Table L.Relations A :=
  fun _ r xs => Language.Structure.RelMap r xs

variable [L.Structure A]

theorem eval_index (t : L.Term (Empty ⊕ Fin n)) (x : Fin n → A) :
    t.realize (Sum.elim Empty.elim x) = x (index t) := by
  cases t with
  | var i => cases i with
    | inl e => exact e.elim
    | inr => rfl
  | func f _ => exact isEmptyElim f

theorem correct (p : L.BoundedFormulaInf ℕ Empty n)
    (ρ : Fin n → Fin n) (x : Fin n → A) :
    (translate p ρ).eval (table L A) x ↔ p.Realize Empty.elim (x ∘ ρ) := by
  induction p with
  | falsum => simp [translate, Formula.eval, Language.BoundedFormulaInf.Realize]
  | equal t u =>
    simp only [translate, Formula.eval, Language.BoundedFormulaInf.Realize, eval_index]
    rfl
  | rel r ts =>
    simp only [translate, Formula.eval, Language.BoundedFormulaInf.Realize, eval_index]
    rfl
  | imp p q ihp ihq =>
    simp only [translate, Formula.eval, eval_and₂, ihp, ihq, Language.BoundedFormulaInf.Realize]
    exact ⟨fun h hp => Classical.byContradiction fun hq => h ⟨hp, hq⟩,
      fun h h' => h'.2 (h h'.1)⟩
  | all p ih =>
    simp only [translate, Formula.eval, ih, lift_eval, Language.BoundedFormulaInf.Realize]
    simp only [not_exists, not_not]
  | iSup ps ih =>
    simp only [translate, Formula.eval, ih, Language.BoundedFormulaInf.Realize]
    simp only [not_forall, not_not]
  | iInf ps ih =>
    simp only [translate, Formula.eval, ih, Language.BoundedFormulaInf.Realize]

theorem sentence (p : L.Sentenceω) (A : Type w) [L.Structure A] :
    (translate p id).eval (table L A) Fin.elim0 ↔
      Language.BoundedFormulaInf.Realize (M := A) p Empty.elim Fin.elim0 :=
  correct p id Fin.elim0

theorem uniqueExpansion (p : L.Sentenceω) (A : Type w) [L.Structure A] [Nonempty A] :
    (∃! E, IsExpansion (translate p id) (table L A) E) ↔
      Language.BoundedFormulaInf.Realize (M := A) p Empty.elim Fin.elim0 :=
  (unique_expansion _ _).trans (sentence p A)

theorem equiv_iff {B : Type w} [L.Structure B] :
    Nonempty (A ≃[L] B) ↔ ∃ e : A ≃ B, Preserves (table L A) (table L B) e := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun _ r x => (e.map_rel' r x).symm⟩
  · rintro ⟨e, h⟩
    exact ⟨⟨e, fun f => isEmptyElim f, fun r x => (h _ r x).symm⟩⟩

/-- Decode a Boolean table. No constants or other functions occur. -/
@[instance_reducible]
def structureOfCode (L : Language.{u,v}) [L.IsRelational]
    (c : Relational.Code L.Relations) : L.Structure ℕ where
  funMap := fun f => isEmptyElim f
  RelMap := fun r xs => Relational.read c _ r xs

theorem normalize (p : L.Sentenceω) {K : Set (Relational.Code L.Relations)} {r : Setoid K}
    (h : ThinSource K r)
    (sat : ∀ c, c ∈ K ↔
      letI := structureOfCode L c
      Language.BoundedFormulaInf.Realize (M := ℕ) p Empty.elim Fin.elim0)
    (iso : ∀ c d : K, r.r c d ↔ Nonempty (@Language.Equiv L ℕ ℕ
      (structureOfCode L c.val) (structureOfCode L d.val))) :
    ThinSource (Relational.models (translate p id)) (Relational.iso (translate p id)) := by
  apply Relational.of_presentation (translate p id) h
  · intro c
    exact (sat c).trans (@sentence L _ p ℕ (structureOfCode L c)).symm
  · intro c d
    exact (iso c d).trans (@equiv_iff L _ ℕ (structureOfCode L c.val)
      ℕ (structureOfCode L d.val))

end Transfer.Translate
