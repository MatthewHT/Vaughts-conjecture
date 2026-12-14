/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Challenge

/-!
# Completeness from the finite reducts

The bijection at one level need not extend the bijection at the previous
level. Both interpretations are explicit because the two carriers coincide.
-/

open FirstOrder FirstOrder.Language VaughtChallenge
namespace Transfer

variable {L : Language.{0,0}} {T : L.Theory}

structure Match (level : L.Symbols → ℕ) (k : ℕ) (M N : L.Structure ℕ)
    (e : ℕ ≃ ℕ) : Prop where
  func : ∀ {l : ℕ} (f : L.Functions l), level (.inl ⟨l, f⟩) ≤ k →
    ∀ xs, e (@Structure.funMap L ℕ M l f xs) = @Structure.funMap L ℕ N l f (e ∘ xs)
  rel : ∀ {l : ℕ} (r : L.Relations l), level (.inr ⟨l, r⟩) ≤ k →
    ∀ xs, @Structure.RelMap L ℕ M l r xs ↔ @Structure.RelMap L ℕ N l r (e ∘ xs)

theorem term_bound {α : Type} (level : L.Symbols → ℕ) (t : L.Term α) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ (M N : L.Structure ℕ) (e : ℕ ≃ ℕ), Match level k M N e →
      ∀ v : α → ℕ, e (@Term.realize L ℕ M α v t) = @Term.realize L ℕ N α (e ∘ v) t := by
  induction t with
  | var i => exact ⟨0, fun _ _ _ _ _ _ _ => rfl⟩
  | @func l f ts ih =>
    choose b hb using ih
    refine ⟨max (level (.inl ⟨l, f⟩)) (Finset.univ.sup b), ?_⟩
    intro k hk M N e h v
    obtain ⟨hf, ht⟩ := max_le_iff.mp hk
    have heq : e ∘ (fun i => @Term.realize L ℕ M α v (ts i)) =
        fun i => @Term.realize L ℕ N α (e ∘ v) (ts i) :=
      funext fun i => hb i k (le_trans (Finset.le_sup (Finset.mem_univ i)) ht) M N e h v
    simp only [Term.realize]
    rw [h.func f hf, heq]

private theorem sum_comp {α β : Type} (e : ℕ ≃ ℕ) (v : α → ℕ) (xs : β → ℕ) :
    e ∘ Sum.elim v xs = Sum.elim (e ∘ v) (e ∘ xs) := by
  funext i
  cases i <;> rfl

/-- A single bound works for every assignment in both structures. -/
theorem formula_bound {α : Type} {n : ℕ} (level : L.Symbols → ℕ)
    (φ : L.BoundedFormula α n) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ (M N : L.Structure ℕ) (e : ℕ ≃ ℕ), Match level k M N e →
      ∀ (v : α → ℕ) (xs : Fin n → ℕ), @BoundedFormula.Realize L ℕ M α n φ v xs ↔
        @BoundedFormula.Realize L ℕ N α n φ (e ∘ v) (e ∘ xs) := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal t u =>
    obtain ⟨a, ha⟩ := term_bound level t
    obtain ⟨b, hb⟩ := term_bound level u
    refine ⟨max a b, ?_⟩
    intro k hk M N e h v xs
    obtain ⟨ht, hu⟩ := max_le_iff.mp hk
    simp only [BoundedFormula.Realize]
    rw [← e.injective.eq_iff, ha k ht M N e h, hb k hu M N e h, sum_comp]
  | @rel n l r ts =>
    choose b hb using fun i => term_bound level (ts i)
    refine ⟨max (level (.inr ⟨l,r⟩)) (Finset.univ.sup b), ?_⟩
    intro k hk M N e h v xs
    obtain ⟨hr, ht⟩ := max_le_iff.mp hk
    simp only [BoundedFormula.Realize]
    rw [h.rel r hr]
    have heq : e ∘ (fun i => @Term.realize L ℕ M _ (Sum.elim v xs) (ts i)) =
        fun i => @Term.realize L ℕ N _ (Sum.elim (e ∘ v) (e ∘ xs)) (ts i) := by
      rw [← sum_comp]
      exact funext fun i => hb i k (le_trans (Finset.le_sup (Finset.mem_univ i)) ht)
        M N e h (Sum.elim v xs)
    rw [heq]
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁
    obtain ⟨b, hb⟩ := ih₂
    refine ⟨max a b, ?_⟩
    intro k hk M N e h v xs
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hk
    exact imp_congr (ha k h₁ M N e h v xs) (hb k h₂ M N e h v xs)
  | all _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b, ?_⟩
    intro k hk M N e h v xs
    simp only [BoundedFormula.Realize]
    apply Iff.trans _ (e.forall_congr_right)
    exact forall_congr' fun x => by
      simpa only [Fin.comp_snoc] using hb k hk M N e h v (Fin.snoc xs x)

theorem same_theory {M N : L.Structure ℕ} {level : L.Symbols → ℕ}
    (h : ∀ k, ∃ e, Match level k M N e) :
    @Language.completeTheory L ℕ M = @Language.completeTheory L ℕ N := by
  ext φ
  obtain ⟨b, hb⟩ := formula_bound level φ
  obtain ⟨e, he⟩ := h b
  have hv : e ∘ (default : Empty → ℕ) = default := Subsingleton.elim _ _
  have hx : e ∘ (default : Fin 0 → ℕ) = default := Subsingleton.elim _ _
  have hs := hb b le_rfl M N e he default default
  rw [hv, hx] at hs
  simp only [Language.completeTheory, Set.mem_ofPred_eq, Sentence.Realize, Formula.Realize]
  convert hs using 3

/-- The axioms and the full theory have exactly the same models on ℕ. -/
theorem complete_models (A : NatModel T) {level : L.Symbols → ℕ}
    (h : ∀ M : NatModel T, ∀ k, ∃ e, Match level k A.val M.val e)
    (N : L.Structure ℕ) :
    @Theory.Model L ℕ N (@Language.completeTheory L ℕ A.val) ↔ @Theory.Model L ℕ N T := by
  constructor
  · intro hn
    exact ⟨fun φ hp => hn.realize_of_mem φ (A.property.realize_of_mem φ hp)⟩
  · intro hn
    rw [same_theory (h ⟨N,hn⟩)]
    exact ⟨fun _ hp => hp⟩

end Transfer
