/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Source
import Transfer.Normal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Relational codes for the normal form

Use the product topology on the Boolean tables from the AFK statement.
Each input coordinate is one relation symbol together with a tuple of
the correct arity. The admissibility test uses the same underlying
tables, including arbitrary nullary coordinates.
-/

namespace Transfer.Relational

open Normal

universe u

abbrev Query (R : ℕ → Type u) :=
  Σ r : (Σ n, R n), Fin r.1 → ℕ

abbrev Code (R : ℕ → Type u) := Query R → Bool

variable {R : ℕ → Type u}

theorem query_countable [Countable (Σ n, R n)] : Countable (Query R) := by
  unfold Query
  infer_instance

theorem polish [Countable (Σ n, R n)] : PolishSpace (Code R) := by
  let : Countable (Query R) := query_countable
  unfold Code
  constructor

theorem borel [Countable (Σ n, R n)] : BorelSpace (Code R) := by
  let : Countable (Query R) := query_countable
  unfold Code
  infer_instance

def read (c : Code R) : Table R ℕ :=
  fun n r x => c ⟨⟨n,r⟩, x⟩ = true

theorem read_measurable : Measurable (read (R := R)) := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro x
  exact (measurable_of_countable (fun b : Bool => b = true)).comp
    (measurable_pi_apply (⟨⟨n,r⟩, x⟩ : Query R))

variable (σ : Formula R 0)

def models : Set (Code R) := {c | σ.eval (read c) Fin.elim0}

theorem models_measurable : MeasurableSet (models σ) := by
  exact (σ.eval_measurable Fin.elim0).comp read_measurable |>.setOf

def iso : Setoid (models σ) where
  r c d := ∃ e : ℕ ≃ ℕ, Preserves (read c.val) (read d.val) e
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _, fun _ _ _ => Iff.rfl⟩
    · rintro c d ⟨e,h⟩
      refine ⟨e.symm, fun n r xs => ?_⟩
      simpa [Function.comp_def] using (h n r (e.symm ∘ xs)).symm
    · rintro c d f ⟨e,h⟩ ⟨g,k⟩
      exact ⟨e.trans g, fun n r xs => (h n r xs).trans (k n r (e ∘ xs))⟩

theorem mem_iff_unique (c : Code R) :
    c ∈ models σ ↔ ∃! E, IsExpansion σ (read c) E :=
  (unique_expansion _ _).symm

theorem expansion_measurable : Measurable (fun c : Code R => expand σ (read c)) :=
  (expand_measurable σ).comp read_measurable

theorem lift_iff {c d : models σ} {E F : Table (Name σ) ℕ}
    (hc : IsExpansion σ (read c.val) E) (hd : IsExpansion σ (read d.val) F) :
    (iso σ).r c d ↔ ∃ e, Preserves (read c.val) (read d.val) e ∧ Preserves E F e := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e, h, lift_equiv σ hc hd h⟩
  · rintro ⟨e,h,_⟩
    exact ⟨e,h⟩

/-- A class given by a sentence with a specific countable relational code.
This formulation permits changing an equivalent satisfaction predicate and
the presentation of isomorphism without changing the topology. -/
theorem of_presentation {K : Set (Code R)} {r : Setoid K}
    (h : ThinSource K r)
    (hK : ∀ c, c ∈ K ↔ σ.eval (read c) Fin.elim0)
    (hr : ∀ c d : K, r.r c d ↔ ∃ e, Preserves (read c.val) (read d.val) e) :
    ThinSource (models σ) (iso σ) := by
  have hK' : K = models σ := Set.ext hK
  subst K
  have hr' : r = iso σ := Setoid.ext hr
  exact hr' ▸ h

end Transfer.Relational
