-- Modified for the finitary Vaught project. Reused the AFK challenge definitions with local imports and added a normalization proof.
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

-- The following notice applies to the changes and new proofs in this file.
/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Translate
import Transfer.Infinitary

namespace PalomarChallenge

variable (R : ℕ → Type 1)

/-- A purely relational language; there are no function or constant symbols. -/
def language : FirstOrder.Language := ⟨fun _ => Empty, R⟩

instance : (language R).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- A Boolean coordinate for every relation symbol and tuple, including nullary relations. -/
abbrev RelQueryOn (M : Type) := Σ r : (Σ n, R n), (Fin r.1 → M)

/-- Relation truth tables with the ordinary product topology. -/
abbrev Code (M : Type) := RelQueryOn R M → Bool

/-- The conventional space of relational structures on the naturals. -/
abbrev StructureSpace := Code R ℕ

/-- The genuine structure encoded by a relation truth table. -/
@[instance_reducible]
def structureOfCode {M : Type} (c : Code R M) : (language R).Structure M where
  funMap := fun f => isEmptyElim f
  RelMap := fun {n} r xs => c ⟨⟨n, r⟩, xs⟩ = true

/-- Satisfaction of the specified sentence by the specified code. -/
def Satisfies {M : Type} (φ : (language R).Sentenceω) (c : Code R M) : Prop :=
  letI := structureOfCode R c
  FirstOrder.Language.BoundedFormulaInf.Realize (M := M) φ Empty.elim Fin.elim0

/-- The set of sentence models, using the same empty valuations as the conventional coding. -/
def ModelsOf (φ : (language R).Sentenceω) : Set (StructureSpace R) :=
  {c | Satisfies R φ c}

/-- Isomorphism is a permutation preserving every relation coordinate in both directions. -/
def Isomorphic (c d : Code R ℕ) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ n (r : R n) (xs : Fin n → ℕ), c ⟨⟨n, r⟩, xs⟩ = d ⟨⟨n, r⟩, e ∘ xs⟩

/-- Isomorphism really is an equivalence relation; this proof is complete. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic R) := ⟨
    fun c => ⟨Equiv.refl ℕ, fun _ _ _ => rfl⟩,
    by
      rintro c d ⟨e, h⟩
      refine ⟨e.symm, fun n r xs => ?_⟩
      simpa [Function.comp_def] using (h n r (e.symm ∘ xs)).symm,
    by
      rintro c d f ⟨e, h⟩ ⟨e', h'⟩
      exact ⟨e.trans e', fun n r xs => (h n r xs).trans (h' n r (e ∘ xs))⟩⟩

/-- The equivalence relation used in the quotient. -/
def isoSetoid : Setoid (Code R ℕ) := ⟨Isomorphic R, isomorphic_equivalence R⟩

/-- Codes on `ℕ` satisfying the sentence. -/
abbrev NatModel (φ : (language R).Sentenceω) := {c : Code R ℕ // Satisfies R φ c}

/-- Restriction of permutation isomorphism to the models. -/
def modelSetoid (φ : (language R).Sentenceω) : Setoid (NatModel R φ) :=
  Setoid.comap Subtype.val (isoSetoid R)

/-- The type of isomorphism classes, rather than a chosen set of representatives. -/
abbrev IsoClasses (φ : (language R).Sentenceω) := Quotient (modelSetoid R φ)

/-- Excludes every finite carrier, including the empty one. -/
def NoFiniteModels (φ : (language R).Sentenceω) : Prop :=
  ∀ n (c : Code R (Fin n)), ¬ Satisfies R φ c

/-- No nonempty perfect set of models is an isomorphism antichain in the product topology. -/
def NoPerfectAntichain (φ : (language R).Sentenceω) : Prop :=
  ¬ ∃ P : Set (StructureSpace R), P.Nonempty ∧ Perfect P ∧
    (∀ c ∈ P, Satisfies R φ c) ∧
      ∀ c ∈ P, ∀ d ∈ P, c ≠ d → ¬ Isomorphic R c d


end PalomarChallenge

namespace PalomarChallenge
open Transfer

-- Conditional on the two numerical and topological hypotheses of the
-- reference theorem. κ may be any cardinal greater than aleph zero.
variable {R : ℕ → Type 1} (p : (language R).Sentenceω)

theorem normalizedReference {κ : Cardinal.{1}} (large : Cardinal.aleph0 < κ)
    (card : Cardinal.mk (IsoClasses R p) = κ) (thin : NoPerfectAntichain R p) :
    ThinSource (Relational.models (Translate.translate p id))
      (Relational.iso (Translate.translate p id)) := by
  have src : ThinSource (ModelsOf R p) (modelSetoid R p) := by
    apply fromSpectrum (isoSetoid R) (fun _ _ => Iff.rfl) large
    refine ⟨card, ?_⟩
    rintro ⟨P,hp,hn,hK,ha⟩
    exact thin ⟨P,hn,hp,fun _ h => hK h,fun c hc d hd hne he => hne (ha c hc d hd he)⟩
  apply Translate.normalize p src (fun _ => Iff.rfl)
  intro c d
  refine Iff.trans ?_ (@Translate.equiv_iff (language R) _ ℕ
    (Translate.structureOfCode (language R) c.val) ℕ
    (Translate.structureOfCode (language R) d.val)).symm
  have boolEq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by
    cases x <;> cases y <;> simp
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e, fun n r x => ?_⟩
    exact (boolEq _ _).mp (he n r x)
  · rintro ⟨e,he⟩
    refine ⟨e, fun n r x => ?_⟩
    exact (boolEq _ _).mpr (he n r x)

#print axioms normalizedReference
#print axioms Translate.uniqueExpansion
#print axioms Relational.polish
#print axioms Relational.borel
#print axioms Relational.expansion_measurable
end PalomarChallenge
