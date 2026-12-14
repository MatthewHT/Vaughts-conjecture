/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelLimit
import Transfer.ModelBorelFinite

/-!
# From semantic path classification to the transfer presentation

Finite exceptions are counted using a single legal entry. Every Borel
output has admissible local tables from its path. The isomorphism test on
outputs agrees with isomorphism of the two semantic label limits.
-/

namespace Transfer.Concrete.Readout

open VaughtChallenge DiagramTypes Normal Sorted.Signature
open Transfer.ModelBorel
open scoped Classical

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory}

private theorem compose {A B D : Type} {M : Table R A} {N : Table R B} {O : Table R D}
    {e : A ≃ B} {f : B ≃ D} (h : Preserves M N e) (k : Preserves N O f) :
    Preserves M O (e.trans f) :=
  fun n r a => (h n r a).trans (k n r (e ∘ a))

private theorem reverse {A B : Type} {M : Table R A} {N : Table R B} {e : A ≃ B}
    (h : Preserves M N e) : Preserves N M e.symm := by
  intro n r a
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using (h n r (e.symm ∘ a)).symm

/-- The semantic assertions in Sections 5 and 6. A finite path has
to retain the full diagram. For infinite paths it suffices to compare
only the label structures. -/
structure PathTheory (C : Coding c) (T : L.Theory) where
  typing : signature.axioms ⊆ T
  segments : ∀ M N : NatModel T, ∀ k, signature.Prefix M.val N.val k
  semantic : Interpretation T
  path : ∀ M : Input T, Path C M
  lift : ∀ M N, (path M).principal.Related (path N).principal →
    semantic.matchPath M N
  reflect : ∀ M N : Input T, Clean M.val → Clean N.val →
    semantic.matchPath M N → ∃ e : (path M).Y ≃ (path N).Y,
      Preserves (path M).table (path N).table e
  onto : ∀ a : Relational.models σ, ∃ M : Input T,
    Clean M.val ∧ Infinite (path M).V ∧
      ∃ e : (path M).Y ≃ ℕ, Preserves (path M).table (Relational.read a.val) e

namespace PathTheory

variable (H : PathTheory C T)

theorem exceptional :
    ∃ f : Interpretation.Residual C T → Principal.Code c,
      ∀ a b, f a = f b → H.semantic.matchPath a.val b.val := by
  have small (a : Interpretation.Residual C T) :
      ∃ z, (H.path a.val).principal.Coded z :=
    (H.path a.val).principal.exists_code (fun h => (H.path a.val).accepted.mpr h a.property)
  choose f hf using small
  refine ⟨f,fun a b he => H.lift _ _ ?_⟩
  exact Principal.related_of_code (hf a) (he.symm ▸ hf b)

noncomputable def atOutput (u : Output C T) : FiniteData c ((labels C T).code u) :=
  (H.path (source C T u)).localData u rfl

theorem isomorphism (u v : Output C T) :
    repSameTables (H.atOutput u).toLocal.diagram (H.atOutput v).toLocal.diagram ↔
      ∃ e : (H.path (source C T u)).Y ≃ (H.path (source C T v)).Y,
        Preserves (H.path (source C T u)).table (H.path (source C T v)).table e := by
  obtain ⟨e,he⟩ := (H.path (source C T u)).computed u rfl
  obtain ⟨f,hf⟩ := (H.path (source C T v)).computed v rfl
  rw [repSameTables_iff,Admission.Representation.matches_iff]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,compose (reverse he) (compose hg hf)⟩
  · rintro ⟨g,hg⟩
    exact ⟨_,compose he (compose hg (reverse hf))⟩

theorem path_infinite (u : Output C T) : Infinite (H.path (source C T u)).V :=
  ((H.path _).accepted.mp (Path.is_source u)).1

theorem onto_output (a : Relational.models σ) (p : Admission.Representation c a) :
    ∃ u, Clean (source C T u).val ∧ repSameTables (H.atOutput u).toLocal.diagram p := by
  obtain ⟨M,hm,hv,e,he⟩ := H.onto a
  have hy : Infinite (H.path M).Y := Infinite.of_injective _ e.symm.injective
  have h := (H.path M).accepted.mpr ⟨hv,hy⟩
  change ¬ ¬ ∃ u, (labels C T).original row.input u = tables M.val at h
  obtain ⟨u,hu⟩ := not_not.mp h
  have eq : source C T u = M := Subtype.ext (source_eq C T hu)
  subst M
  obtain ⟨f,hf⟩ := (H.path (source C T u)).computed u rfl
  exact ⟨u,hm,(repSameTables_iff _ _).mpr
    ((Admission.Representation.matches_iff _ _).mpr ⟨_,compose hf he⟩)⟩

include H in
/-- All requirements on the Borel code, its enumerations and its
exceptional models now follow from the semantic hypotheses. -/
theorem conditions : Nonempty (Conditions C T) := by
  obtain ⟨key,hkey⟩ := H.exceptional
  refine ⟨⟨H.typing,H.segments,H.semantic,key,hkey,H.atOutput,?_,?_,H.onto_output⟩⟩
  · intro u v h
    exact H.lift _ _ (.inr (.inr
      ⟨H.path_infinite u,H.path_infinite v,(H.isomorphism u v).mp h⟩))
  · intro u v clean clean' h
    exact (H.isomorphism u v).mpr (H.reflect _ _ clean clean' h)

include H in
theorem presentation :
    Nonempty (Presentation (Relational.models σ) (Relational.iso σ)) := by
  obtain ⟨A⟩ := H.conditions
  exact A.presentation

end PathTheory

/-- It suffices to construct the theory, interpret its rows, and classify
semantic paths. Countability of the diagram types gives the menu. -/
def PathConstruction (σ : Formula R 0) : Prop :=
  ∀ (c : Codes σ) (C : Coding c), (Relational.models σ).Nonempty →
    ∃ T : L.Theory, Nonempty (PathTheory C T)

theorem of_paths (h : PathConstruction σ) : Construction σ := by
  intro c hc hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨K⟩ := catalogue c hc ⟨x,hx⟩
  obtain ⟨T,⟨H⟩⟩ := h c K.coding ⟨x,hx⟩
  exact ⟨K.coding,T,H.conditions⟩

theorem sorted_of_paths (h : PathConstruction σ) : SortedConstruction R σ :=
  sorted (of_paths h)

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.sorted_of_paths
