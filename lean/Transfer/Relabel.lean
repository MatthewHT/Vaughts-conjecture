/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Admissible
import Transfer.Relational

/-!
# Relabeling admissible diagrams

The two label limits need only be isomorphic. A request for a new
diagram is pulled back along the inverse equivalence, and its copy
can then be used with the original labels.
-/
namespace Transfer.Normal.Admission
open Lift

universe u
variable {A B V W : Type} {R : ℕ → Type u} {σ : Formula R 0}
  {E : Table (Name σ) A} {F : Table (Name σ) B} {c : Codes σ}

def rename (D : Diagram A) (e : A ≃ B) : Diagram B where
  U := D.U
  r := D.r
  l x := (D.l x).map e
  top := D.top
  finite := D.finite

theorem rename_laws {D : Diagram A} (h : D.Laws) (e : A ≃ B) : (rename D e).Laws := by
  refine ⟨h.root,h.refl,h.trans,h.antisymm,h.joins,?_,?_⟩
  · intro x hx
    exact ⟨by simpa [rename] using (h.lists x hx).1,(h.lists x hx).2.map e.injective⟩
  · intro x y hy hxy a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨b,h.mono hy hxy b hb,rfl⟩

theorem mem_lower (D : Diagram A) (e : A ≃ B) (s : D.U) (a : B) :
    a ∈ (rename D e).lower s ↔ e.symm a ∈ D.lower s := by
  constructor
  · rintro ⟨t,ht,ne,ha⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨t,ht,ne,by simpa only [Equiv.symm_apply_apply] using hb⟩
  · rintro ⟨t,ht,ne,ha⟩
    exact ⟨t,ht,ne,List.mem_map.mpr ⟨_,ha,e.apply_symm_apply a⟩⟩

theorem identify_iff {D : Diagram A} {K : Diagram B} (e : A ≃ B)
    {p : K.U → D.U → Prop} :
    Identify K (rename D e) p ↔ Identify (rename K e.symm) D p := by
  constructor
  · intro h
    refine ⟨h.dom,h.cod,h.order,?_⟩
    intro x y hx
    change (K.l x).map e.symm = D.l y
    rw [h.labels hx]
    simp [rename,Function.comp_def]
  · intro h
    refine ⟨h.dom,h.cod,h.order,?_⟩
    intro x y hx
    change K.l x = (D.l y).map e
    rw [← h.labels hx]
    simp [rename,Function.comp_def]

theorem preserves_inv {e : A ≃ B} (h : Preserves E F e) : Preserves F E e.symm := by
  intro n P x
  simpa [Function.comp_def] using (h n P (e.symm ∘ x)).symm

theorem supply_rename {e : A ≃ B} (h : Preserves E F e) (D : Diagram A)
    (s : D.U) (m : ℕ) (hs : Supplies σ E c (D.lower s) {a | a ∈ D.l s} m) :
    Supplies σ F c ((rename D e).lower s) {b | b ∈ (rename D e).l s} m := by
  intro n P hp x hx
  obtain ⟨a,ha,ans⟩ := hs n P hp (e.symm ∘ x) (fun i => (mem_lower D e s _).mp (hx i))
  refine ⟨e a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
  have eq : pull F e = E := by
    funext k Q y
    exact propext (h k Q y).symm
  rw [← eq] at ans
  have h' := ((rule σ P).answer_pull F P (e.symm ∘ x) a e).mp ans
  simpa [Function.comp_def] using h'

theorem relabel {A B : Type} {E : Table (Name σ) A} {F : Table (Name σ) B}
    {D : Diagram A} {e : A ≃ B} (h : Preserves E F e)
    (hd : Admissible E c D) : Admissible F c (rename D e) := by
  rw [Admissible] at hd ⊢
  refine ⟨rename_laws hd.1 e,?_⟩
  intro s hs
  refine ⟨fun m hm => supply_rename h D s m ((hd.2 s hs).1 m hm),?_⟩
  intro K lt hk p hp inside dist labels
  have adm : Admissible E c (rename K e.symm) := relabel (preserves_inv h) hk
  have lab : ∀ a ∈ (rename K e.symm).l K.top, a ∈ D.lower s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (mem_lower D e s b).mp (labels b hb)
  obtain ⟨q,hq,ext,dom,sub⟩ := (hd.2 s hs).2 _ lt adm p
    ((identify_iff e).mp hp) inside dist lab
  exact ⟨q,(identify_iff e).mpr hq,ext,dom,sub⟩
termination_by D.size
decreasing_by exact lt

variable [SemilatticeSup V] [SemilatticeSup W]

def renameChart (X : Chart V A) (e : A ≃ B) : Chart V B where
  labels x := (X.labels x).map e
  finite := X.finite
  mono := by
    intro x y h b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨a,X.mono h a ha,rfl⟩
  cover b := by
    obtain ⟨x,hx⟩ := X.cover (e.symm b)
    exact ⟨x,List.mem_map.mpr ⟨_,hx,e.apply_symm_apply _⟩⟩

theorem valid_rename {X : Chart V A} {e : A ≃ B} (h : Preserves E F e)
    (hx : Valid E c X) : Valid F c (renameChart X e) :=
  fun v => relabel h (hx v)

variable [Infinite V] [Infinite W] [Countable V] [Countable W]

theorem lift_labels {X : Chart V A} {Y : Chart W B}
    {e : A ≃ B} (h : Preserves E F e) (hx : Valid E c X) (hy : Valid F c Y) :
    ∃ j : V ≃ W, (∀ u v, u ≤ v ↔ j u ≤ j v) ∧
      ∀ u, (X.labels u).map e = Y.labels (j u) :=
  isomorphic F c (valid_rename h hx) hy

/-- Use the same isomorphism of input models for *every* position
in every ideal. No a priori identification of the two limits is needed. -/
theorem lift_models {X : Chart V ℕ} {Y : Chart W ℕ}
    {x y : Relational.models σ} (e : (Relational.iso σ).r x y)
    (hx : Valid (expand σ (Relational.read x.val)) c X)
    (hy : Valid (expand σ (Relational.read y.val)) c Y) :
    ∃ (f : ℕ ≃ ℕ) (j : V ≃ W),
      Preserves (Relational.read x.val) (Relational.read y.val) f ∧
      (∀ u v, u ≤ v ↔ j u ≤ j v) ∧ ∀ u, (X.labels u).map f = Y.labels (j u) := by
  obtain ⟨f,hf⟩ := e
  obtain ⟨j,hj,hl⟩ := lift_labels (expand_preserves σ hf) hx hy
  exact ⟨f,j,hf,hj,hl⟩

end Transfer.Normal.Admission

#print axioms Transfer.Normal.Admission.lift_models
