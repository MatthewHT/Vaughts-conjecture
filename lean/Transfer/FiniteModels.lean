/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Translate
import Transfer.Perfect

/-!
# Countable spectra on a fixed finite set

A labelled finite structure has only finitely many isomorphic copies,
although the language may have infinitely many symbols of each arity.
For each basic neighbourhood take the models whose orbit meets that
neighbourhood only at the given model. This countable Borel cover by
antichains reduces the argument to the ordinary perfect set theorem.
-/

namespace Transfer.FiniteModels

open FirstOrder Set TopologicalSpace
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

universe u v
variable {L : Language.{u,v}} {k n : ℕ}

abbrev X (L : Language.{u,v}) (k : ℕ) :=
  ((Σ n, L.Functions n × (Fin n → Fin k)) → Fin k) ×
    ((Σ n, L.Relations n × (Fin n → Fin k)) → Bool)

@[instance_reducible] def structureOf (z : X L k) : L.Structure (Fin k) where
  funMap := fun {n} f x => z.1 ⟨n,f,x⟩
  RelMap := fun {n} r x => z.2 ⟨n,r,x⟩ = true

def ofStructure (M : L.Structure (Fin k)) : X L k :=
  (fun q => @Language.Structure.funMap L (Fin k) M q.1 q.2.1 q.2.2,
   fun q => decide (@Language.Structure.RelMap L (Fin k) M q.1 q.2.1 q.2.2))

theorem structureOf_ofStructure (M : L.Structure (Fin k)) :
    structureOf (ofStructure M) = M := by
  cases M
  simp [structureOf,ofStructure]

theorem structureOf_surjective : Function.Surjective (structureOf (L := L) (k := k)) :=
  fun M => ⟨ofStructure M,structureOf_ofStructure M⟩

def Iso (z w : X L k) :=
  Nonempty (@Language.Equiv L (Fin k) (Fin k) (structureOf z) (structureOf w))

def value (z : X L k) (x : Fin n → Fin k) (t : L.Term (Empty ⊕ Fin n)) :=
  letI := structureOf z
  t.realize (Sum.elim Empty.elim x)

def holds (z : X L k) (x : Fin n → Fin k) (p : L.BoundedFormulaInf ℕ Empty n) :=
  letI := structureOf z
  p.Realize (M := Fin k) Empty.elim x

def models (σ : L.Sentenceω) (k : ℕ) : Set (X L k) :=
  {z | holds z Fin.elim0 σ}

theorem mem_iff (σ : L.Sentenceω) (z : X L k) :
    z ∈ models σ k ↔
      (letI := structureOf z
       Language.BoundedFormulaInf.Realize (M := Fin k) σ Empty.elim Fin.elim0) :=
  Iff.rfl

private theorem eval_measurable {A B J : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (f : A → J → B) {g : A → J}
    (hf : ∀ j, Measurable fun a => f a j) (hg : Measurable g) :
    Measurable fun a => f a (g a) :=
  (measurable_from_prod_countable_left (f := fun p : A × J => f p.1 p.2) hf).comp
    (measurable_id.prodMk hg)

theorem value_measurable (x : Fin n → Fin k) (t : L.Term (Empty ⊕ Fin n)) :
    Measurable (fun z : X L k => value z x t) := by
  induction t with
  | var i =>
    change Measurable (fun _ : X L k => Sum.elim Empty.elim x i)
    exact measurable_const
  | @func m f ts ih =>
    exact eval_measurable (fun z : X L k => fun a : Fin m → Fin k => z.1 ⟨m,f,a⟩)
      (g := fun z i => value z x (ts i))
      (fun a => (measurable_pi_apply (⟨m,f,a⟩ : Σ n, L.Functions n × (Fin n → Fin k))).comp
        measurable_fst)
      (measurable_pi_iff.mpr ih)

theorem holds_measurable (p : L.BoundedFormulaInf ℕ Empty n) (x : Fin n → Fin k) :
    Measurable (fun z : X L k => holds z x p) := by
  induction p with
  | falsum =>
    change Measurable (fun _ : X L k => False)
    exact measurable_const
  | equal t s => exact (value_measurable x t).eq (value_measurable x s)
  | @rel n m r ts =>
    exact (eval_measurable (fun z : X L k => fun a : Fin m → Fin k => z.2 ⟨m,r,a⟩)
      (g := fun z i => value z x (ts i))
      (fun a => (measurable_pi_apply (⟨m,r,a⟩ : Σ n, L.Relations n × (Fin n → Fin k))).comp
        measurable_snd)
      (measurable_pi_iff.mpr (fun j => value_measurable x (ts j)))).eq
        (show Measurable (fun _ : X L k => true) from measurable_const)
  | imp _ _ hp hq => exact (hp x).imp (hq x)
  | all _ hp => exact Measurable.forall (fun a => hp (Fin.snoc x a))
  | iSup _ ih => exact Measurable.exists (fun i => ih i x)
  | iInf _ ih => exact Measurable.forall (fun i => ih i x)

theorem models_measurable (σ : L.Sentenceω) (k : ℕ) :
    MeasurableSet (models σ k) :=
  (holds_measurable (k := k) σ Fin.elim0).setOf

/-- Push the tables forward by the permutation of their finite carrier. -/
def rename (e : Fin k ≃ Fin k) (z : X L k) : X L k :=
  (fun q => e (z.1 ⟨q.1,q.2.1,e.symm ∘ q.2.2⟩),
   fun q => z.2 ⟨q.1,q.2.1,e.symm ∘ q.2.2⟩)

theorem continuous_rename (e : Fin k ≃ Fin k) :
    Continuous (rename (L := L) e) := by
  unfold rename
  apply Continuous.prodMk
  · apply continuous_pi
    rintro ⟨n,f,x⟩
    exact (show Continuous e from continuous_of_discreteTopology).comp
      ((continuous_apply (⟨n,f,e.symm ∘ x⟩ : Σ n, L.Functions n × (Fin n → Fin k))).comp
        continuous_fst)
  · apply continuous_pi
    rintro ⟨n,r,x⟩
    exact (continuous_apply (⟨n,r,e.symm ∘ x⟩ : Σ n, L.Relations n × (Fin n → Fin k))).comp
      continuous_snd

theorem Iso.rename_eq {z w : X L k} (h : Iso z w) :
    ∃ e : Fin k ≃ Fin k, rename e z = w := by
  obtain ⟨a⟩ := h
  let e := @Language.Equiv.toEquiv L (Fin k) (Fin k) (structureOf z) (structureOf w) a
  have inv {n} (x : Fin n → Fin k) : e ∘ e.symm ∘ x = x := by
    funext i
    exact e.apply_symm_apply _
  refine ⟨e,Prod.ext ?_ ?_⟩
  · funext q
    obtain ⟨n,f,x⟩ := q
    have eq : e (z.1 ⟨n,f,e.symm ∘ x⟩) = w.1 ⟨n,f,e ∘ e.symm ∘ x⟩ :=
      @Language.Equiv.map_fun' L _ _ (structureOf z) (structureOf w) a n f (e.symm ∘ x)
    rw [inv] at eq
    exact eq
  · funext q
    obtain ⟨n,r,x⟩ := q
    have eq : w.2 ⟨n,r,e ∘ e.symm ∘ x⟩ = true ↔ z.2 ⟨n,r,e.symm ∘ x⟩ = true :=
      @Language.Equiv.map_rel' L _ _ (structureOf z) (structureOf w) a n r (e.symm ∘ x)
    rw [inv] at eq
    change z.2 ⟨n,r,e.symm ∘ x⟩ = w.2 ⟨n,r,x⟩
    have bits {a b : Bool} (h : a = true ↔ b = true) : a = b := by
      cases a <;> cases b <;> simp_all
    exact bits eq.symm

section FiniteImages
variable {A : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
  {E : Type*} [Finite E] (f : E → A → A)

/-- No group axioms are required. A finite list of continuous maps
contains all the possible partners of a point. -/
theorem perfect_separated (hf : ∀ e, Continuous (f e)) {S : Set A}
    (hs : MeasurableSet S) (hu : ¬ S.Countable) :
    ∃ P : Set A, P ⊆ S ∧ P.Nonempty ∧ Perfect P ∧
      ∀ x ∈ P, ∀ e, f e x ∈ P → f e x = x := by
  let T (w : countableBasis A) : Set A :=
    {x | x ∈ S ∧ x ∈ w.val ∧ ∀ e, f e x ∈ w.val → f e x = x}
  have meas (w : countableBasis A) : MeasurableSet (T w) := by
    have hw := (isOpen_of_mem_countableBasis w.property).measurableSet
    have m : Measurable (fun x => ∀ e, f e x ∈ w.val → f e x = x) :=
      Measurable.forall fun e =>
        (hw.mem.comp (hf e).measurable).imp
          ((hf e).measurable.eq measurable_id)
    exact hs.inter (hw.inter m.setOf)
  have big : ∃ w, ¬(T w).Countable := by
    by_contra no
    have small (w) : (T w).Countable := Classical.byContradiction fun h => no ⟨w,h⟩
    apply hu
    apply (countable_iUnion small).mono
    intro x hx
    let D := range (fun e => f e x) \ {x}
    have finite : D.Finite := (Set.finite_range (fun e => f e x)).subset Set.sdiff_subset
    have inside : x ∈ Dᶜ := fun h => h.2 rfl
    obtain ⟨W,hW,hxW,sub⟩ :=
      (isBasis_countableBasis A).exists_subset_of_mem_open inside finite.isClosed.isOpen_compl
    refine mem_iUnion.mpr ⟨⟨W,hW⟩,hx,hxW,fun e he => ?_⟩
    by_contra ne
    exact sub he ⟨⟨e,rfl⟩,ne⟩
  obtain ⟨w,hw⟩ := big
  obtain ⟨P,hP,ne,perf⟩ :=
    perfect_image (meas w) hw (fun x => x.val) measurable_subtype_coe Subtype.val_injective
  have sub : P ⊆ T w := by
    intro x hx
    obtain ⟨y,rfl⟩ := hP hx
    exact y.property
  exact ⟨P,fun _ hx => (sub hx).1,ne,perf,
    fun _ hx e he => (sub hx).2.2 e (sub he).2.1⟩

end FiniteImages

private theorem at_arity {B : ℕ → Type*} [Countable (Σ n, B n)] (n : ℕ) :
    Countable (B n) :=
  Function.Injective.countable (f := (Sigma.mk n : B n → Σ i, B i))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- Thinness in the product topology implies countability of the entire
labelled model space at each fixed finite size, including size zero. -/
theorem countable [hL : Countable L.Symbols] (σ : L.Sentenceω) (k : ℕ)
    (thin : ¬ ∃ P : Set (X L k), P ⊆ models σ k ∧ P.Nonempty ∧ Perfect P ∧
      ∀ x y : models σ k, x.val ∈ P → y.val ∈ P → Iso x.val y.val → x = y) :
    (models σ k).Countable := by
  have : Countable (Σ n, L.Functions n) :=
    @Function.Injective.countable _ _ hL _ Sum.inl_injective
  have : Countable (Σ n, L.Relations n) :=
    @Function.Injective.countable _ _ hL _ Sum.inr_injective
  have : ∀ n, Countable (L.Functions n) := at_arity
  have : ∀ n, Countable (L.Relations n) := at_arity
  have : PolishSpace (X L k) := by unfold X; constructor
  have : BorelSpace (X L k) := by unfold X; infer_instance
  by_contra hu
  obtain ⟨P,sub,ne,perf,sep⟩ :=
    perfect_separated (rename (L := L) (k := k)) continuous_rename (models_measurable σ k) hu
  apply thin
  refine ⟨P,sub,ne,perf,fun x y hx hy h => Subtype.ext ?_⟩
  obtain ⟨e,he⟩ := h.rename_eq
  exact (sep x.val hx e (he.symm ▸ hy)).symm.trans he

end
end Transfer.FiniteModels

#print axioms Transfer.FiniteModels.structureOf_surjective
#print axioms Transfer.FiniteModels.models_measurable
#print axioms Transfer.FiniteModels.countable
