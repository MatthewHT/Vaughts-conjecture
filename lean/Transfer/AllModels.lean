/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.GraphTransfer
import Transfer.FiniteModels

/-!
# Transfer including the finite carriers

The space of labelled models is the topological sum of the spaces for
the nonempty finite carriers and the space for the natural numbers.
The restriction of a thin class to any one summand is thin. At each
finite size even the set of labelled models is then countable.
-/
namespace Transfer.AllModels
open FirstOrder Topology
universe u v
variable {L : Language.{u,v}}

abbrev Codes (L : Language.{u,v}) :=
  Graph.Tables L ⊕ Σ k : ℕ, FiniteModels.X L (k+1)

def models (p : L.Sentenceω) : Set (Codes L) :=
  {x | match x with
    | .inl z => z ∈ Graph.modelsOf p
    | .inr ⟨k,z⟩ => z ∈ FiniteModels.models p (k+1)}

def domain : Codes L → Type
  | .inl _ => ℕ
  | .inr ⟨k,_⟩ => Fin (k+1)

@[instance_reducible] def str : (x : Codes L) → L.Structure (domain x)
  | .inl z => Graph.structureOf z
  | .inr ⟨_,z⟩ => FiniteModels.structureOf z

def iso (p : L.Sentenceω) : Setoid (models p) where
  r x y := Nonempty (@Language.Equiv L (domain x.val) (domain y.val) (str x.val) (str y.val))
  iseqv := by
    constructor
    · intro x
      exact ⟨@Language.Equiv.refl L _ (str x.val)⟩
    · rintro x y ⟨e⟩
      exact ⟨@Language.Equiv.symm L _ _ (str x.val) (str y.val) e⟩
    · rintro x y z ⟨e⟩ ⟨f⟩
      exact ⟨@Language.Equiv.comp L _ _ (str x.val) (str y.val) _ (str z.val) f e⟩

theorem closed_piece {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} {r : Setoid K} (h : ThinSource K r)
    {f : X → Y} (hf : IsClosedEmbedding f) {A : Set X} (into : ∀ x ∈ A, f x ∈ K)
    {R : X → X → Prop}
    (hr : ∀ x y : A, r.r ⟨f x.val,into _ x.property⟩ ⟨f y.val,into _ y.property⟩ →
      R x.val y.val) :
    ¬ ∃ P : Set X, P ⊆ A ∧ P.Nonempty ∧ Perfect P ∧
      ∀ x y : A, x.val ∈ P → y.val ∈ P → R x.val y.val → x = y := by
  rintro ⟨P,hp,ne,pp,anti⟩
  apply h.thin
  refine ⟨f '' P,?_,ne.image _,⟨hf.isClosedMap P pp.closed,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact into x (hp hx)
  · rintro _ ⟨x,hx,rfl⟩
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨y,⟨hy,hp'⟩,diff⟩ := accPt_iff_nhds.mp (pp.acc x hx) (f ⁻¹' U)
      (hf.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨f y,⟨hy,Set.mem_image_of_mem _ hp'⟩,fun g => diff (hf.injective g)⟩
  · rintro ⟨_,hx⟩ ⟨_,hy⟩ ⟨x,mx,rfl⟩ ⟨y,my,rfl⟩ g
    have e := anti ⟨x,hp mx⟩ ⟨y,hp my⟩ mx my (hr _ _ g)
    exact Subtype.ext (congrArg f (congrArg Subtype.val e))

variable (p : L.Sentenceω) (h : ThinSource (models p) (iso p))
  [Countable L.Symbols]
include h

theorem finite_countable (k : ℕ) : (FiniteModels.models p (k+1)).Countable := by
  apply FiniteModels.countable
  exact closed_piece h (f := fun z => .inr ⟨k,z⟩)
    (IsClosedEmbedding.inr.comp IsClosedEmbedding.sigmaMk) (fun _ hz => hz) (fun _ _ g => g)

theorem infinite_part : ThinSource (Graph.modelsOf p) (Graph.isomorphism p) := by
  refine ⟨?_,closed_piece h (f := Sum.inl) IsClosedEmbedding.inl
    (fun _ hz => hz) (R := fun x y => Nonempty (@Language.Equiv L ℕ ℕ
      (Graph.structureOf x) (Graph.structureOf y))) (fun _ _ g => g)⟩
  rw [← not_countable_iff]
  intro small
  let F := Σ k : ℕ, FiniteModels.models p (k+1)
  have : ∀ k, Countable (FiniteModels.models p (k+1)) := fun k => (finite_countable p h k).to_subtype
  have : Countable F := by unfold F; infer_instance
  let put (z : Graph.modelsOf p) : models p := ⟨.inl z.val,z.property⟩
  let f : Quotient (Graph.isomorphism p) ⊕ F → Quotient (iso p)
    | .inl q => Quotient.mk _ (put q.out)
    | .inr ⟨k,z⟩ => Quotient.mk _ ⟨.inr ⟨k,z.val⟩,z.property⟩
  apply (not_countable_iff.mpr h.many)
  apply Function.Surjective.countable (f := f)
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  rcases a with ⟨z | ⟨k,z⟩,hz⟩
  · let b : Graph.modelsOf p := ⟨z,hz⟩
    let q := Quotient.mk (Graph.isomorphism p) b
    exact ⟨.inl q,@Quotient.sound _ (iso p) (put q.out) (put b)
      (@Quotient.exact _ (Graph.isomorphism p) q.out b q.out_eq)⟩
  · exact ⟨.inr ⟨k,⟨z,hz⟩⟩,rfl⟩

theorem transfer : CompleteCounterexample := Graph.transfer p (infinite_part p h)

end Transfer.AllModels
#print axioms Transfer.AllModels.transfer
