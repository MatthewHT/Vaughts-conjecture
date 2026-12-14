/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRecords
import Transfer.TreeInitialNumeric

/-!
# Renaming a strong fibre

A placement may give different local names to the same numerical
coordinates in different fibres. We pull the finite strong restriction
back along the given injection. The numerical table and every strong
closure are transported, including closures of arbitrary subsets of
the selected fibre.
-/

namespace Transfer.Tree
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

namespace Relabel

variable {A B : Type} {n : ℕ}

private theorem pull_maps [DecidableEq A] [DecidableEq B] (D : Node A n) (e : B ≃ A)
    {X Y : Finset B} (h : (D.pullAlong e).data.IsClosure X Y) :
    D.data.IsClosure (X.map e.toEmbedding) (Y.map e.toEmbedding) := by
  obtain ⟨sub,strong,min⟩ := ((D.pullAlong e).data.closure_test _ _).mp h
  refine (D.data.closure_test _ _).mpr
    ⟨map_subset_map.mpr sub,(D.pull_strong e Y).mp strong,?_⟩
  intro W lo hi hw
  let T := W.map e.symm.toEmbedding
  have eq : T.map e.toEmbedding = W := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
      simpa using hb
    · intro ha
      exact ⟨e.symm a,mem_map_of_mem e.symm.toEmbedding ha,e.apply_symm_apply a⟩
  have l : X ⊆ T := (map_subset_map (f := e.toEmbedding)).mp (by rw [eq]; exact lo)
  have r : T ⊆ Y := (map_subset_map (f := e.toEmbedding)).mp (by rw [eq]; exact hi)
  have ht : (D.pullAlong e).data.Strong T := by
    apply (D.pull_strong e T).mpr
    rw [eq]
    exact hw
  exact eq.symm.trans (congrArg (Finset.map e.toEmbedding) (min T l r ht))

private theorem restrict {A : Type} [Countable A] {C : A → Prop} {S : Finset A}
    [d : DecidableEq A] [e : DecidablePred C] [g : DecidablePred (carrier S)]
    (D : Node (Subtype C) n) (hc : Within C S) (hs : Strong D S) :
    ∃ T : Node (Subtype (carrier S)) n, Extension T D := by
  obtain rfl := Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  obtain rfl := Subsingleton.elim e (fun a => Classical.propDecidable (C a))
  obtain rfl := Subsingleton.elim g (fun a => Classical.propDecidable (carrier S a))
  exact induced D hc hs

variable {V : Type} {P : V → Prop} [DecidablePred P] {C : ℕ → Prop} [DecidablePred C]

/-- The selected names have exactly the image S. -/
structure Naming (P : V → Prop) (f : V → ℕ) (S : Finset ℕ) : Prop where
  inj : Set.InjOn f {x | P x}
  ran : ∀ a, a ∈ S ↔ ∃ x, P x ∧ f x = a

namespace Naming
variable {f : V → ℕ} {S : Finset ℕ} (h : Naming P f S)

def names (h : Naming P f S) : Subtype P ≃ Subtype (carrier S) :=
  Equiv.ofBijective
    (fun x => ⟨f x.val,(h.ran _).mpr ⟨x.val,x.property,rfl⟩⟩)
    ⟨fun x y e => Subtype.ext (h.inj x.property y.property (congrArg Subtype.val e)),by
      intro a
      obtain ⟨x,hx,e⟩ := (h.ran a.val).mp a.property
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩⟩

theorem push {X} (hx : Within P X) :
    (X.subtype P).map h.names.toEmbedding = (X.image f).subtype (carrier S) := by
  ext a
  rw [mem_map,mem_subtype,mem_image]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x.val,mem_subtype.mp hx,congrArg Subtype.val e⟩,
    fun ⟨x,k,e⟩ => ⟨⟨x,hx x k⟩,mem_subtype.mpr k,Subtype.ext e⟩⟩

include h
omit [DecidablePred P] in
theorem image {X} (hx : Within P X) : Within (carrier S) (X.image f) := by
  intro a ha
  obtain ⟨x,k,rfl⟩ := mem_image.mp ha
  exact (h.ran _).mpr ⟨x,hx x k,rfl⟩

theorem numerical (D : Node (Subtype C) n) (hc : Within C S) (hs : Strong D S) :
    ∃ M : Node (Subtype P) n,
      (∀ X, Within P X → M.d (X.subtype P) = D.d ((X.image f).subtype C)) ∧
      ∀ X, Within P X → (Closure.close M X).image f = Closure.close D (X.image f) := by
  obtain ⟨T,i⟩ := restrict D hc hs
  let M := T.pullAlong h.names
  refine ⟨M,?_,?_⟩
  · intro X hx
    change T.d ((X.subtype P).map h.names.toEmbedding) = _
    rw [h.push hx,i.table _ (h.image hx)]
  · intro X hx
    have hi := h.image hx
    have hz := Closure.within M X
    have k := pull_maps T h.names (Closure.closes M X)
    rw [h.push hx,h.push hz] at k
    rw [i.closure hi]
    exact (h.image hz).eq (Closure.within _ _)
      (T.data.unique_closure k (Closure.closes T _))

end Naming
end Relabel

end
end Transfer.Tree
#print axioms Transfer.Tree.Relabel.Naming.numerical

