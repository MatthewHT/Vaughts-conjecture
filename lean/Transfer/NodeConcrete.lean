/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeTest
import Transfer.NodeAmalgam

/-!
# Numerical fibres in their actual first-order coordinates

The carrier of a fibre is the subtype of representative names with the
indicated owner. Its inclusion into the universe of names is literal.
Consequently it can serve as a side in the numerical amalgamation theorem.
-/

namespace Transfer.Concrete
open FO Predimension Predimension.Amalgam Finset
open scoped Classical
noncomputable section

variable {M : Model} {n u k m N : ℕ} {x : Fin k → ℕ} {z : Fin m → ℕ}

def Owned (M : Model) (n u x : ℕ) := owner M n x u

/-- A presentation on actual names, with its count table. -/
structure Column (M : Model) (n N u : ℕ) where
  D : Node (Subtype (Owned M n u)) N
  count : ∀ {k : ℕ} (x : Fin k → ℕ), Items M n u x → ∀ d, val M n x d ↔
    D.d ((univ.image x).subtype (Owned M n u)) = d

theorem Items.range (hx : Items M n u x) : Within (Owned M n u) (univ.image x) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact hx.1 i

theorem Items.slice (hx : Items M n u x) (A : Finset (Fin k)) :
    Items M n u (x ∘ Numerical.coord A) :=
  ⟨fun _ => hx.1 _,fun _ _ e => (Numerical.coord A).injective (hx.2 _ _ e)⟩

theorem slice_image (x : Fin k → ℕ) (A : Finset (Fin k)) :
    univ.image (x ∘ Numerical.coord A) = A.image x := by
  rw [← image_image,← map_eq_image,Numerical.coord_eq]

theorem full_image (x : Fin k → ℕ) (v : ℕ) :
    v ∈ univ.image x ↔ ∃ i, x i = v := by simp

theorem slice_of_subset {Y : Finset ℕ} (h : Y ⊆ univ.image x) :
    ∃ A : Finset (Fin k), A.image x = Y := by
  refine ⟨univ.filter (fun i => x i ∈ Y),?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  · intro ha
    obtain ⟨i,rfl⟩ := (full_image _ _).mp (h ha)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem items_same_owner (t : TreeLevel M n) {w : ℕ}
    (h : Items M n u x) (g : Items M n w x) (i : Fin k) : u = w :=
  t.2.2.2.2.1 (x i) _ _ (h.1 i) (g.1 i)

namespace Column
variable (q : Column M n N u)

def fiber : Fiber M n N u q.D where
  f := Function.Embedding.subtype _
  mem x := x.property
  covers x hx := ⟨⟨x,hx⟩,rfl⟩
  table x hx A hs d := by
    rw [q.count x hx]
    change up A = univ.image x at hs
    rw [← hs,subtype_up]

theorem lists (hx : Items M n u x) :
    q.fiber.Lists x ((univ.image x).subtype (Owned M n u)) :=
  ⟨hx,hx.range.up_eq⟩

theorem strong (hx : Items M n u x) :
    Concrete.Strong M n N u x ↔ Amalgam.Strong q.D (univ.image x) :=
  (q.lists hx).strong

theorem closure (hx : Items M n u x) (hz : Items M n u z) :
    Concrete.Closure M n N u x z ↔
      Amalgam.Closure.close q.D (univ.image x) = univ.image z := by
  rw [(q.lists hx).closure (q.lists hz)]
  have cl := Amalgam.Closure.closes q.D (univ.image x)
  constructor
  · intro h
    exact (Amalgam.Closure.within _ _).eq hz.range (q.D.data.unique_closure cl h)
  · intro he
    rwa [he] at cl

theorem count_slice (hx : Items M n u x) (A : Finset (Fin k)) (d : ℕ) :
    val M n (x ∘ Numerical.coord A) d ↔ q.D.d ((A.image x).subtype (Owned M n u)) = d := by
  rw [q.count _ (hx.slice A),slice_image]

theorem closure_slice (hx : Items M n u x) (A B : Finset (Fin k)) :
    Concrete.Closure M n N u (x ∘ Numerical.coord A) (x ∘ Numerical.coord B) ↔
      Amalgam.Closure.close q.D (A.image x) = B.image x := by
  rw [q.closure (hx.slice A) (hx.slice B),slice_image,slice_image]

end Column

/-- The numerical laws give a table with the prescribed inclusion. The
intermediate presentation furnished by the finite tests may permute the
fibre, so we pull back along its inverse. -/
theorem Numerical.column (h : Laws M n N u) : Nonempty (Column M n N u) := by
  let B := Owned M n u
  obtain ⟨D,⟨p⟩⟩ := Numerical.is_node (f := Function.Embedding.subtype B) h
    (fun x => x.property) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  let f : Subtype B → Subtype B := fun a => ⟨p.f a,p.mem a⟩
  have bi : Function.Bijective f := by
    refine ⟨fun _ _ e => p.f.injective (congrArg Subtype.val e),?_⟩
    intro x
    obtain ⟨a,ha⟩ := p.covers _ x.property
    exact ⟨a,Subtype.ext ha⟩
  let e := Equiv.ofBijective f bi
  let g := e.symm.toEmbedding
  have eq : g.trans p.f = Function.Embedding.subtype B := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  let R : Node (Subtype B) N :=
    { d := fun X => D.d (X.map g)
      growth := fun X => by simpa only [card_map] using D.growth (X.map g)
      symbols := by
        intro E
        obtain ⟨T,inst,S,bound,rep⟩ := D.symbols (E.map g)
        refine ⟨T,inst,S ∘ g,fun x hx => bound (g x) (mem_map.mpr ⟨x,hx,rfl⟩),?_⟩
        intro X sub
        rw [rep _ (map_subset_map.mpr sub)]
        apply congrArg Finset.card
        ext t
        simp only [mem_biUnion,mem_map,Function.comp_apply]
        constructor
        · rintro ⟨_,⟨x,hx,rfl⟩,ht⟩
          exact ⟨x,hx,ht⟩
        · exact fun ⟨x,hx,ht⟩ => ⟨_,⟨x,hx,rfl⟩,ht⟩ }
  refine ⟨⟨R,?_⟩⟩
  intro k x hx d
  apply p.table x hx (((univ.image x).subtype B).map g)
  rw [map_map,eq]
  exact hx.range.up_eq

theorem Numerical.column_iff :
    Laws M n N u ↔ Nonempty (Column M n N u) :=
  ⟨Numerical.column,fun ⟨q⟩ => Numerical.laws q.fiber⟩

end
end Transfer.Concrete

#print axioms Transfer.Concrete.Numerical.column_iff
#print axioms Transfer.Concrete.Column.closure_slice

