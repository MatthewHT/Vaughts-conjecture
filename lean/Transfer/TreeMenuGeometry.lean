/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeProfile
import Transfer.NodeConcreteGeometry

/-!
# Geometry of arbitrary fibres with numbered decorations

On a resolved set, the auxiliary binary comparison of a coloured tree
is forced by its numbers. In particular it gives the order of any of
its presentations by a legal finite diagram.
-/

namespace Transfer.DiagramTypes.Coding

open Finset _root_.Transfer.Tree Predimension.Amalgam Concrete.Menu Normal
open scoped Classical

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
    {V U I : Type} {F : Frame U I} {N : ℕ → ℕ} {B : Board U V Colour}
    (D : Numeric F N (C.menu.treeDiagrams V) B)
    {v : U} {X Y : Finset V}

include D

theorem tree_singleton (h : B.block v X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    B.rel Prod.snd v x y ↔ x ∈ B.close v {y} := by
  have sub : ({y} : Finset V) ⊆ X := singleton_subset_iff.mpr hy
  rw [D.closure _ _ (((D.valid v).internal X h).mono sub),(D.valid v).closure h sub]
  let a : ↥X := ⟨x,hx⟩
  let b : ↥X := ⟨y,hy⟩
  have e : Subtype.val ∘ pair a b = pair x y := by
    funext i
    simp only [Function.comp_apply,pair]
    split <;> rfl
  have r := C.menu.reads_pair ((D.valid v).entry X h).allowed a b
  change (B.code v 1 (Subtype.val ∘ pair a b)).2 ↔ _ at r
  rw [e] at r
  exact r

theorem tree_numbering (h : B.block v X) :
    ∃ (d : DiagramTypes.Entry c) (f : Fin d.val.n → V),
      (∀ x, x ∈ X ↔ ∃ i, f i = x) ∧
      (∀ i j, B.rel Prod.snd v (f i) (f j) ↔ d.val.r i j) := by
  obtain ⟨k,b,x,T⟩ := ((D.valid v).entry X h).allowed.1
  obtain ⟨d,_,rfl,rfl⟩ := C.mem_list.mp T.mem
  have atX (i) := (T.rng _).mpr ⟨i,rfl⟩
  have table (m a) (g : Fin (m+1) → Fin d.val.n) :
      tags (B.code v) m (x ∘ g) a ↔ C.menu.part (C.code d) a g :=
    T.placed m a g (fun i => ⟨_,atX (g i)⟩) (fun _ => rfl)
  refine ⟨d,x,T.rng,fun i j => ?_⟩
  have sub : ({x j} : Finset V) ⊆ X := singleton_subset_iff.mpr (atX j)
  rw [C.tree_singleton D h (atX i) (atX j),
    D.closure _ _ (((D.valid v).internal X h).mono sub),(D.valid v).closure h sub]
  change x i ∈ (C.menu.diagrams (F.level v - 1) V).span X
    (restrictCode (tags (B.code v)) X) {x j} ↔ _
  have eq := C.laws.span_eq T.inj T.rng T.mem table {j}
  rw [image_singleton] at eq
  have pos : x i ∈ (C.menu.span (C.code d) {j}).image x ↔
      i ∈ C.menu.span (C.code d) {j} := by
    constructor
    · intro hi
      obtain ⟨w,hw,e⟩ := mem_image.mp hi
      exact T.inj e ▸ hw
    · exact fun hi => mem_image_of_mem x hi
  rw [eq,pos,C.mem_span]
  simp only [C.rel_code,mem_singleton,forall_eq,Finset.singleton_nonempty,true_and]
  exact ⟨fun g => g j (entry_refl d j),fun r _ e => d.property.laws.2 _ _ _ r e⟩

theorem tree_geometry : Geometry B Prod.snd := by
  have mark {v X Y} (h : B.block v Y) (sub : X ⊆ Y) (ne : X.Nonempty) :
      B.block v (B.close v X) := by
    rw [D.closure _ _ (((D.valid v).internal _ h).mono sub)]
    exact (D.valid v).rules.parts _ h X sub ne
  have inside {v X Y} (h : B.block v Y) (sub : X ⊆ Y) : B.close v X ⊆ Y := by
    rw [D.closure _ _ (((D.valid v).internal _ h).mono sub)]
    exact Closure.minimal _ ((D.valid v).internal _ h) sub ((D.valid v).strong _ h)
  constructor
  · intro v X h
    rw [D.closure v X h]
    exact Closure.extensive _ h
  · exact fun h s e => mark h s e
  · intro v X h x hx
    obtain ⟨d,f,rng,ord⟩ := C.tree_numbering D h
    obtain ⟨i,rfl⟩ := (rng _).mp hx
    exact (ord i i).mpr (entry_refl d i)
  · intro v X h x hx y hy
    obtain ⟨d,f,rng,ord⟩ := C.tree_numbering D h
    obtain ⟨i,rfl⟩ := (rng _).mp hx
    obtain ⟨j,rfl⟩ := (rng _).mp hy
    exact fun ij ji => congrArg f (entry_anti d ((ord _ _).mp ij) ((ord _ _).mp ji))
  · intro v X h x hx y hy z hz
    obtain ⟨d,f,rng,ord⟩ := C.tree_numbering D h
    obtain ⟨i,rfl⟩ := (rng _).mp hx
    obtain ⟨j,rfl⟩ := (rng _).mp hy
    obtain ⟨k,rfl⟩ := (rng _).mp hz
    intro ij jk
    exact (ord i k).mpr (d.property.laws.2 _ _ _ ((ord i j).mp ij) ((ord j k).mp jk))
  · intro v X h x hx y hy
    obtain ⟨d,f,rng,ord⟩ := C.tree_numbering D h
    obtain ⟨i,rfl⟩ := (rng _).mp hx
    obtain ⟨j,rfl⟩ := (rng _).mp hy
    obtain ⟨k,hk,least⟩ := d.property.lub {i,j} (insert_nonempty _ _)
    refine ⟨f k,(rng _).mpr ⟨k,rfl⟩,(ord i k).mpr (hk i (by simp)),
      (ord j k).mpr (hk j (by simp)),?_⟩
    intro w hw
    obtain ⟨l,rfl⟩ := (rng _).mp hw
    intro il jl
    apply (ord k l).mpr
    apply least
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact (ord _ _).mp il
    · obtain rfl := mem_singleton.mp ht
      exact (ord _ _).mp jl
  · intro v X h
    obtain ⟨d,f,rng,ord⟩ := C.tree_numbering D h
    refine ⟨f d.val.root,(rng _).mpr ⟨_,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (rng _).mp hx
    exact (ord _ _).mpr (d.property.laws.1 i)
  · intro v X Y h k x hx y hy hY le
    exact inside k (singleton_subset_iff.mpr hY) ((C.tree_singleton D h hx hy).mp le)
  · intro v X h x hx
    have sub : ({x} : Finset V) ⊆ X := singleton_subset_iff.mpr hx
    have eq : X.filter (fun y => B.rel Prod.snd v y x) = B.close v {x} := by
      ext y
      rw [mem_filter]
      exact ⟨fun h' => (C.tree_singleton D h h'.1 hx).mp h'.2,
        fun h' => ⟨inside h sub h',(C.tree_singleton D h (inside h sub h') hx).mpr h'⟩⟩
    rw [eq]
    exact mark h sub (singleton_nonempty _)

end Transfer.DiagramTypes.Coding

#print axioms Transfer.DiagramTypes.Coding.tree_geometry
