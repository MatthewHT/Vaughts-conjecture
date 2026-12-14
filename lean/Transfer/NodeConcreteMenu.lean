/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteRead
import Transfer.DiagramMenu

/-!
# Exactness of the block tests for the enumerated catalogue

A restriction inside a larger block factors through any intermediate
block containing its vertex range. On labels this uses the occurrence
of every label in the list of the top vertex. This verifies the
cancellation requirement in the converse to the block tests.
-/

namespace Transfer.DiagramTypes
open Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}

/-- Factor one restriction through another with specified vertex map. -/
theorem Restriction.factor {b d e : Block σ}
    (p : Restriction e b) (q : Restriction d b)
    {g : Fin d.n → Fin e.n} (eq : ∀ i, p.vertex (g i) = q.vertex i) :
    ∃ r : Restriction d e, ∀ i, g i = r.vertex i := by
  let G : Fin d.n ↪ Fin e.n :=
    ⟨g,fun i j h => q.vertex.injective
      ((eq i).symm.trans ((congrArg p.vertex h).trans (eq j)))⟩
  have labels (a : Fin d.m) : ∃ t, p.label t = q.label a := by
    have h : q.label a ∈ (d.l d.root).map q.label :=
      List.mem_map.mpr ⟨a,d.full a,rfl⟩
    rw [q.lists,← eq,← p.lists] at h
    obtain ⟨t,_,ht⟩ := List.mem_map.mp h
    exact ⟨t,ht⟩
  choose l hl using labels
  let L : Fin d.m ↪ Fin e.m :=
    ⟨l,fun i j h => q.label.injective
      ((hl i).symm.trans ((congrArg p.label h).trans (hl j)))⟩
  have el : p.label ∘ L = q.label := funext hl
  refine ⟨⟨G,L,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i
    change e.r i (g d.root) ↔ ∃ j, g j = i
    rw [p.order,eq,q.down]
    exact ⟨fun ⟨j,h⟩ => ⟨j,p.vertex.injective ((eq j).trans h)⟩,
      fun ⟨j,h⟩ => ⟨j,(eq j).symm.trans (congrArg p.vertex h)⟩⟩
  · intro i j
    change d.r i j ↔ e.r (g i) (g j)
    rw [p.order,eq,eq,q.order]
  · intro i
    apply List.map_injective_iff.mpr p.label.injective
    change ((d.l i).map L).map p.label = (e.l (g i)).map p.label
    rw [List.map_map,el,q.lists,p.lists,eq]
  · rw [q.atoms,p.atoms]
    change _ = (pull b.atoms.1 (p.label ∘ L),pull b.atoms.2 (p.label ∘ L))
    rw [el]

namespace Coding
variable (C : Coding c) {n k m r a b d : ℕ}

theorem part_cancel {f : Fin m → Fin k} {g : Fin r → Fin m}
    (hf : C.menu.part b a f) :
    C.menu.part b d (f ∘ g) ↔ C.menu.part a d g := by
  refine ⟨?_,C.part_comp hf⟩
  intro hg
  obtain ⟨B,E,ek,em,rfl,rfl,p,hp⟩ := hf
  obtain ⟨B',D,_,er,he,rfl,q,hq⟩ := hg
  obtain rfl := C.code.injective he
  subst k m r
  apply (C.part_code E D g).mpr
  exact p.factor q (fun i => (hp (g i)).symm.trans (hq i))

/-- Reordering the vertices gives a symbol at the same level. This
uses the full closure under restrictions of a level of the catalogue. -/
theorem renumber {f : Fin m → Fin k} (hb : (k,b) ∈ C.menu.list n)
    (hf : Function.Bijective f) : ∃ a, C.menu.part b a f := by
  obtain ⟨B,_,rfl,rfl⟩ := C.mem_list.mp hb
  obtain ⟨x,U,ok,⟨p⟩⟩ := B.property
  let i : Fin m ↪ Fin B.val.n := ⟨f,hf.1⟩
  let v := i.trans p.vertex
  have range (u) : U.r u U.top ↔ ∃ j, v j = u := by
    rw [p.vertices]
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨j,rfl⟩ := hf.2 a
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨i j,rfl⟩
  obtain ⟨A,q,e,hq⟩ := number c ok v range
  obtain ⟨j,hj,_⟩ := Presents.factorsBelow (D := U) (u := U.top) (hu := U.finite)
    q p (fun _ h => h) (fun _ h => h)
  refine ⟨C.code A,B,A,rfl,e,rfl,rfl,j,?_⟩
  intro z
  exact p.vertex.injective ((hq z).symm.trans (hj z).symm)

theorem exact_menu : C.menu.Exact where
  toLaws := C.laws
  listed := fun h p => C.part_list h p
  cancel := fun hf => C.part_cancel hf
  renumber := fun h e => C.renumber h e

open Concrete

/-- Exact characterization of the full first-order block scheme for the
actual menu of finite admissible diagrams. -/
theorem blocks_iff {M : Concrete.Model} (t : TreeLevel M n) :
    C.menu.Blocks M n ↔
      (∀ k d, Menu.Domain M n k d) ∧
      (∀ k b (x : Fin k → ℕ), block M n x b → Located M n x) ∧
      ∀ u, ∃ q : Column M n (C.menu.N n) u,
        Predimension.Amalgam.Decorated (C.menu.diagrams n ℕ) q.D
          (numbered M n u) (tags M n) :=
  Menu.blocks_iff t C.exact_menu

theorem reading_iff {M : Concrete.Model} (t : TreeLevel M n) :
    C.menu.Blocks M n ↔ (∀ k d, Menu.Domain M n k d) ∧
      ∃ P : ∀ u, C.menu.Reading M n u, Menu.Reading.Interprets P :=
  Menu.Reading.iff_blocks t C.exact_menu (fun h => C.part_injective h)

end Coding
end
end Transfer.DiagramTypes

#print axioms Transfer.DiagramTypes.Coding.exact_menu
#print axioms Transfer.DiagramTypes.Coding.blocks_iff

#print axioms Transfer.DiagramTypes.Coding.reading_iff

