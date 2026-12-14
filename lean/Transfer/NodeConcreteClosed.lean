/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteSpine

/-!
# Strong closure of a finite set of representatives on the path

The least closed superset of the image in the next node is computed
inside a single numerical fibre. This remains least among selections
which may also contain nodes and representatives off the path.
-/

namespace Transfer.Concrete.Readout
open DiagramTypes Normal Finset VaughtChallenge PathLifting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c) (A : Input C.menu.theory)

open Predimension

def pathNames (T : Finset (actualPath C A).X) : Finset ℕ :=
  T.image (Subtype.val ∘ put C A)

theorem names_eq (T : Finset (actualPath C A).X) :
    let _ : LinearOrder (Skeleton.Value A.val.val) :=
      Skeleton.ordering (actualScene C A).skeleton.1
    (actualBranch C A).names T = pathNames C A T := by
  intro _
  have eq {V : Type} {s : Finset V} {f : V → ℕ} {d d' : DecidableEq ℕ} :
      @Finset.image V ℕ d f s = @Finset.image V ℕ d' f s := by
    rw [Subsingleton.elim d d']
  exact eq

theorem contains_raw {T : Finset (actualPath C A).X} {z : ℕ} :
    (spine C A).Contains (raw (put C A) T) z ↔ z ∈ pathNames C A T := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact mem_image.mpr ⟨x,hx,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨put C A x,⟨x,hx,rfl⟩,rfl⟩

theorem closed_raw (n : ℕ) (T : Finset (actualPath C A).X)
    (ht : ∀ x ∈ T, (actualPath C A).D.level x = n)
    (hs : Amalgam.Strong ((spine C A).col n ((spine C A).path (n+1))).D (pathNames C A T)) :
    (spine C A).Closed n (raw (put C A) T) := by
  let P := spine C A
  have own (a) (ha : P.Contains (raw (put C A) T) a) : owner A.val.val n a (P.path (n+1)) := by
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := ha
    rw [← ht x hx]
    exact put_owns C A x
  refine ⟨?_,?_,?_,?_⟩
  · exact T.finite_toSet.image (put C A)
  · rintro _ ⟨x,hx,rfl⟩
    exact (put_time C A _).trans (ht x hx)
  · intro x hx u hu
    exact Or.inl (P.unique hu (own _ ⟨x,hx,rfl⟩)).2
  · intro u k y hy ins hits
    apply ((P.col n u).strong hy).mpr
    by_cases eq : u = P.path (n+1)
    · subst u
      have he : univ.image y = pathNames C A T := by
        ext z
        rw [full_image,← contains_raw]
        exact ⟨by rintro ⟨i,rfl⟩; exact ins i,fun h => hits z h (own z h)⟩
      rwa [he]
    · have em : univ.image y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨i,_⟩ := (full_image _ _).mp hz
        exact eq (P.unique (hy.1 i) (own _ (ins i))).2
      rw [em]
      unfold Amalgam.Strong
      rw [show (∅ : Finset ℕ).subtype (Owned A.val.val n u) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun _ h => notMem_empty _ (mem_subtype.mp h)]
      exact (P.col n u).D.empty_strong

theorem closed_block (b : (actualPath C A).D.Continuing) :
    (spine C A).Closed ((actualPath C A).D.level ((actualPath C A).D.top b).val)
      (raw (put C A) b.val) := by
  let P := spine C A
  let a := actualScene C A
  let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
  let B := actualBranch C A
  obtain ⟨n,ht,hb⟩ := (show B.block b.val from b.property.1)
  have eq : (actualPath C A).D.level ((actualPath C A).D.top b).val = n :=
    ht _ ((actualPath C A).D.top_mem b)
  rw [eq]
  apply closed_raw C A n b.val ht
  have mark : numbered A.val.val n (P.path (n+1)) (B.names b.val) := hb
  obtain ⟨_,_,x,hx,he,es⟩ := mark
  rw [← names_eq,es]
  exact ((P.col n _).strong hx).mp ((a.blocks n).admitted (P.tree n) hx he).2.1

theorem forward_eq (n : ℕ) (T : Finset (actualPath C A).X)
    (ht : ∀ x ∈ T, (actualPath C A).D.level x = n) :
    pathNames C A ((actualPath C A).D.advance T) =
      Amalgam.Closure.close ((spine C A).col (n+1) ((spine C A).path (n+2))).D
        (Tree.out (Menu.Scene.move A.val.val n ((spine C A).path (n+2))) (pathNames C A T)) := by
  let a := actualScene C A
  let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
  let B := actualBranch C A
  rw [← names_eq,← names_eq]
  exact B.names_adv (n := n) (T := T) ht

theorem closed_forward (n : ℕ) (T : Finset (actualPath C A).X)
    (ht : ∀ x ∈ T, (actualPath C A).D.level x = n) :
    (spine C A).Closed (n+1) (raw (put C A) ((actualPath C A).D.advance T)) := by
  let a := actualScene C A
  let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
  let B := actualBranch C A
  apply closed_raw C A (n+1) ((actualPath C A).D.advance T) (B.nextSet (n := n) (T := T) ht)
  rw [forward_eq C A n T ht]
  exact Amalgam.Closure.strong _ _

open Menu.Scene in
theorem strong_selection {n u : ℕ} {B : (spine C A).U → Prop}
    (hb : (spine C A).Closed n B) :
    ∃ Z : Finset ℕ, (∀ z, z ∈ Z ↔ (spine C A).Contains B z ∧ owner A.val.val n z u) ∧
      Amalgam.Within (Owned A.val.val n u) Z ∧ Amalgam.Strong ((spine C A).col n u).D Z := by
  let P := spine C A
  let Z := (hb.1.toFinset.image Subtype.val).filter (Owned A.val.val n u)
  have spec (z) : z ∈ Z ↔ P.Contains B z ∧ owner A.val.val n z u := by
    simp only [Z,mem_filter,mem_image,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    rfl
  have loc : Amalgam.Within (Owned A.val.val n u) Z := fun z hz => ((spec z).mp hz).2
  refine ⟨Z,spec,loc,?_⟩
  have strong := hb.2.2.2 u (enumerate Z) (items loc)
    (fun i => ((spec _).mp (member _ i)).1)
    (fun z hz ho => each ((spec z).mpr ⟨hz,ho⟩))
  have s := ((P.col n _).strong (items loc)).mp strong
  rwa [enumeration] at s

theorem least (n : ℕ) (T : Finset (actualPath C A).X)
    (ht : ∀ x ∈ T, (actualPath C A).D.level x = n)
    (B : (spine C A).U → Prop) (hb : (spine C A).Closed (n+1) B)
    (e : ∀ x ∈ T, ∀ y, (actualPath C A).D.edge x = some y → B (put C A y)) :
    ∀ y ∈ (actualPath C A).D.advance T, B (put C A y) := by
  let P := spine C A
  let u := P.path (n+2)
  let a := actualScene C A
  obtain ⟨Z,spec,loc,s⟩ := strong_selection C A (u := u) hb
  have sub : Tree.out (Menu.Scene.move A.val.val n u) (pathNames C A T) ⊆ Z := by
    intro z hz
    obtain ⟨x,hx,he⟩ := Tree.mem_out.mp hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    have ho := a.target he
    refine (spec z).mpr ⟨?_,ho⟩
    let y : Raw C A := ⟨(n+1,z),ho⟩
    refine ⟨put C A y,e x hx' y ?_,rfl⟩
    apply (put_edge C A _ _).mpr
    rw [P.step_iff,put_time,ht _ hx']
    exact a.move_iff.mp he
  intro y hy
  have hz : (put C A y).val ∈ pathNames C A ((actualPath C A).D.advance T) :=
    mem_image.mpr ⟨y,hy,rfl⟩
  rw [forward_eq C A n T ht] at hz
  obtain ⟨x,hx,eq⟩ := ((spec _).mp (Amalgam.Closure.minimal _ loc sub s hz)).1
  exact (show x = put C A y from Subtype.ext eq) ▸ hx

end
end Transfer.Concrete.Readout
#print axioms Transfer.Concrete.Readout.closed_block
#print axioms Transfer.Concrete.Readout.closed_forward
#print axioms Transfer.Concrete.Readout.least
