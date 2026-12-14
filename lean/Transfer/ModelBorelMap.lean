/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelLists

/-!
# Transporting a map of vertex diagrams to their label limits

Suppose each principal diagram maps by a finite restriction into some
target ideal. These local maps then induce a single injective map of
label limits. If the vertex map is onto, so is the induced map, and
all the original relations are preserved.
-/

namespace Transfer.DiagramTypes.Principal

open Normal Function
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {V W : Type} [SemilatticeSup V] [SemilatticeSup W]
    {P : Principal c V} {Q : Principal c W}

structure LocalMap (P : Principal c V) (Q : Principal c W) where
  f : V → W
  onto : Surjective f
  parts : ∀ v, ∃ w, ∃ j : Restriction (P.d v).val (Q.d w).val,
    ∀ i, Q.vertex w (j.vertex i) = f (P.vertex v i)

namespace LocalMap
variable (G : P.LocalMap Q)

def target (v : V) := (G.parts v).choose
def part (v : V) : Restriction (P.d v).val (Q.d (G.target v)).val :=
  (G.parts v).choose_spec.choose

theorem vertex (v : V) (i) :
    Q.vertex (G.target v) ((G.part v).vertex i) = G.f (P.vertex v i) :=
  (G.parts v).choose_spec.choose_spec i

def value (v : V) : Fin (P.d v).val.m ↪ Q.Y :=
  (G.part v).label.trans (Q.put (G.target v))

theorem at_vertex (v : V) (i : Fin (P.d v).val.n) :
    ((P.d v).val.l i).map (G.value v) = Q.names (G.f (P.vertex v i)) := by
  rw [← G.vertex,← Q.lists,← (G.part v).lists,List.map_map]
  rfl

private theorem agree {A B : Type} {f g : A → B} {l : List A}
    (h : l.map f = l.map g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨e,h'⟩ := List.cons.inj h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact e
    · exact ih h' i hi

theorem restrict {u v : V} (h : u ≤ v) (a : Fin (P.d u).val.m) :
    G.value v (P.system.send h a) = G.value u a := by
  have e : ((P.d u).val.l (P.d u).val.root).map (G.value v ∘ (P.part h).label) =
      ((P.d u).val.l (P.d u).val.root).map (G.value u) := by
    rw [← List.map_map,(P.part h).lists,G.at_vertex,G.at_vertex,P.part_vertex]
  exact agree e a ((P.d u).val.full a)

def map : P.Y → Q.Y :=
  Quotient.lift (s := P.system.identify) (fun x => G.value x.1 x.2) (by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,h,g,eq⟩
    exact (G.restrict h a).symm.trans
      ((congrArg (G.value k) eq).trans (G.restrict g b)))

theorem map_put (v : V) (i : Fin (P.d v).val.m) : G.map (P.put v i) = G.value v i := rfl

theorem inj : Injective G.map := by
  intro x y h
  obtain ⟨⟨i,a⟩,rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨j,b⟩,rfl⟩ := Quotient.exists_rep y
  have f : i ≤ i ⊔ j := le_sup_left
  have g : j ≤ i ⊔ j := le_sup_right
  exact @Quotient.sound _ P.system.identify _ _
    ⟨_,f,g,(G.value _).injective ((G.restrict f a).trans (h.trans (G.restrict g b).symm))⟩

theorem names (v) : (P.names v).map G.map = Q.names (G.f v) := by
  rw [Principal.names,List.map_map]
  have e : G.map ∘ P.put v = G.value v := funext (G.map_put v)
  rw [e,G.at_vertex,P.root]

theorem surj : Surjective G.map := by
  intro y
  obtain ⟨w,hw⟩ := Q.covered y
  obtain ⟨v,rfl⟩ := G.onto w
  rw [← G.names] at hw
  obtain ⟨x,_,h⟩ := List.mem_map.mp hw
  exact ⟨x,h⟩

def equiv : P.Y ≃ Q.Y := Equiv.ofBijective G.map ⟨G.inj,G.surj⟩

theorem preserves [Nonempty V] : Preserves P.M Q.M G.equiv := by
  intro n r x
  choose u hu using fun i => P.system.covered (x i)
  obtain ⟨v,hv⟩ := (Set.finite_range u).bddAbove
  have atTop (i) : ∃ a, P.put v a = x i :=
    P.system.labels_mono (hv (Set.mem_range_self i)) (hu i)
  choose a ha using atTop
  have xe : x = P.put v ∘ a := (funext ha).symm
  have e := (P.atoms v).symm.trans (G.part v).atoms
  rw [Q.atoms] at e
  have t := congrFun (congrFun (congrFun (congrArg Prod.fst e) n) r) a
  rw [xe]
  exact iff_of_eq t

theorem preserves_all : Preserves P.M Q.M G.equiv := by
  cases isEmpty_or_nonempty V with
  | inr _ => exact G.preserves
  | inl _ =>
    intro n r x
    constructor
    · rintro ⟨v,_⟩
      exact isEmptyElim v
    · rintro ⟨w,_⟩
      obtain ⟨v,_⟩ := G.onto w
      exact isEmptyElim v

end LocalMap
end
end Transfer.DiagramTypes.Principal

#print axioms Transfer.DiagramTypes.Principal.LocalMap.preserves_all
