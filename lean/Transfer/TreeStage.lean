/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeAmalgam
import Transfer.Realization
import Transfer.Joint

/-!
# Preservation of the original path under countable amalgamation

A step attaches one finite tree. It can add infinitely many names in an
ambient carrier only if the other side already owned them. Finiteness of
the added tree alone suffices to bound the levels of all new path points.
The image of an old representative on a path edge is fixed, including
the case of an absent image. These facts make it possible to recover the
given diagram in the limit, even if new representatives survive.
-/

open Finset Audit.Ideals
open scoped Classical

namespace Transfer.Tree
noncomputable section

universe u
variable {U V I : Type} {K : ℕ → Type u} {F : Frame U I}

/-- Properties of a stage extension that are needed on the distinguished
path. No restriction on the number of points added to each fibre. -/
structure Stage (F : Frame U I) (B C : Board U V K) : Prop where
  nodes : ∀ v, B.node v → C.node v
  points : ∀ v x, B.point v x → C.point v x
  oldEdge : ∀ v x, B.Edge F v → B.point (F.parent v) x → C.edge v x = B.edge v x
  bounded : ∃ h, ∀ v, h ≤ F.level v → ∀ x, C.point v x → B.point v x

theorem Merge.stage {S : Bool → Board U V K} (M : Merge S)
    {d : Bool → Table U V I} (g : Compatible F S d) (ok : (S false).Valid F)
    (finite : {v | (S false).node v}.Finite) :
    Stage F (S true) (M.board F) where
  nodes _ h := ⟨true,h⟩
  points _ _ h := ⟨true,h⟩
  oldEdge _ _ he hx := M.on_edge g he hx
  bounded := by
    let h := finite.toFinset.sup F.level
    refine ⟨h+1,?_⟩
    rintro v hv x ⟨b,hx⟩
    cases b with
    | true => exact hx
    | false =>
      have hl : F.level v ≤ h := Finset.le_sup (f := F.level)
        (finite.mem_toFinset.mpr (ok.support hx))
      omega

/-- Edges along a path already included at stage zero. For positive
levels we permit a shift by one from the convention with level-zero
root. -/
structure Chain (F : Frame U I) (K : ℕ → Type u) (V : Type) where
  stages : ℕ → Board U V K
  valid : ∀ n, (stages n).Valid F
  step : ∀ n, Stage F (stages n) (stages (n+1))
  path : ℕ → U
  starts : ∀ n, (stages 0).node (path n)
  level : ∀ n, n ≤ F.level (path n)
  parent : ∀ n, F.parent (path (n+1)) = path n

variable (C : Chain F K V)
namespace Chain

theorem nodes (s n : ℕ) : (C.stages s).node (C.path n) := by
  induction s with
  | zero => exact C.starts n
  | succ s ih => exact (C.step s).nodes _ ih

theorem edge (s n : ℕ) : (C.stages s).Edge F (C.path (n+1)) :=
  ⟨C.nodes _ _,Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (C.level _)⟩

theorem included {s t : ℕ} (le : s ≤ t) {n x}
    (h : (C.stages s).point (C.path n) x) : (C.stages t).point (C.path n) x := by
  induction le with
  | refl => exact h
  | @step t _ ih => exact (C.step t).points _ _ ih

theorem stable {s t : ℕ} (le : s ≤ t) {n x}
    (h : (C.stages s).point (C.path n) x) :
    (C.stages t).edge (C.path (n+1)) x = (C.stages s).edge (C.path (n+1)) x := by
  induction le with
  | refl => rfl
  | @step t ht ih =>
    exact ((C.step t).oldEdge _ _ (C.edge t n)
      (by rw [C.parent]; exact C.included ht h)).trans ih

/-- A directed-union reading of the path edges. Each named representative
has an owner at some finite stage. A defined edge is witnessed at one
stage. Conversely every edge recorded at a stage is seen in the union. -/
structure Limit {J X : Type} [Preorder J] (D : Joint.Data J X) where
  name : X → V
  separate : ∀ x y, D.level x = D.level y → name x = name y → x = y
  appears : ∀ x, ∃ s, (C.stages s).point (C.path (D.level x)) (name x)
  edge : ∀ x y, D.level y = D.level x + 1 →
    (D.edge x = some y ↔ ∃ s, (C.stages s).point (C.path (D.level x)) (name x) ∧
      (C.stages s).edge (C.path (D.level x+1)) (name x) = some (name y))

namespace Limit
variable {C} {J X : Type} [Preorder J] {D : Joint.Data J X} (L : C.Limit D)

theorem at_stage {s x y} (h : (C.stages s).point (C.path (D.level x)) (L.name x))
    (ex : D.edge x = some y) :
    (C.stages s).edge (C.path (D.level x+1)) (L.name x) = some (L.name y) := by
  obtain ⟨t,ht,e⟩ := (L.edge x y (D.nextLevel ex)).mp ex
  exact (C.stable (Nat.le_max_left s t) h).symm.trans
    ((C.stable (Nat.le_max_right s t) ht).trans e)

theorem forward {s x y} (h : (C.stages s).point (C.path (D.level x)) (L.name x))
    (ex : D.edge x = some y) :
    (C.stages s).point (C.path (D.level y)) (L.name y) := by
  rw [D.nextLevel ex]
  exact (C.valid s).next (C.edge s (D.level x)) (by rw [C.parent]; exact h)
    (L.at_stage h ex)

def birth (x : D.Rep) := Nat.find (L.appears x.val)

theorem born (x : D.Rep) :
    (C.stages (L.birth x)).point (C.path (D.level x.val)) (L.name x.val) :=
  Nat.find_spec (L.appears x.val)

theorem earlier (x : D.Rep) : L.birth (D.step x) ≤ L.birth x :=
  Nat.find_min' (L.appears (D.step x).val) (L.forward (L.born x) (D.step_eq x))

end Limit

def height (C : Chain F K V) : ℕ → ℕ
  | 0 => 0
  | s+1 => (C.step s).bounded.choose

namespace Limit
variable {C} {J X : Type} [Preorder J] {D : Joint.Data J X} (L : C.Limit D)

/-- At a level beyond all the new nodes of the birth stage, the successor
of a surviving representative was already present at an earlier stage. -/
theorem drop (x : D.Rep) (pos : 0 < L.birth x)
    (high : C.height (L.birth x) ≤ D.level x.val) :
    L.birth (D.step x) < L.birth x := by
  have h := L.forward (L.born x) (D.step_eq x)
  cases e : L.birth x with
  | zero => omega
  | succ s =>
    rw [e] at high h
    have bound : C.height (s+1) ≤ F.level (C.path (D.level (D.step x).val)) :=
      (high.trans (by rw [D.nextLevel (D.step_eq x)]; exact Nat.le_succ _)).trans (C.level _)
    have old := (C.step s).bounded.choose_spec _ bound _ h
    exact Nat.lt_succ_of_le (Nat.find_min' (L.appears _) old)

end Limit
end Chain

open Realization

variable {J X A : Type} [Preorder J] [SemilatticeSup A]
  {D : Joint.Data J X} {H : Ideals A} {B : Lists H.parts} {p : Path B}

/-- The initial configuration consists of copies of the whole diagram
with identity transports. Only the finite principal ideals listed at
the given level have to be checked for preservation. -/
structure Seed (L : C.Limit D) (p : Path B) where
  loc : ℕ → A → X
  time : ∀ n x, D.level (loc n x) = n
  inj : ∀ n, Function.Injective (loc n)
  starts : ∀ n x, (C.stages 0).point (C.path n) (L.name (loc n x))
  initial : ∀ x, (C.stages 0).point (C.path (D.level x)) (L.name x) →
    ∃ a, loc (D.level x) a = x
  map : ∀ n x, (C.stages 0).edge (C.path (n+1)) (L.name (loc n x)) = some (L.name (loc (n+1) x))
  blocks : ∀ n a, p.IsBlock n (H.down a) → D.block ((H.down a).image (loc n))
  top : ∀ n a, p.IsBlock n (H.down a) → ∀ x ∈ H.down a,
    D.le ((H.down a).image (loc n)) (loc n x) (loc n a)

namespace Seed

variable {C} {L : C.Limit D} (Z : Seed C L p)

theorem next (n : ℕ) (a : A) : D.edge (Z.loc n a) = some (Z.loc (n+1) a) := by
  apply (L.edge _ _ (by rw [Z.time,Z.time])).mpr
  rw [Z.time]
  exact ⟨0,Z.starts n a,Z.map n a⟩

def original (n : ℕ) (a : A) : D.Rep :=
  ⟨Z.loc n a,fun j => Z.loc (n+j) a,rfl,fun j => Z.next (n+j) a⟩

theorem identity (n : ℕ) (a : A) : D.step (Z.original n a) = Z.original (n+1) a :=
  Subtype.ext (Option.some.inj ((D.step_eq _).symm.trans (Z.next n a)))

def piece {n a} (h : p.IsBlock n (H.down a)) : D.Continuing :=
  ⟨(H.down a).image (Z.loc n),Z.blocks n a h,by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (Z.original n x).property⟩

theorem member {n a} (h : p.IsBlock n (H.down a)) (y : D.Rep) :
    D.system.mem (Z.piece h) y ↔ ∃ x ∈ H.down a, Z.original n x = y := by
  constructor
  · intro hy
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hy
    exact ⟨x,hx,Subtype.ext he⟩
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

theorem greatest (o : D.LocalOrders) {n a} (h : p.IsBlock n (H.down a)) :
    D.system.top (Z.piece h) = Z.original n a := by
  let b := Z.piece h
  have ha : D.system.mem b (Z.original n a) :=
    (Z.member h _).mpr ⟨a,H.mem.mpr le_rfl,rfl⟩
  apply (D.orderedBlocks o).antisymm b _ _ (D.system.topMem b) ha
  · obtain ⟨x,hx,he⟩ := (Z.member h _).mp (D.system.topMem b)
    rw [← he]
    exact Z.top n a h x hx
  · exact D.system.toTop b _ ha

def extension (o : D.LocalOrders) : Realization.Extension p D.system where
  original := Z.original
  level n x := Z.time n x
  injective n _ _ h := Z.inj n (congrArg Subtype.val h)
  identity := Z.identity
  birth := L.birth
  height := C.height
  initial := by
    intro x h
    have hs := L.born x
    rw [h] at hs
    obtain ⟨a,ha⟩ := Z.initial x.val hs
    exact ⟨a,Subtype.ext ha⟩
  earlier := L.earlier
  drop := L.drop
  retained n a h := ⟨Z.piece h,Z.greatest o h,Z.member h⟩

theorem decoded (o : D.LocalOrders) :
    ∃ e : A ≃ D.system.Decoded, (∀ a b, D.system.below (e a) (e b) ↔ a ≤ b) ∧
      ∀ n x, D.system.cls (Z.original n x) = e x :=
  (Z.extension o).decoded

end Seed
end
end Transfer.Tree

#print axioms Transfer.Tree.Merge.stage
#print axioms Transfer.Tree.Chain.Limit.drop
#print axioms Transfer.Tree.Seed.decoded

