/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelLists
import Transfer.ModelBorelSemantic

/-!
# From the local block and edge tests to principal diagrams on the limit

The order and restriction tests only compare finite blocks at a single
level. The edge tests identify a continuing block with its successor.
If two classes of tops are comparable, advance the two blocks separately
until the smaller top is literally an element of the larger block. The
overlap rule gives inclusion there. Pulling the restriction across the
two edge identifications compares the original numbered diagrams.

This proves the compatibility needed to construct the label limit,
including the tests where the same vertex has several representatives.
-/

namespace Transfer.Joint.Data

open Audit.Ideals DiagramTypes Normal Function
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {I X : Type} [Preorder I] {D : Joint.Data I X}

/-- One numbering for each continuing block. All hypotheses compare
actual representatives within a level or on a single edge. -/
structure Decorated (D : Joint.Data I X) (c : Codes σ) where
  orders : D.LocalOrders
  subblocks : D.Subblocks
  d : D.Continuing → Entry c
  row : ∀ b, Fin (d b).val.n ↪ D.Rep
  mem : ∀ b x, D.system.mem b x ↔ ∃ i, row b i = x
  top : ∀ b, row b (d b).val.root = D.system.top b
  order : ∀ b i j, (d b).val.r i j ↔ D.system.localLE b (row b i) (row b j)
  part : ∀ b a, (∀ x, D.system.mem b x → D.system.mem a x) →
    ∃ f : Restriction (d b).val (d a).val, ∀ i, row a (f.vertex i) = row b i
  forward : ∀ b, ∃ f : Restriction (d b).val (d (D.system.up b)).val,
    ∀ i, row (D.system.up b) (f.vertex i) = D.system.step (row b i)
  backward : ∀ b, ∃ f : Restriction (d (D.system.up b)).val (d b).val,
    ∀ i, D.system.step (row b (f.vertex i)) = row (D.system.up b) i

namespace Decorated

variable (F : D.Decorated c)

abbrev lattice := (D.orderedBlocks F.orders).order

theorem active (b : D.Continuing) (i) : D.system.mem b (F.row b i) :=
  (F.mem b _).mpr ⟨i,rfl⟩

def Maps (b a : D.Continuing) : Prop :=
  ∃ f : Restriction (F.d b).val (F.d a).val,
    ∀ i, D.system.cls (F.row a (f.vertex i)) = D.system.cls (F.row b i)

theorem maps_local {b a : D.Continuing}
    (s : ∀ x, D.system.mem b x → D.system.mem a x) : F.Maps b a := by
  obtain ⟨f,h⟩ := F.part b a s
  exact ⟨f,fun i => congrArg _ (h i)⟩

theorem maps_trans {b a z : D.Continuing} (p : F.Maps b a) (q : F.Maps a z) :
    F.Maps b z := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  exact ⟨f.comp g (F.d z).property,fun i => (hg _).trans (hf i)⟩

theorem shifted (b : D.Continuing) (n : ℕ) :
    F.Maps b (walk D.system.up n b) ∧ F.Maps (walk D.system.up n b) b := by
  induction n with
  | zero =>
    have h : F.Maps b b := F.maps_local fun _ hx => hx
    exact ⟨h,h⟩
  | succ n ih =>
    let a := walk D.system.up n b
    obtain ⟨f,hf⟩ := F.forward a
    obtain ⟨g,hg⟩ := F.backward a
    constructor
    · exact F.maps_trans ih.1 ⟨f,fun i =>
        (congrArg D.system.cls (hf i)).trans (D.system.walk_cls 1 _)⟩
    · exact F.maps_trans ⟨g,fun i =>
        (D.system.walk_cls 1 _).symm.trans (congrArg D.system.cls (hg i))⟩ ih.2

theorem compare (b a : D.Continuing)
    (h : D.system.below (D.system.cls (D.system.top b)) (D.system.cls (D.system.top a))) :
    F.Maps b a := by
  obtain ⟨y,hy,hc⟩ := (D.system.whole_ideal a _).mpr h
  obtain ⟨i,j,hij⟩ := D.system.merged hc
  have hm := D.system.walk_mem i hy
  rw [hij] at hm
  refine F.maps_trans (F.shifted b j).1 (F.maps_trans (F.maps_local ?_) (F.shifted a i).2)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := D.system.walk_onto j b z hz
  exact D.system.overlap _ _ _ _ hz (D.system.walk_mem j (D.system.topMem b)) hm
    (D.system.walk_mono j hx (D.system.topMem b) (D.system.toTop b x hx))

include F in
theorem at_class (v : D.system.Decoded) :
    ∃ b, D.system.cls (D.system.top b) = v := by
  obtain ⟨b,⟨x,hx,rfl⟩,_⟩ := D.joint v v
  obtain ⟨a,ha⟩ := D.subblock_top F.orders F.subblocks b x hx
  exact ⟨a,congrArg _ ha⟩

def block (v : D.system.Decoded) := (F.at_class v).choose

theorem block_spec (v : D.system.Decoded) :
    D.system.cls (D.system.top (F.block v)) = v :=
  (F.at_class v).choose_spec

def verts (v : D.system.Decoded) : Fin (F.d (F.block v)).val.n ↪ D.system.Decoded where
  toFun i := D.system.cls (F.row (F.block v) i)
  inj' _ _ h := (F.row _).injective (D.system.faithful (F.active _ _) (F.active _ _) h)

def principal : @Principal R σ c D.system.Decoded F.lattice := by
  let _ : SemilatticeSup D.system.Decoded := F.lattice
  exact {
    d v := F.d (F.block v)
    vertex := F.verts
    vertices v u := by
      have e := D.system.whole_ideal (F.block v) u
      rw [F.block_spec] at e
      apply Iff.trans e.symm
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,rfl⟩ := (F.mem _ _).mp hx
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,F.active _ _,rfl⟩
    root v := (congrArg D.system.cls (F.top _)).trans (F.block_spec v)
    order v i j := (F.order _ _ _).trans
      ((D.orderedBlocks F.orders).local_iff (F.active _ _) (F.active _ _)).symm
    restrict {v w} h := F.compare _ _ (by rw [F.block_spec,F.block_spec]; exact h)
  }

end Decorated
end
end Transfer.Joint.Data

#print axioms Transfer.Joint.Data.Decorated.principal
