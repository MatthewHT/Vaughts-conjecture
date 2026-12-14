/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeSample
import Transfer.TreeDecorations

/-!
# Raw tables on the renamed vertices

A tuple jointly contained in a block has an order bit read from
singleton closure. The extra bits on remaining tuples are fixed by a
common background table.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Finset Predimension Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

variable {U V I : Type} {F : Frame U I} {D : Description}
  {y : D.Slots → Name U V} {v : U} {K : Menu} {z : Fin D.p → I}
  {M : Model} {n k : ℕ}

def joint (M : Model) (n a : ℕ) (x : Fin (k+1) → ℕ) :=
  ∃ B, numbered M n a B ∧ ∀ i, x i ∈ B

def readCode (a : K.Scene M) (n o : ℕ) (w : V → ℕ) (base : TupleCode V Colour) :
    TupleCode V Colour := fun k x =>
  if joint M n o (w ∘ x) then
    (Concrete.tags M n k (w ∘ x),
      w (x 0) ∈ Amalgam.Closure.close (a.column n o).D {w (x (Fin.last k))})
  else base k x

def readEdge (F : Frame U I) (M : Model) (f : ℕ → Name U V) (g : Name U V → ℕ)
    (v : U) (x : V) :=
  if 2 ≤ F.level v then
    (Scene.move M (F.level v-2) (g (.inl v)) (enc g (F.parent v) x)).bind (dec f)
  else none

def readTime (F : Frame U I) (M : Model) (u : ℕ → I) (g : Name U V → ℕ)
    (v : U) (W : Finset V) :=
  if h : ∃ p, deadline M (F.level v-1) (Scene.enumerate (W.image (enc g v))) p then
    u h.choose else F.t 0

def raw (F : Frame U I) (a : K.Scene M) (u : ℕ → I)
    (f : ℕ → Name U V) (g : Name U V → ℕ) (base : TupleCode V Colour) :
    LocalTables U V I Colour where
  count v W := (a.column (F.level v-1) (g (.inl v))).D.d
    ((W.image (enc g v)).subtype (Owned M (F.level v-1) (g (.inl v))))
  closure v W := unpack f
    (Amalgam.Closure.close (a.column (F.level v-1) (g (.inl v))).D (W.image (enc g v)))
  block v W := numbered M (F.level v-1) (g (.inl v)) (W.image (enc g v))
  code v := readCode a (F.level v-1) (g (.inl v)) (enc g v) base
  edge := readEdge F M f g
  deadline := readTime F M u g

variable [LinearOrder I]

namespace Sample
variable (s : Sample F K D z y) (base : TupleCode V Colour)

def diagram : LocalTables U V I Colour := raw F s.scene s.u s.f s.g base

def mark (v : U) (X : Finset V) :=
  Within (hasPoint y v) X ∧ numbered s.M (F.level v-1) (s.home v) (s.push v X)

def board : Board U V Colour where
  node := hasNode y
  point := hasPoint y
  block := s.mark
  close v := Amalgam.Closure.close (s.fibre v)
  edge := readEdge F s.M s.f s.g
  code := (s.diagram base).code

def time := readTime F s.M s.u s.g

theorem mark_on {X} (h : s.mark v X) {k} {x : Fin (k+1) → V}
    (hx : ∀ i, x i ∈ X) :
    joint s.M (F.level v-1) (s.home v) (s.name v ∘ x) :=
  ⟨_,h.2,fun i => mem_image_of_mem _ (hx i)⟩

theorem code_here {X} (h : s.mark v X) (k) (x : Fin (k+1) → V) (hx : ∀ i, x i ∈ X) :
    ((s.board base).code v k x).1 = Concrete.tags s.M (F.level v-1) k (s.name v ∘ x) ∧
      (((s.board base).code v k x).2 ↔
        x 0 ∈ Amalgam.Closure.close (s.fibre v) {x (Fin.last k)}) := by
  change (readCode s.scene (F.level v-1) (s.home v) (s.name v) base k x).1 = _ ∧
    ((readCode s.scene (F.level v-1) (s.home v) (s.name v) base k x).2 ↔ _)
  rw [readCode,ite_eq_left (s.mark_on h hx)]
  refine ⟨rfl,?_⟩
  have last : Within (hasPoint y v) {x (Fin.last k)} :=
    h.1.mono (singleton_subset_iff.mpr (hx _))
  have eq := s.closes last
  rw [show s.push v {x (Fin.last k)} = {s.name v (x (Fin.last k))} from image_singleton _ _] at eq
  change s.name v (x 0) ∈ Amalgam.Closure.close (s.column v).D
      {s.name v (x (Fin.last k))} ↔ _
  rw [← eq]
  exact s.member_of (Amalgam.Closure.within _ _) (h.1 _ (hx _))

def numeric (laws : K.Laws) :
    Numeric F K.scale (K.treeDiagrams V) (s.board base) where
  D v := s.fibre v
  valid v := laws.decorated_pull (s.column v) (s.scene.blocks _) (s.scene.tree _)
    (s.injective v) (b := s.mark v) (fun _ => Iff.rfl) (s.fibre v)
    (fun _ => s.count) (fun _ => s.owned) (fun _ => s.closes)
    (s := (s.board base).code v) (fun _ h => s.code_here base h)
  closure _ _ _ := rfl

include base in
theorem listed {X} (h : s.mark v X) (laws : K.Laws) : X.Nonempty :=
  ((s.numeric base laws).valid v).nonempty X h

end Sample
end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.Sample.numeric

