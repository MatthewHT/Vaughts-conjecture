/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeAmalgamCover
import Transfer.NodeAmalgamUnion
import Transfer.TreeUnion

/-!
# Configurations on a path

A finite closed subconfiguration retains the local semilattices. A
finite attachment gives a stage step, and the chain assembled from such
steps has a numerical union with precisely the prescribed decorations.
-/

namespace Transfer.Tree
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u} {F : Frame U I}
  {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {A B : Board U V K} {d f : Table U V I} {test : K 1 → Prop}

theorem StrongCopy.preserved {P : Numeric F N J A} {Q : Numeric F N J B}
    (h : StrongCopy P Q d f) : Preserved F A B d f :=
  ⟨h.nodes,h.points,h.blocks,h.codes,h.closure,h.transport,h.deadlines⟩

theorem Numeric.extensive (P : Numeric F N J B) {v X} (h : B.In v X) : X ⊆ B.close v X := by
  rw [P.closure v X h]
  exact Closure.extensive (P.D v) h

theorem Selection.geometry {P : Numeric F N J B} (W : Selection P)
    (hb : B.Valid F) (g : Geometry B test) : Geometry W.board test where
  extensive {_ _} h := g.extensive (W.within h)
  part {_ _ _} b sub ne := ⟨g.part b.1 sub ne, b.2.mono (hb.inside b.1 sub)⟩
  refl {_ _} b := g.refl b.1
  antisymm {_ _} b := g.antisymm b.1
  trans {_ _} b := g.trans b.1
  join {_ _} b := g.join b.1
  greatest {_ _} b := g.greatest b.1
  overlap {_ _ _} b c := g.overlap b.1 c.1
  below {_ _} b z hz := ⟨g.below b.1 z hz, b.2.mono (filter_subset _ _)⟩

variable [LinearOrder I] [Countable V]

/-- Attaching one finite side is a bounded step, preserving the numerical
tables and the geometry needed to interpret the specified path. -/
theorem Span.attachment {S : Bool → Board U V K} {P₀ : Numeric F N J A}
    {P : ∀ a, Numeric F N J (S a)} {D : Bool → Table U V I}
    (h : Span P₀ P d D) (ok : ∀ a, (S a).Valid F) (geom : ∀ a, Geometry (S a) test)
    (legal : ∀ a, (S a).Legal F (D a)) (up : ∀ t : I, ∃ s, t < s)
    (finite : {v | (S false).node v}.Finite) :
    ∃ (M : Merge S) (Q : Numeric F N J (M.board F)) (g : Table U V I),
      (M.board F).Valid F ∧ Geometry (M.board F) test ∧ (M.board F).Legal F g ∧
      Stage F (S true) (M.board F) ∧ ∀ a, StrongCopy (P a) Q (D a) g := by
  have edge (a) : Edges (S a) F :=
    ⟨(ok a).support,(ok a).parent,(ok a).next,(ok a).map⟩
  obtain ⟨M,Q,g,valid,hd,keep⟩ := h.amalgamate edge legal up
  exact ⟨M,Q,g,valid,M.geometry h.compatible ok geom (fun _ _ hx => Q.extensive hx),
    hd,M.stage h.compatible (ok false) finite,keep⟩

/-- No further assumption on table values or numerical witnesses in the
limit is needed. The ordinary tree union acquires all these data. -/
theorem Chain.numerical {C : Chain F K V}
    {P : ∀ i, Numeric F N J (C.stages i)} {D : ℕ → Table U V I}
    (step : ∀ i, StrongCopy (P i) (P (i+1)) (D i) (D (i+1)))
    (geom : ∀ i, Geometry (C.stages i) test)
    (legal : ∀ i, (C.stages i).Legal F (D i)) :
    ∃ Q : Numeric F N J (Coherent.board C), (Coherent.board C).Valid F ∧
      Geometry (Coherent.board C) test ∧
      (Coherent.board C).Legal F (Coherent.table C D) ∧
      ∀ i, StrongCopy (P i) Q (D i) (Coherent.table C D) := by
  have H : Coherent C test D := ⟨geom,legal,fun i => (step i).preserved⟩
  have r : RawUnion F C.stages D (Coherent.board C) (Coherent.table C D) :=
    ⟨fun s => (H.preserved s).nodes,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun s => (H.preserved s).close,fun s => (H.preserved s).code,
      fun s => (H.preserved s).edge,fun s => (H.preserved s).times⟩
  obtain ⟨Q,copy⟩ := r.numeric step C.valid
  exact ⟨Q,H.valid,H.geometry,H.legal_union,copy⟩

omit [LinearOrder I] [Countable V] in
/-- A closed copy in an ambient board was already closed in every
intermediate strong board containing all its chosen nodes and points. -/
theorem StrongCopy.restrict {M : Board U V K} {g : Table U V I}
    {T : Numeric F N J A} {P : Numeric F N J B} {Q : Numeric F N J M}
    (t : StrongCopy T Q d g) (p : StrongCopy P Q f g)
    (nodes : ∀ v, A.node v → B.node v) (points : ∀ v x, A.point v x → B.point v x) :
    StrongCopy T P d f := by
  have inside {v X} (h : A.In v X) : B.In v X := fun x hx => points v x (h x hx)
  have edge {v} (e : A.Edge F v) : B.Edge F v := ⟨nodes _ e.1,e.2⟩
  have pending (v X) (h : A.In v X) : B.Pending v X ↔ A.Pending v X :=
    (p.pending v X (inside h)).symm.trans (t.pending v X h)
  exact ⟨nodes,points,fun v => Extension.of_closure (points v)
      (fun X h => ((p.numeric v).table X (inside h)).symm.trans ((t.numeric v).table X h))
      (fun _ h => ((p.numeric v).closure (inside h)).symm.trans ((t.numeric v).closure h)),
    fun v X h => (p.blocks v X (inside h)).symm.trans (t.blocks v X h),
    fun v X h => (p.closure v X (inside h)).symm.trans (t.closure v X h),
    fun v n x h => (p.codes v n x (fun i => points v _ (h i))).symm.trans (t.codes v n x h),
    fun v x e h => (p.transport v x (edge e) (points _ _ h)).symm.trans (t.transport v x e h),
    fun v X e h => (p.plus v X (edge e) (inside h)).symm.trans (t.plus v X e h),
    pending,fun v X h => (p.deadlines v X ((pending v X h.1).mpr h)).symm.trans
      (t.deadlines v X h)⟩

omit [LinearOrder I] [Countable V] in
/-- Finite closed copies in the direct limit arise already at a stage.
This includes finite copies with isolated vertices or empty fibres. -/
theorem Chain.eventual {C : Chain F K V}
    {P : ∀ i, Numeric F N J (C.stages i)} {D : ℕ → Table U V I}
    {Q : Numeric F N J (Coherent.board C)} {T : Numeric F N J A}
    (copies : ∀ i, StrongCopy (P i) Q (D i) f)
    (t : StrongCopy T Q d f) (ok : A.Valid F)
    (finite : {v | A.node v}.Finite) (fibres : ∀ v, {x | A.point v x}.Finite) :
    ∃ i, StrongCopy T (P i) d (D i) := by
  let S := {v : U | A.node v}
  have loc (v : S) :
      ∃ s, (C.stages s).node v.val ∧ ∀ x, A.point v.val x → (C.stages s).point v.val x := by
    obtain ⟨i,hi⟩ := t.nodes _ v.property
    have hx : (Coherent.board C).In v.val (fibres v.val).toFinset :=
      fun x h => t.points _ x ((fibres v.val).mem_toFinset.mp h)
    obtain ⟨j,hj⟩ := Coherent.finite hx
    exact ⟨max i j,Coherent.node (Nat.le_max_left i j) hi,fun x h =>
      Coherent.point (Nat.le_max_right i j) (hj x ((fibres v.val).mem_toFinset.mpr h))⟩
  choose k hk using loc
  let _ : Fintype S := finite.fintype
  let i := Finset.univ.sup k
  have le (v : S) : k v ≤ i := Finset.le_sup (f := k) (mem_univ v)
  refine ⟨i,t.restrict (copies i) ?_ ?_⟩
  · intro v h
    exact Coherent.node (le ⟨v,h⟩) (hk ⟨v,h⟩).1
  · intro v x h
    exact Coherent.point (le ⟨v,ok.support h⟩) ((hk ⟨v,ok.support h⟩).2 x h)

end
end Transfer.Tree

#print axioms Transfer.Tree.Span.attachment
#print axioms Transfer.Tree.Chain.numerical
#print axioms Transfer.Tree.Chain.eventual

