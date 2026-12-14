/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRealize

/-!
# Adjoining an empty child

Only the node predicate and the edge at the selected new child are
changed. In particular the numerical witnesses remain literally the
same, even for the empty fibre, as every configuration carries numerical
witnesses at all potential nodes.
-/

namespace Transfer.Tree.Configuration
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

universe u
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Diagrams V K} {test : K 1 → Prop}
  {Z X : Configuration F N J test}

private theorem emptyChild (g : Z.Grown X) (w : U)
    (hp : X.board.node (F.parent w)) (hw : ¬ X.board.node w) :
    ∃ Y, Z.Grown Y ∧ X.Step Y ∧ Y.board.point = X.board.point ∧
      Y.board.block = X.board.block ∧ Y.board.code = X.board.code ∧ Y.board.node w := by
  let B : Board U V K := { X.board with
    node := fun v => X.board.node v ∨ v = w
    edge := fun v => if v = w then fun _ => none else X.board.edge v }
  let Q : Numeric F N J B := ⟨X.num.D,X.num.valid,X.num.closure⟩
  have old {v} (hv : X.board.node v) : B.edge v = X.board.edge v := by
    have ne : v ≠ w := fun e => hw (e ▸ hv)
    exact ite_eq_right ne
  have none_at : B.edge w = fun _ => none := ite_eq_left rfl
  have plus {v} (hv : X.board.node v) (T) : B.plus v T = X.board.plus v T := by
    unfold Board.plus
    rw [old hv]
  have edges : Edges B F := by
    refine ⟨fun h => Or.inl (X.valid.support h),?_,?_,?_⟩
    · rintro v ⟨(hv|rfl),pos⟩
      · exact Or.inl (X.valid.parent ⟨hv,pos⟩)
      · exact Or.inl hp
    · rintro v x y ⟨(hv|rfl),pos⟩ hx e
      · rw [old hv] at e
        exact X.valid.next ⟨hv,pos⟩ hx e
      · rw [none_at] at e
        contradiction
    · rintro v W ⟨(hv|rfl),pos⟩ hb
      · have ok := X.valid.map ⟨hv,pos⟩ hb
        constructor <;> rw [old hv]
        · exact ok.closed
        · exact ok.target
        · exact ok.inj
        · exact ok.code
      · constructor <;> rw [none_at]
        · rintro ⟨x,hx⟩
          obtain ⟨_,y,e⟩ := mem_live.mp hx
          contradiction
        · rintro ⟨y,hy⟩
          obtain ⟨x,_,e⟩ := mem_out.mp hy
          contradiction
        · intro x _ y _ z e
          contradiction
        · intro n x y _ e
          have h : none = some (y 0) := e 0
          contradiction
  have geo : Geometry B test :=
    ⟨X.geom.extensive,X.geom.part,X.geom.refl,X.geom.antisymm,X.geom.trans,
      X.geom.join,X.geom.greatest,X.geom.overlap,X.geom.below⟩
  have leg : B.Legal F X.d := by
    refine ⟨X.legal.above,X.legal.mono,?_⟩
    intro v T he ht h
    obtain ⟨x,hx⟩ := h.2.1
    have hv : X.board.node v := X.valid.support (h.1 x hx)
    rw [plus hv] at h ⊢
    exact X.legal.forward ⟨hv,he.2⟩ ht h
  let Y : Configuration F N J test := ⟨B,X.d,Q,Q.board_valid edges,geo,leg⟩
  have xy : X.Sub Y :=
    ⟨fun _ h => Or.inl h,fun _ _ => id,fun _ => Extension.refl _,
      fun _ _ _ => Iff.rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl,
      fun _ x he _ => congrFun (old he.1) x,fun _ _ he _ => plus he.1 _,
      fun _ _ _ => Iff.rfl,fun _ _ _ => rfl⟩
  refine ⟨Y,⟨g.sub.trans xy,?_⟩,⟨xy,⟨xy.nodes,xy.points,xy.transport,
    ⟨0,fun _ _ _ => id⟩⟩⟩,rfl,rfl,rfl,Or.inr rfl⟩
  apply (g.extra.insert (Sum.inl w)).subset
  rintro (v | ⟨v,x⟩) ⟨hv,hz⟩
  · rcases hv with h | e
    · exact Or.inr ⟨h,hz⟩
    · exact Or.inl (congrArg Sum.inl e)
  · exact Or.inr ⟨hv,hz⟩

variable {t : ℕ → I} {Z X : Configuration (listFrame t) N J test}

/-- Provide a successor for every named parent, without changing any
fibre, including its tuple code on arguments outside that fibre. -/
theorem child (h : Room Z) (g : Z.Grown X) (v : List ℕ) :
    ∃ Y, Z.Grown Y ∧ X.Step Y ∧ Y.board.point = X.board.point ∧
      Y.board.block = X.board.block ∧ Y.board.code = X.board.code ∧
      (X.board.node v → ∃ i, Y.board.node (i::v)) := by
  by_cases hv : X.board.node v
  · obtain ⟨w,e,l,out,fr⟩ := h.child v _ g.extra
    have hp : X.board.node ((listFrame t).parent w) := e.symm ▸ hv
    have hw : ¬X.board.node w := fun a => fr ⟨a,out⟩
    obtain ⟨Y,gY,st,p,b,c,n⟩ := emptyChild g w hp hw
    refine ⟨Y,gY,st,p,b,c,fun _ => ?_⟩
    cases w with
    | nil =>
      change 0 = _ + 1 at l
      contradiction
    | cons i u =>
      change u = v at e
      exact ⟨i,e ▸ n⟩
  · exact ⟨X,g,X.idle,rfl,rfl,rfl,fun a => (hv a).elim⟩

end
end Transfer.Tree.Configuration

#print axioms Transfer.Tree.Configuration.child
