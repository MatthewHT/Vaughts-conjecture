/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRealize

/-!
# Preserving the background entries of the tuple tables

On tuples not contained in a block the concrete language has no
local order to read. We keep the background values fixed there. The
stage invariant is stated on all names, even names not yet present.
Consequently the fallback on a mixed tuple in the amalgam already
has the required value.
-/

namespace Transfer.Tree
open Finset Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

universe u v
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {test : K 1 → Prop} {X Y Z : Configuration F N J test}

def Board.Covered (B : Board U V K) (v : U) {k : ℕ} (x : Fin (k+1) → V) :=
  ∃ W, B.block v W ∧ ∀ i, x i ∈ W

/-- Only values on the support of the finite response are used. -/
structure Follows (X : Configuration F N J test) (base : TupleCode V K) : Prop where
  pos : ∀ v x, X.board.point v x → 0 < F.level v
  off : ∀ v k (x : Fin (k+1) → V), (∀ i, X.board.point v (x i)) →
    ¬ X.board.Covered v x → X.board.code v k x = base k x

/-- Global invariant maintained by the old side of the chain. -/
structure Default (X : Configuration F N J test) (base : TupleCode V K) : Prop where
  pos : ∀ v x, X.board.point v x → 0 < F.level v
  off : ∀ v k (x : Fin (k+1) → V), ¬ X.board.Covered v x → X.board.code v k x = base k x

variable {base : TupleCode V K}

theorem Default.follows (h : Default X base) : Follows X base :=
  ⟨h.pos,fun v k x _ => h.off v k x⟩

theorem Default.same (h : Default X base)
    (pt : Y.board.point = X.board.point) (bk : Y.board.block = X.board.block)
    (cd : Y.board.code = X.board.code) : Default Y base := by
  constructor
  · rw [pt]; exact h.pos
  · unfold Board.Covered
    rw [bk,cd]
    exact h.off

namespace Job
variable (j : Job F N J test)

variable [Countable V]

/-- A fresh response forms a finite span over the named base. The
nontrivial extension step is exactly numerical tree amalgamation. -/
theorem attach_default (h : j.Supply Z) (g : Z.Grown X) (b : j.base.Sub X)
    (old : Default X base) (good : ∀ R, j.response R → Follows R base)
    (up : ∀ i : I, ∃ k, i < k) :
    ∃ Y, Z.Grown Y ∧ X.Step Y ∧ Default Y base ∧ j.Solved Y := by
  obtain ⟨R,hr,sm,br,overlap⟩ := j.choose_fresh h g b
  let S : Bool → Configuration F N J test := fun a => if a then X else R
  have a : Span j.base.num (fun i => (S i).num) j.base.d (fun i => (S i).d) := by
    refine ⟨?_,fun v => overlap (.inl v),fun v x => overlap (.inr (v,x)),
      j.small.nodes,j.small.fibres⟩
    intro i
    cases i
    · exact br
    · exact b
  obtain ⟨M,Q,f,ok,geo,leg,st,cp⟩ := a.attachment (fun i => (S i).valid)
    (fun i => (S i).geom) (fun i => (S i).legal) up sm.nodes
  let Y : Configuration F N J test := ⟨M.board F,f,Q,ok,geo,leg⟩
  have xy : X.Sub Y := cp true
  have yr : ∀ w, Y.uses w → X.uses w ∨ R.uses w := by
    rintro (v | ⟨v,x⟩) ⟨i,hx⟩
    · cases i
      · exact Or.inr hx
      · exact Or.inl hx
    · cases i
      · exact Or.inr hx
      · exact Or.inl hx
  have sides (i) : Follows (S i) base := by
    cases i
    · exact good R hr
    · exact old.follows
  have defY : Default Y base := by
    constructor
    · rintro v x ⟨i,hx⟩
      exact (sides i).pos v x hx
    · intro v k x uncovered
      have no (i) : ¬ (S i).board.Covered v x := by
        rintro ⟨W,hb,hx⟩
        exact uncovered ⟨W,⟨i,hb⟩,hx⟩
      by_cases hm : ∃ i, ∀ l, (S i).board.point v (x l)
      · obtain ⟨i,hi⟩ := hm
        exact ((cp i).codes v k x hi).trans ((sides i).off v k x hi (no i))
      · exact (M.fallback F v k x hm).trans (old.off v k x (no true))
  refine ⟨Y,⟨g.sub.trans xy,?_⟩,⟨xy,st⟩,defY,R,hr,cp false⟩
  apply (g.extra.union sm).subset
  rintro w ⟨hw,hz⟩
  exact (yr w hw).imp (fun x => ⟨x,hz⟩) id


end Job

variable {t : ℕ → I} {ι : Type v}
  {A : Configuration (listFrame t) N J test}
  {jobs : ι → Job (listFrame t) N J test}

namespace Run

structure Normal (R : Run jobs A) (base : TupleCode V K) : Prop where
  records : ∀ i, Default (R.data i) base
  child : ∀ v n, ∃ i, n ≤ i ∧ ((R.data i).board.node v →
    ∃ k, (R.data (i+1)).board.node (k::v))

theorem build_normal [Countable ι] [Countable V]
    (child : ∀ X, A.Grown X → ∀ v : List ℕ, ∃ Y, A.Grown Y ∧ X.Step Y ∧
      Y.board.point = X.board.point ∧ Y.board.block = X.board.block ∧
      Y.board.code = X.board.code ∧ (X.board.node v → ∃ i, Y.board.node (i::v)))
    (start : Default A base) (up : ∀ i : I, ∃ k, i < k)
    (supply : ∀ i, (jobs i).Supply A)
    (good : ∀ i X, (jobs i).response X → Follows X base) :
    ∃ R : Run jobs A, R.Normal base := by
  let State := {X : Configuration (listFrame t) N J test // A.Grown X ∧ Default X base}
  let Input := ι ⊕ List ℕ
  let satisfies (i : Input) (X Y : State) : Prop :=
    match i with
    | .inl j => (jobs j).Meets X.val Y.val
    | .inr v => X.val.board.node v → ∃ k, Y.val.board.node (k::v)
  have move (i : Input) (X : State) : ∃ Y : State, X.val.Step Y.val ∧ satisfies i X Y := by
    rcases i with j | v
    · by_cases need : (jobs j).base.Sub X.val
      · obtain ⟨Y,g,h,d,k⟩ := (jobs j).attach_default (supply j) X.property.1 need
          X.property.2 (good j) up
        exact ⟨⟨Y,g,d⟩,h,fun _ => k⟩
      · exact ⟨X,X.val.idle,fun k => (need k).elim⟩
    · obtain ⟨Y,g,h,p,b,c,k⟩ := child _ X.property.1 v
      exact ⟨⟨Y,g,X.property.2.same p b c⟩,h,k⟩
  obtain ⟨f,hits⟩ := Generic.Catalogue.schedule (ι ⊕ List ℕ)
  have step (n : ℕ) (X : State) : ∃ Y : State, X.val.Step Y.val ∧
      ∀ i, f n = some i → satisfies i X Y := by
    cases eq : f n with
    | none => exact ⟨X,X.val.idle,fun _ e => nomatch e⟩
    | some i =>
      obtain ⟨Y,g,h⟩ := move i X
      exact ⟨Y,g,fun _ e => Option.some.inj e ▸ h⟩
  let X : ℕ → State := Nat.rec ⟨A,A.start,start⟩ fun n s => (step n s).choose
  refine ⟨⟨fun n => (X n).val,rfl,fun n => (step n (X n)).choose_spec.1,?_⟩,
    fun n => (X n).property.2,?_⟩
  · intro j s
    obtain ⟨n,le,eq⟩ := hits (.inl j) s
    exact ⟨n,le,(step n (X n)).choose_spec.2 _ eq⟩
  · intro v s
    obtain ⟨n,le,eq⟩ := hits (.inr v) s
    exact ⟨n,le,(step n (X n)).choose_spec.2 _ eq⟩

namespace Normal
variable {R : Run jobs A} (h : R.Normal base)
  {P : Spine A} (B : R.Limit P)

include h in
theorem children (v) (hv : B.result.board.node v) :
    ∃ i, B.result.board.node (i::v) := by
  obtain ⟨s,hs⟩ := hv
  obtain ⟨k,le,go⟩ := h.child v s
  obtain ⟨i,hi⟩ := go ((R.increasing le).nodes v hs)
  exact ⟨i,(B.sub (k+1)).nodes _ hi⟩

include h in
theorem invariant : Default B.result base := by
  constructor
  · rintro v x ⟨s,hx⟩
    exact (h.records s).pos v x hx
  · intro v k x no
    have old (i) : ¬ (R.data i).board.Covered v x := by
      rintro ⟨W,hb,hx⟩
      exact no ⟨W,⟨i,hb⟩,hx⟩
    change (if has : ∃ i, ∀ j, (R.data i).board.point v (x j) then
      (R.data has.choose).board.code v k x else (R.data 0).board.code v k x) = _
    split <;> exact (h.records _).off v k x (old _)

end Normal
end Run
end
end Transfer.Tree

#print axioms Transfer.Tree.Run.build_normal
#print axioms Transfer.Tree.Run.Normal.invariant

