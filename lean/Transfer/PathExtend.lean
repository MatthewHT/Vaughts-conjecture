/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathPair

/-!
# Bounded extension while fixing both paths

Apply an ordinary finite extension only after adding all distinguished
nodes through the cut. Owner, order and transport comparisons together
give the full diagram, including the absence of outgoing images.
-/

namespace Transfer.Concrete.Spine
open Finset FO
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {M N : Model} {K : Menu} {P : Spine K M} {Q : Spine K N}
  {n k m a b : ℕ} {l r : ℕ → ℕ} {g : Pairs P Q}

namespace Compatible
variable (c : Compatible m g l r)
include c

theorem comparison {x y : Fin (k+1) → ℕ} (pairs : ∀ i, Graph m g (x i) (y i))
    (rep : ∀ i, mem M (.rep n) (x i)) :
    (val M n x = val N n y) ∧ (block M n x = block N n y) ∧
    (fun z => ∃ t, deadline M n x t ∧ l t = z) =
      (fun z => ∃ t, deadline N n y t ∧ r t = z) := by
  choose le u v hu hx hy _ using fun i => c.rep (pairs i) (rep i)
  have h := c.data n (le 0) (k+1) u v hu
  have ex : Subtype.val ∘ u = x := funext hx
  have ey : Subtype.val ∘ v = y := funext hy
  have k₁ := congrArg Facts.counts h
  have k₂ := congrArg Facts.blocks h
  have k₃ := congrArg Facts.times h
  simp only [facts,ex,ey] at k₁ k₂ k₃
  exact ⟨k₁,k₂,k₃⟩

theorem counts {x y : Fin k → ℕ} (h : ∀ i, Graph m g (x i) (y i)) {d : ℕ}
    (v : val M n x d) : val N n y d := by
  cases k with
  | zero => exact v
  | succ k =>
    obtain ⟨_,it⟩ := (P.rules.2.2 n).1.2.1 k d x v
    rwa [← (c.comparison h (fun i => (P.own (it.1 i)).1)).1]

theorem block_map {x y : Fin k → ℕ} (h : ∀ i, Graph m g (x i) (y i)) {d : ℕ}
    (v : block M n x d) : block N n y d := by
  cases k with
  | zero => exact False.elim v
  | succ k =>
    obtain ⟨_,_,st,_⟩ := (P.rules.2.2 n).1.2.2.1 _ _ _ v
    rwa [← (c.comparison h (fun i => (P.own (st.1.1 i)).1)).2.1]

theorem time_map {x y : Fin k → ℕ} (h : ∀ i, Graph m g (x i) (y i)) {t : ℕ}
    (v : deadline M n x t) : ∃ s, deadline N n y s ∧ r s = l t := by
  cases k with
  | zero => exact False.elim v
  | succ k =>
    obtain ⟨_,⟨_,it⟩,_⟩ := ((P.rules.2.2 n).2.1.1 _ x).1.mpr ⟨_,v⟩
    have eq := (c.comparison h (fun i => (P.own (it.1 i)).1)).2.2
    exact Eq.mp (congrFun eq (l t)) ⟨t,v,rfl⟩

omit c in
theorem find (h : P.Pick m (src g) a) : ∃ b, Graph m g a b :=
  graph_iff.mp h

omit c in
theorem back (h : Q.Pick m (dst g) b) : ∃ a, Graph m g a b := by
  obtain ⟨a,p⟩ := find (g := fun n y x => g n x y) h
  exact ⟨a,flip p⟩

omit c in
theorem graph_mem (h : Graph m g a b) :
    P.Pick m (src g) a ∧ Q.Pick m (dst g) b :=
  ⟨graph_iff.mpr ⟨_,h⟩,graph_iff.mpr ⟨_,flip h⟩⟩

theorem transfers {f : ℕ → ℕ} (act : ∀ a, P.Pick m (src g) a → Graph m g a (f a))
    {u : ℕ} (hu : P.Pick m (src g) u)
    {x : Fin k → ℕ} (hx : ∀ i, P.Pick m (src g) (x i))
    (full : ∀ a, P.Pick m (src g) a → owner M n a u → ∃ i, x i = a)
    (st : Strong M n (K.N n) u x) : Strong N n (K.N n) (f u) (f ∘ x) := by
  have it : Items N n (f u) (f ∘ x) := by
    refine ⟨fun i => c.own (act _ (hx i)) (act _ hu) (st.1.1 i),?_⟩
    intro i j h
    have e := flip (act _ (hx i))
    rw [show f (x i) = f (x j) from h] at e
    exact st.1.2 i j (c.symm.one e (flip (act _ (hx j))))
  by_cases le : n ≤ m
  · apply (c.right.1 n le).2.2.2 _ _ it
    · intro i
      exact (c.right.rep (Q.own (it.1 i)).1 (graph_mem (act _ (hx i))).2).2
    · intro b hb o
      obtain ⟨a,p⟩ := back (g := g) (Or.inr ⟨n,le,hb⟩)
      have h := (graph_mem p).1
      obtain ⟨i,rfl⟩ := full a h (c.symm.own (flip p) (flip (act u hu)) o)
      exact ⟨i,c.one (act _ h) p⟩
  apply (Q.closed_empty n).2.2.2 _ _ it
  · intro i
    exact False.elim (le (c.rep (act _ (hx i)) (P.own (st.1.1 i)).1).1)
  · rintro _ ⟨_,v,_⟩
    contradiction

theorem partial_map {f : ℕ → ℕ} (act : ∀ a, P.Pick m (src g) a → Graph m g a (f a))
    {w : ℕ → Prop} (e : Scale M N w)
    (inj : ∀ x y, mem N .value x → mem N .value y → r x = r y → x = y)
    (coh : ∀ t, mem M .value t → r (e.f t) = l t) :
    Partial K e (c.left.nodes ∪ c.left.reps) f := by
  have hit (a) (ha : a ∈ c.left.nodes ∪ c.left.reps) := act a (c.left.selected.mp ha)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb eq
    have s := flip (hit a ha)
    rw [eq] at s
    exact c.symm.one s (flip (hit b hb))
  · exact fun a ha _ ma => (c.node (hit a ha) ma).2
  · exact fun a ha b hb _ pa => c.par (hit a ha) (hit b hb) pa
  · exact fun a ha b hb _ oa => c.own (hit a ha) (hit b hb) oa
  · intro a ha b hb n t
    constructor
    · intro ec
      obtain ⟨s,ed,hs⟩ := c.symm.along (flip (hit a ha)) (flip (hit b hb)) ec
      exact ⟨s,ed,c.one (flip hs) (act s (graph_mem (flip hs)).1)⟩
    · rintro ⟨s,ed,rfl⟩
      obtain ⟨t,ec,ht⟩ := c.along (hit a ha) (hit b hb) ed
      rwa [← c.one ht (act s (graph_mem ht).1)]
  · intro n k x hx
    have h (i) := hit _ (hx i)
    refine ⟨fun _ => c.counts h,fun _ => ⟨c.block_map h,c.symm.block_map (fun i => flip (h i))⟩,?_⟩
    intro t
    constructor
    · intro d
      obtain ⟨s,hs,eq⟩ := c.symm.time_map (fun i => flip (h i)) d
      have ms := P.deadline_mem hs
      exact ⟨s,hs,inj _ _ (Q.deadline_mem d) (e.dom ms) (eq.symm.trans (coh _ ms).symm)⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨t,d,eq⟩ := c.time_map h hs
      have ms := P.deadline_mem hs
      rwa [← inj _ _ (Q.deadline_mem d) (e.dom ms) (eq.trans (coh _ ms).symm)]
  · intro u hu n k x hx full st
    exact c.transfers act (c.left.selected.mp hu) (fun i => c.left.selected.mp (hx i))
      (fun _ ha => full _ (c.left.selected.mpr ha)) st

/-- Apply the extension scheme after inserting the path as part of
the closed match. No new order parameters can alter the old match. -/
theorem at_cut (hn : sat N K.theory) {F : ℕ → P.U → Prop} (cut : P.Cut m F)
    (sub : ∀ i, i ≤ m → ∀ x, src g i x → F i x)
    (e : Scale M N (fun n => n ≤ m+1))
    (inj : ∀ x y, mem N .value x → mem N .value y → r x = r y → x = y)
    (coh : ∀ t, mem M .value t → r (e.f t) = l t) :
    ∃ T : Match K e, (∀ a, P.Pick m F a ↔ ∃ i, T.x i = a) ∧
      ∀ a b, Graph m g a b → ∃ i, T.x i = a ∧ T.y i = b := by
  let f (a) := if ha : P.Pick m (src g) a then (find ha).choose else 0
  have act (a) (ha : P.Pick m (src g) a) : Graph m g a (f a) := by
    unfold f
    rw [dite_eq_left ha]
    exact (find ha).choose_spec
  have inc : c.left.nodes ∪ c.left.reps ⊆ cut.nodes ∪ cut.reps := by
    intro a ha
    apply cut.selected.mpr
    rcases c.left.selected.mp ha with h | ⟨i,hi,x,hx,eq⟩
    · exact Or.inl h
    exact Or.inr ⟨i,hi,x,sub _ hi _ hx,eq⟩
  obtain ⟨T,dom,eq⟩ := Partial.extend (w := fun n => n ≤ m+1) P.toLocalModel hn
    ⟨Nat.zero_le _,fun le h => le.trans h⟩ c.left.selection cut.selection inc
    (c.partial_map act e inj coh)
  refine ⟨T,fun a => cut.selected.symm.trans (dom a),?_⟩
  intro a b h
  have ha := (graph_mem h).1
  rw [c.one h (act a ha)]
  exact eq a (c.left.selected.mpr ha)

end Compatible
end
end Transfer.Concrete.Spine
#print axioms Transfer.Concrete.Spine.Compatible.at_cut

