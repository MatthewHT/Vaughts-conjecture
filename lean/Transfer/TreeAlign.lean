/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePresentation

/-!
# Aligning finite tuple names in the numbered tree

A nonempty tuple with an owner uniquely determines the vertex.
A single transported point determines the child vertex and the level.
-/

namespace Transfer.Tree.Presentable.Encoding

open Concrete Concrete.Menu Configuration Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  {M : Concrete.Model} (E : Encoding Y M) {n k m r u s z : ℕ}
  {v w : List ℕ} {x : Fin k → ℕ} {a : Fin k → V} {b : Fin m → V}

theorem numbered_vertex (h : mem M (.node n) u) :
    ∃ v, Y.board.node v ∧ v.length = n ∧ E.number (.inl v) = u := by
  obtain ⟨kind,used,eq⟩ := E.node n u h
  cases e : E.slot u with
  | inl v =>
    rw [e] at kind used eq
    exact ⟨v,used,SortId.node.inj kind,eq⟩
  | inr p =>
    rw [e] at kind
    exact nomatch (show SortId.rep _ = .node _ from kind)

theorem locate_items (hk : 0 < k) (h : Items M n u x) :
    ∃ v, Y.board.node v ∧ v.length = n+1 ∧ E.number (.inl v) = u :=
  E.numbered_vertex (E.typed.support (n := 2) ⟨.owner n,rfl⟩
    ![x ⟨0,hk⟩,u] (h.1 ⟨0,hk⟩) 1)

theorem same_site {p q : V} (hp : Y.board.point v p) (hq : Y.board.point w q)
    (eq : E.number (.inr (v,p)) = E.number (.inr (w,q))) : v = w ∧ p = q := by
  have h : E.slot (E.number (.inr (v,p))) = .inr (v,p) := E.inverse _ hp
  rw [eq,E.inverse (.inr (w,q)) hq] at h
  exact Prod.mk.inj (Sum.inr.inj h.symm)

theorem align (hk : 0 < k) (ha : ∀ i, Y.board.point v (a i))
    (hb : ∀ j, Y.board.point w (b j))
    (sub : inside (fun i => E.number (.inr (v,a i))) (fun j => E.number (.inr (w,b j)))) :
    v = w ∧ univ.image a ⊆ univ.image b := by
  have hit (i) : ∃ j, v = w ∧ a i = b j := by
    obtain ⟨j,e⟩ := sub i
    exact ⟨j,E.same_site (ha i) (hb j) e⟩
  refine ⟨(hit ⟨0,hk⟩).choose_spec.1,?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,e⟩ := hit i
  exact mem_image.mpr ⟨j,mem_univ _,e.symm⟩

theorem source_target {p : V} (hp : Y.board.point v p)
    (ed : edge M n u (E.number (.inr (v,p))) z) :
    ∃ w, Y.board.node w ∧ w.length = n+2 ∧ E.number (.inl w) = u ∧ w.tail = v := by
  obtain ⟨own,y,hy,par⟩ := ((E.sk.2.2 n).2).2.2.2.2.2.2 _ _ _ ed
  have hu : mem M (.node (n+2)) u :=
    E.typed.support (n := 2) ⟨.owner (n+1),rfl⟩ ![z,u] own 1
  obtain ⟨w,hw,len,rfl⟩ := E.numbered_vertex hu
  have eq := (E.parent _ _ _ par).trans (E.owner _ _ _ hy).symm
  rw [E.inverse (.inl w) hw,E.inverse (.inr (v,p)) hp] at eq
  exact ⟨w,hw,len,rfl,Sum.inl.inj eq⟩

theorem along (hv : Y.board.node v) (len : v.length = n+2)
    {p : V} (hp : Y.board.point v.tail p) (q : ℕ) :
    edge M n (E.number (.inl v)) (E.number (.inr (v.tail,p))) q ↔
      ∃ b, Y.board.edge v p = some b ∧ q = E.number (.inr (v,b)) := by
  have e := E.edges v hv (by omega) p hp q
  rw [show v.length - 2 = n by omega] at e
  exact e

theorem at_image (ha : ∀ i, Y.board.point v (a i)) :
    Y.board.In v (univ.image a) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact ha i

theorem one_image (hk : 0 < k) (a : Fin k → V) : (univ.image a).Nonempty :=
  ⟨_,mem_image.mpr ⟨⟨0,hk⟩,mem_univ _,rfl⟩⟩

end
end Transfer.Tree.Presentable.Encoding

