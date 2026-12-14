/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeAlign
import Transfer.TreeBlocks

/-!
# Deadlines in the numbered tree

A tuple is resolved precisely when its local point set lies in some
block, regardless of the enumeration chosen for that block. This also
aligns the two fibres in the monotonicity test.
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

theorem located_tuple (hk : 0 < k) (h : Located M n x) :
    ∃ v, Y.board.node v ∧ v.length = n+1 ∧
    ∃ a : Fin k → V, (∀ i, Y.board.point v (a i)) ∧ Function.Injective a ∧
      (fun i => E.number (.inr (v,a i))) = x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv,len,rfl⟩ := E.node_of_owner (hu.1 ⟨0,hk⟩)
  rw [show n = v.length-1 by omega] at hu
  exact ⟨v,hv,len,E.decode_tuple hv hu⟩

theorem has_tuple (h : L.HasBlock M n x) :
    ∃ v, Y.board.node v ∧ v.length = n+1 ∧
    ∃ a : Fin k → V, (∀ i, Y.board.point v (a i)) ∧ Function.Injective a ∧
      (fun i => E.number (.inr (v,a i))) = x := by
  obtain ⟨b,_,hx⟩ := h
  cases k with
  | zero => exact False.elim hx
  | succ k => exact E.located_tuple (Nat.succ_pos _) (E.valid_block n k x _ hx)

theorem resolution :
    L.Resolved M n x ↔ ∃ m, ∃ y : Fin m → ℕ, L.HasBlock M n y ∧ inside x y := by
  constructor
  · rintro ⟨b,y,hb,sub⟩
    exact ⟨_,y,⟨b,rfl,hb⟩,sub⟩
  rintro ⟨m,y,⟨b,e,hb⟩,sub⟩
  subst m
  exact ⟨b,y,hb,sub⟩

theorem resolved (laws : L.Exact) (hv : Y.board.node v) (hk : 0 < k)
    (ha : ∀ i, Y.board.point v (a i)) :
    L.Resolved M (v.length-1) (fun i => E.number (.inr (v,a i))) ↔
      ∃ B, Y.board.block v B ∧ univ.image a ⊆ B := by
  rw [resolution]
  constructor
  · rintro ⟨m,y,hy,sub⟩
    obtain ⟨w,_,_,b,hb,ib,rfl⟩ := E.has_tuple hy
    obtain ⟨rfl,incl⟩ := E.align hk ha hb sub
    exact ⟨_,(E.hasBlock laws hv hb ib).mp hy,incl⟩
  rintro ⟨B,hB,sub⟩
  let b := Numerical.coord B
  have hb (i) : Y.board.point v (b i) := Y.valid.internal hB _ (B.equivFin.symm i).property
  have eq : univ.image b = B := by
    rw [← Finset.map_eq_image]
    exact Numerical.coord_eq B
  refine ⟨_,_,(E.hasBlock laws hv hb b.injective).mpr (by rw [eq]; exact hB),?_⟩
  intro i
  have ai := sub (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rw [← eq] at ai
  obtain ⟨j,_,ej⟩ := mem_image.mp ai
  exact ⟨j,congrArg (fun z => E.number (.inr (v,z))) ej.symm⟩

theorem deadline_tuple (h : Concrete.deadline M n x s) :
    ∃ v, Y.board.node v ∧ v.length = n+1 ∧
    ∃ a : Fin k → V, (∀ i, Y.board.point v (a i)) ∧ Function.Injective a ∧
      (fun i => E.number (.inr (v,a i))) = x ∧
      Y.board.Pending v (univ.image a) ∧ s = E.i (Y.d v (univ.image a)) := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    obtain ⟨v,hv,len,a,ha,ia,rfl⟩ :=
      E.located_tuple (Nat.succ_pos _) (E.valid_deadline _ _ _ _ h)
    rw [show n = v.length-1 by omega] at h
    exact ⟨v,hv,len,a,ha,ia,rfl,((E.deadline v k a ha s).mp h).2⟩

include E

theorem times (laws : L.Exact) (n k : ℕ) : L.Times M n k := by
  intro x
  cases k with
  | zero =>
    exact ⟨⟨fun h => False.elim (Nat.lt_irrefl _ h.1),fun ⟨_,h⟩ => False.elim h⟩,
      fun _ _ _ h => False.elim h⟩
  | succ k =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨hk,loc,neg⟩
      obtain ⟨v,hv,len,a,ha,ia,rfl⟩ := E.located_tuple hk loc
      rw [show n = v.length-1 by omega] at neg ⊢
      exact ⟨_,(E.deadline _ _ _ ha _).mpr
        ⟨ia,⟨at_image ha,one_image hk a,mt (E.resolved laws hv hk ha).mpr neg⟩,rfl⟩⟩
    · rintro ⟨z,hz⟩
      obtain ⟨v,hv,len,a,ha,ia,rfl,pend,_⟩ := E.deadline_tuple hz
      rw [show n = v.length-1 by omega]
      exact ⟨Nat.succ_pos _,⟨_,E.tuple_items ha ia⟩,
        mt (E.resolved laws hv (Nat.succ_pos _) ha).mp pend.2.2⟩
    · intro s z hs hz
      obtain ⟨v,_,len,a,_,_,_,pend,rfl⟩ := E.deadline_tuple hz
      rw [(E.cut _ _).mp hs,E.lt,← len]
      exact Y.legal.above pend

theorem increasing (n k m : ℕ) : Increasing M n k m := by
  intro x y s q inc dx dy
  cases k with
  | zero => exact False.elim dx
  | succ k =>
    obtain ⟨v,_,_,a,ha,_,rfl,pa,rfl⟩ := E.deadline_tuple dx
    obtain ⟨w,_,_,b,hb,_,rfl,pb,rfl⟩ := E.deadline_tuple dy
    obtain ⟨rfl,sub⟩ := E.align (Nat.succ_pos _) ha hb inc
    rw [E.lt]
    exact not_lt.mpr (Y.legal.mono pa pb sub)

theorem deadlines (laws : L.Exact) (n : ℕ) : L.Deadlines M n :=
  ⟨E.times laws n,E.increasing n⟩

end
end Transfer.Tree.Presentable.Encoding

#print axioms Transfer.Tree.Presentable.Encoding.deadlines

