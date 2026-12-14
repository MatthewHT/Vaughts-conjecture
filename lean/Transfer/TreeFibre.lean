/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePresentation

/-!
# Numerical fibres of a numbered generic tree

In an occupied fibre the representatives and their original names
correspond bijectively. Hence the count and closure tests are read
directly on the original numerical node. All other potential owner
coordinates have an empty fibre.
-/

namespace Transfer.Tree.Presentable.Encoding
open Concrete Concrete.Menu Configuration Finset Predimension
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
    {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
    {M : Concrete.Model} (E : Encoding Y M)
    {v : List ℕ} {k m n u : ℕ}

theorem node_of_mem (h : mem M (.node n) u) :
    ∃ v : List ℕ, Y.board.node v ∧ v.length = n ∧ E.number (.inl v) = u := by
  obtain ⟨kind,used,num⟩ := E.node n u h
  cases hs : E.slot u with
  | inl v =>
    rw [hs] at kind used num
    exact ⟨v,used,SortId.node.inj kind,num⟩
  | inr p =>
    rw [hs] at kind
    exact nomatch (show SortId.rep _ = .node _ from kind)

theorem node_of_owner {a} (h : Concrete.owner M n a u) :
    ∃ v : List ℕ, Y.board.node v ∧ v.length = n+1 ∧ E.number (.inl v) = u :=
  E.node_of_mem (E.typed.support (n := 2) ⟨.owner n,rfl⟩ ![a,u] h 1)

theorem point_of_owner (hv : Y.board.node v) {x}
    (h : Concrete.owner M n x (E.number (.inl v))) :
    ∃ a, Y.board.point v a ∧ E.number (.inr (v,a)) = x := by
  have rep : mem M (.rep n) x := E.typed.support (n := 2)
    ⟨.owner n,rfl⟩ ![x,E.number (.inl v)] h 0
  obtain ⟨kind,used,num⟩ := E.point n x rep
  have ow := E.owner _ _ _ h
  rw [E.inverse (.inl v) hv] at ow
  cases hs : E.slot x with
  | inl w =>
    rw [hs] at kind
    exact nomatch (show SortId.node _ = .rep _ from kind)
  | inr p =>
    obtain ⟨w,a⟩ := p
    rw [hs] at used num ow
    have eq : w = v := Sum.inl.inj ow
    subst w
    exact ⟨a,used,num⟩

theorem same_point {a b : V} (ha : Y.board.point v a) (hb : Y.board.point v b)
    (h : E.number (.inr (v,a)) = E.number (.inr (v,b))) : a = b := by
  have e := (E.inverse (.inr (v,a)) ha).symm.trans
    ((congrArg E.slot h).trans (E.inverse _ hb))
  exact congrArg Prod.snd (Sum.inr.inj e)

theorem decode_tuple (hv : Y.board.node v) {x : Fin k → ℕ}
    (h : Items M (v.length-1) (E.number (.inl v)) x) :
    ∃ a : Fin k → V, (∀ i, Y.board.point v (a i)) ∧ Function.Injective a ∧
      (fun i => E.number (.inr (v,a i))) = x := by
  choose a ha ea using fun i => E.point_of_owner hv (h.1 i)
  refine ⟨a,ha,?_,funext ea⟩
  intro i j eq
  apply h.2
  rw [← ea,← ea,eq]

theorem tuple_items {a : Fin k → V} (ha : ∀ i, Y.board.point v (a i))
    (ia : Function.Injective a) :
    Items M (v.length-1) (E.number (.inl v)) (fun i => E.number (.inr (v,a i))) :=
  ⟨fun i => E.own _ _ (ha i),fun i j h => ia (E.same_point (ha i) (ha j) h)⟩

def names (v : List ℕ) : Subtype (Y.board.point v) ↪ ℕ :=
  ⟨fun a => E.number (.inr (v,a.val)),
    fun a b h => Subtype.ext (E.same_point a.property b.property h)⟩

theorem range_iff {W : Type} [DecidableEq W] (a : Fin k → W) (w : W) :
    w ∈ univ.image a ↔ ∃ i, a i = w := by simp

theorem written {a : Fin k → V} (ha : ∀ i, Y.board.point v (a i)) :
    ((univ.image a).subtype (Y.board.point v)).map (E.names v) =
      univ.image (fun i => E.number (.inr (v,a i))) := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨i,eq⟩ := (range_iff a _).mp (mem_subtype.mp hx)
    exact (range_iff _ _).mpr ⟨i,by rw [eq]; rfl⟩
  · intro h
    obtain ⟨i,rfl⟩ := (range_iff _ _).mp h
    exact mem_map.mpr ⟨⟨a i,ha i⟩,mem_subtype.mpr ((range_iff a _).mpr ⟨i,rfl⟩),rfl⟩

def tuple_fibre (hv : Y.board.node v) :
    Fiber M (v.length-1) (L.N (v.length-1)) (E.number (.inl v)) (Y.num.D v) where
  f := E.names v
  mem a := E.own v a.val a.property
  covers x hx := by
    obtain ⟨a,ha,eq⟩ := E.point_of_owner hv hx
    exact ⟨⟨a,ha⟩,eq⟩
  table := by
    intro k x hx X hX d
    obtain ⟨a,ha,ia,rfl⟩ := E.decode_tuple hv hx
    have eq : X = (univ.image a).subtype (Y.board.point v) :=
      map_injective _ (hX.trans (E.written ha).symm)
    rw [eq]
    cases k with
    | zero =>
      have h : (Y.num.D v).d ((univ.image a).subtype (Y.board.point v)) = 0 :=
        by
          have le := (Y.num.D v).d_upper ((univ.image a).subtype (Y.board.point v))
          have em : (univ.image a).subtype (Y.board.point v) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            obtain ⟨i,_⟩ := (range_iff a _).mp (mem_subtype.mp hy)
            exact Fin.elim0 i
          rw [em,card_empty,Nat.mul_zero] at le
          rw [em]
          exact Nat.eq_zero_of_le_zero le
      rw [h]
      exact eq_comm
    | succ k => exact (E.count _ _ _ ha d).trans (and_iff_right ia)

theorem lists (hv : Y.board.node v) {a : Fin k → V}
    (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a) :
    (E.tuple_fibre hv).Lists (fun i => E.number (.inr (v,a i))) ((univ.image a).subtype (Y.board.point v)) :=
  ⟨E.tuple_items ha ia,E.written ha⟩

theorem strong (hv : Y.board.node v) {a : Fin k → V}
    (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a) :
    Concrete.Strong M (v.length-1) (L.N (v.length-1)) (E.number (.inl v))
      (fun i => E.number (.inr (v,a i))) ↔ Amalgam.Strong (Y.num.D v) (univ.image a) :=
  (E.lists hv ha ia).strong

theorem closure (hv : Y.board.node v) {a : Fin k → V} {b : Fin m → V}
    (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a)
    (hb : ∀ i, Y.board.point v (b i)) (ib : Function.Injective b) :
    Concrete.Closure M (v.length-1) (L.N (v.length-1)) (E.number (.inl v))
      (fun i => E.number (.inr (v,a i))) (fun i => E.number (.inr (v,b i))) ↔
      Amalgam.Closure.close (Y.num.D v) (univ.image a) = univ.image b := by
  rw [(E.lists hv ha ia).closure (E.lists hv hb ib)]
  have cl := Amalgam.Closure.closes (Y.num.D v) (univ.image a)
  have hb' : Amalgam.Within (Y.board.point v) (univ.image b) := by
    intro x hx
    obtain ⟨i,rfl⟩ := (range_iff _ _).mp hx
    exact hb i
  constructor
  · exact fun h => (Amalgam.Closure.within _ _).eq hb' ((Y.num.D v).data.unique_closure cl h)
  · intro he
    rwa [he] at cl

theorem vacant (h : ∀ x, ¬ Concrete.owner M n x u) (N : ℕ) : Numerical.Laws M n N u := by
  let D : Node Empty N := {
    d := fun _ => 0
    symbols := by
      intro X
      refine ⟨ℕ,inferInstance,fun _ => ∅,?_,?_⟩
      · intro x
        exact x.elim
      · intro Z _
        have em : Z = ∅ := eq_empty_iff_forall_notMem.mpr (fun a => a.elim)
        simp [em]
    growth := by
      intro X
      have eq : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun a => a.elim)
      simp [eq] }
  apply Numerical.laws (D := D)
  refine ⟨⟨Empty.elim,fun a => a.elim⟩,fun a => a.elim,fun a ha => (h a ha).elim,?_⟩
  intro k x hx X _ d
  cases k with
  | zero => exact eq_comm
  | succ k => exact (h _ (hx.1 0)).elim

include E in
theorem numerical (n u : ℕ) : Numerical.Laws M n (L.N n) u := by
  by_cases h : ∃ x, Concrete.owner M n x u
  · obtain ⟨x,hx⟩ := h
    obtain ⟨v,hv,len,rfl⟩ := E.node_of_owner hx
    have eq : v.length-1 = n := by omega
    rw [← eq]
    exact Numerical.laws (E.tuple_fibre hv)
  · exact vacant (fun x hx => h ⟨x,hx⟩) _

end
end Transfer.Tree.Presentable.Encoding
#print axioms Transfer.Tree.Presentable.Encoding.closure
#print axioms Transfer.Tree.Presentable.Encoding.numerical
