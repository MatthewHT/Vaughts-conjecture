/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseMatch
import Transfer.NodeConcrete
import Transfer.RowPresentationRead

/-!
# Reading the base maps from coherent finite copies

A tuple of representatives need not be injective, or even lie over a
single node. For each of the three symbols on such tuples the local
axioms first imply that any positive instance is a tuple of distinct
points of one fibre. Only then can the table of the finite copy be used.
-/

namespace Transfer.Concrete.Match
open Skeleton FO
noncomputable section
open scoped Classical

variable {K : Menu} {M N : Model} {w : ℕ → Prop} {e : Scale M N w}
  {n k : ℕ} {a b : Ground M w} {a' b' : Ground N w}

section Slots
variable {T : Match K e}

theorem Pair.node (h : T.Pair a a') (ty : signature.Typed M)
    (ha : mem M (.node n) a.val) :
    ∃ i, T.D.level i = n ∧ T.x (.inl i) = a.val ∧ T.y (.inl i) = a'.val := by
  obtain ⟨i|r,hx,hy⟩ := h
  · have hm := T.l.2.2.1.2.1 i
    rw [hx] at hm
    have eq : SortId.node (T.D.level i) = .node n := ty.unique hm ha
    exact ⟨i,SortId.node.inj eq,hx,hy⟩
  · have own := T.l.2.2.1.2.2.2 r
    let j := T.D.level (T.D.over r) - 1
    have hm : mem M (.rep j) (T.x (.inr r)) :=
      ty.support (n := 2) ⟨.owner j,rfl⟩ ![_,_] own 0
    rw [hx] at hm
    have eq : SortId.rep j = .node n := ty.unique hm ha
    cases eq

theorem Pair.rep (h : T.Pair a a') (ty : signature.Typed M)
    (ha : mem M (.rep n) a.val) :
    ∃ r, T.D.level (T.D.over r) - 1 = n ∧
      T.x (.inr r) = a.val ∧ T.y (.inr r) = a'.val := by
  obtain ⟨i|r,hx,hy⟩ := h
  · have hm := T.l.2.2.1.2.1 i
    rw [hx] at hm
    have eq : SortId.node (T.D.level i) = .rep n := ty.unique hm ha
    cases eq
  · have own := T.l.2.2.1.2.2.2 r
    let j := T.D.level (T.D.over r) - 1
    have hm : mem M (.rep j) (T.x (.inr r)) :=
      ty.support (n := 2) ⟨.owner j,rfl⟩ ![_,_] own 0
    rw [hx] at hm
    have eq : SortId.rep j = .rep n := ty.unique hm ha
    exact ⟨r,SortId.rep.inj eq,hx,hy⟩

theorem Pair.parent (h : T.Pair a a') (g : T.Pair b b') (ty : signature.Typed M)
    (sk : Skeleton M) (ha : mem M (.node (n+1)) a.val) (ab : parent M n a.val b.val) :
    parent N n a'.val b'.val := by
  obtain ⟨i,l,x,y⟩ := h.node ty ha
  obtain ⟨j,r,s⟩ := g
  have left := T.l.2.2.1.2.2.1 i (by omega)
  have right := T.r.2.2.1.2.2.1 i (by omega)
  rw [l,Nat.add_sub_cancel,x] at left
  rw [l,Nat.add_sub_cancel,y] at right
  have eq := T.l.2.2.1.1 (((sk.2.2 n).2.2.1 _ _ _ left ab).trans r.symm)
  rwa [eq,s] at right

theorem Pair.owner (h : T.Pair a a') (g : T.Pair b b') (ty : signature.Typed M)
    (sk : Skeleton M) (ha : mem M (.rep n) a.val) (ab : owner M n a.val b.val) :
    owner N n a'.val b'.val := by
  obtain ⟨r,l,x,y⟩ := h.rep ty ha
  obtain ⟨j,rj,sj⟩ := g
  have left := T.l.2.2.1.2.2.2 r
  have right := T.r.2.2.1.2.2.2 r
  rw [l,x] at left
  rw [l,y] at right
  have eq := T.l.2.2.1.1 (((sk.2.2 n).2.2.2.2.2.1 _ _ _ left ab).trans rj.symm)
  rwa [eq,sj] at right

theorem Pair.edge {c : Ground M w} {c' : Ground N w} (h : T.Pair a a')
    (g : T.Pair b b') (p : T.Pair c c') (ty : signature.Typed M)
    (ha : mem M (.node (n+2)) a.val) (hb : mem M (.rep n) b.val)
    (abc : edge M n a.val b.val c.val) : edge N n a'.val b'.val c'.val := by
  obtain ⟨i,l,x,y⟩ := h.node ty ha
  obtain ⟨r,_,u,v⟩ := g.rep ty hb
  obtain ⟨j,rj,sj⟩ := p
  have left := T.l.2.2.2.1 i (by omega) r c.val
  have right := T.r.2.2.2.1 i (by omega) r c'.val
  rw [l,Nat.add_sub_cancel,x,u] at left
  rw [l,Nat.add_sub_cancel,y,v] at right
  obtain ⟨s,hs,eq⟩ := left.mp abc
  exact right.mpr ⟨s,hs,sj.symm.trans (congrArg T.y (T.l.2.2.1.1 (rj.trans eq)))⟩

theorem table {v : Fin (k+1) → Ground M w} {u : Fin (k+1) → Ground N w}
    (pairs : ∀ i, T.Pair (v i) (u i)) (ty : signature.Typed M) (lk : K.LocalTheory M)
    (hv : ∀ i, mem M (.rep n) (v i).val) (whereAt : Located M n (fun i => (v i).val)) :
    (∀ d, val M n (fun i => (v i).val) d → val N n (fun i => (u i).val) d) ∧
    (∀ d, (k+1,d) ∈ K.list n → block M n (fun i => (v i).val) d →
      block N n (fun i => (u i).val) d) ∧
    ∀ t, deadline M n (fun i => (v i).val) t →
      deadline N n (fun i => (u i).val) (e.f t) := by
  obtain ⟨z,items⟩ := whereAt
  choose r level left right using fun i => (pairs i).rep ty (hv i)
  have inj : Function.Injective r := by
    intro i j h
    apply items.2
    change (v i).val = (v j).val
    rw [← left,← left,h]
  have bound : k+1 ≤ T.D.b := by simpa using Fintype.card_le_of_injective r inj
  have above (j) : T.x (.inl (T.D.over (r j))) = z := by
    have own := T.l.2.2.1.2.2.2 (r j)
    rw [level j,left j] at own
    exact (lk.1.2.2 n).2.2.2.2.2.1 _ _ _ own (items.1 j)
  let m : Fin (T.D.b+1) := ⟨k+1,Nat.lt_succ_of_le bound⟩
  let i := T.D.over (r 0)
  have all : 0 < m.val ∧ Function.Injective r ∧ ∀ j, T.D.over (r j) = i :=
    ⟨Nat.zero_lt_succ _,inj,fun j => Sum.inl.inj
      (T.l.2.2.1.1 ((above j).trans (above 0).symm))⟩
  have row := T.l.2.2.2.2.2 i m r all
  have row' := T.r.2.2.2.2.2 i m r all
  have li : T.D.level i - 1 = n := level 0
  rw [li] at row row'
  have xl : T.x ∘ Sum.inr ∘ r = fun j => (v j).val := funext left
  have xr : T.y ∘ Sum.inr ∘ r = fun j => (u j).val := funext right
  unfold Description.Row at row row'
  dsimp only at row row'
  rw [xl] at row
  rw [xr] at row'
  refine ⟨?_,?_,?_⟩
  · intro d hd
    obtain ⟨col⟩ := Numerical.column ((lk.2.2 n).1.1 z)
    have eq := ((col.count _ items _).mp hd).symm.trans
      ((col.count _ items _).mp row.1)
    exact eq.symm ▸ row'.1
  · intro d hd b
    let a : ↥(K.list n) := ⟨(k+1,d),hd⟩
    exact (row'.2.1 a).mpr ((row.2.1 a).mp b)
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := (row.2.2 t).mp ht
    exact (row'.2.2 _).mpr ⟨j,hj,rfl⟩

end Slots

namespace Coherent

variable {f : Ground M w ≃ Ground N w} (h : Coherent K e f)

include h

theorem back (ty : signature.Typed M) : Coherent K (e.symm ty) f.symm := by
  intro ι _ x
  obtain ⟨T,p⟩ := h (f.symm ∘ x)
  refine ⟨T.swap ty,fun j => ?_⟩
  have a := p j
  rw [Function.comp_apply,Equiv.apply_symm_apply] at a
  exact T.flip ty a

theorem one (a : Ground M w) : ∃ T : Match K e, T.Pair a (f a) := by
  obtain ⟨T,p⟩ := h (fun _ : Unit => a)
  exact ⟨T,p ()⟩

theorem two (a b : Ground M w) : ∃ T : Match K e, T.Pair a (f a) ∧ T.Pair b (f b) := by
  obtain ⟨T,p⟩ := h ![a,b]
  exact ⟨T,p 0,p 1⟩

theorem three (a b c : Ground M w) :
    ∃ T : Match K e, T.Pair a (f a) ∧ T.Pair b (f b) ∧ T.Pair c (f c) := by
  obtain ⟨T,p⟩ := h ![a,b,c]
  exact ⟨T,p 0,p 1,p 2⟩

theorem node (ty : signature.Typed M) (ha : mem M (.node n) a.val) :
    mem N (.node n) (f a).val := by
  obtain ⟨T,p⟩ := h.one a
  obtain ⟨i,l,_,y⟩ := p.node ty ha
  rw [← y,← l]
  exact T.r.2.2.1.2.1 i

theorem rep (ty : signature.Typed M) (tn : signature.Typed N) (ha : mem M (.rep n) a.val) :
    mem N (.rep n) (f a).val := by
  obtain ⟨T,p⟩ := h.one a
  obtain ⟨j,l,_,y⟩ := p.rep ty ha
  have own := T.r.2.2.1.2.2.2 j
  rw [l,y] at own
  exact tn.support (n := 2) ⟨.owner n,rfl⟩ ![(f a).val,_] own 0


omit h in
def asNode (hn : w n) (x : Level M n) : Ground M w :=
  ⟨x.val,.inl ⟨n,hn,x.property⟩⟩

omit h in
def asRep (hn : w (n+1)) (x : RepNames M n) : Ground M w :=
  ⟨x.val,.inr ⟨n,hn,x.property⟩⟩

variable (tm : signature.Typed M) (tn : signature.Typed N)
    (lm : K.LocalTheory M) (ln : K.LocalTheory N)

def nodes (n : ℕ) (hn : w n) : Level M n ≃ Level N n where
  toFun x := ⟨(f (asNode hn x)).val,h.node tm (a := asNode hn x) x.property⟩
  invFun x := ⟨(f.symm (asNode hn x)).val,Coherent.node (h.back tm) tn (a := asNode hn x) x.property⟩
  left_inv x := Subtype.ext (congrArg (fun z : Ground M w => z.val) (f.symm_apply_apply (asNode hn x)))
  right_inv x := Subtype.ext (congrArg (fun z : Ground N w => z.val) (f.apply_symm_apply (asNode hn x)))

def reps (n : ℕ) (hn : w (n+1)) : RepNames M n ≃ RepNames N n where
  toFun x := ⟨(f (asRep hn x)).val,h.rep tm tn (a := asRep hn x) x.property⟩
  invFun x := ⟨(f.symm (asRep hn x)).val,Coherent.rep (h.back tm) tn tm (a := asRep hn x) x.property⟩
  left_inv x := Subtype.ext (congrArg (fun z : Ground M w => z.val) (f.symm_apply_apply (asRep hn x)))
  right_inv x := Subtype.ext (congrArg (fun z : Ground N w => z.val) (f.apply_symm_apply (asRep hn x)))

theorem parent_map (n) (hn : w n) (hs : w (n+1)) (x : Level M (n+1)) :
    h.nodes tm tn n hn (up tm lm.1 n x) = up tn ln.1 n (h.nodes tm tn (n+1) hs x) := by
  obtain ⟨T,p,q⟩ := h.two (asNode hs x) (asNode hn (up tm lm.1 n x))
  exact ((up_iff tn ln.1 n _ _).mp (p.parent q tm lm.1 x.property
    ((up_iff tm lm.1 n x _).mpr rfl))).symm

theorem owner_map (n) (hn : w (n+1)) (x : RepNames M n) :
    h.nodes tm tn (n+1) hn (source tm lm.1 n x) =
      source tn ln.1 n (h.reps tm tn n hn x) := by
  obtain ⟨T,p,q⟩ := h.two (asRep hn x) (asNode hn (source tm lm.1 n x))
  exact ((source_iff tn ln.1 n _ _).mp (p.owner q tm lm.1 x.property
    ((source_iff tm lm.1 n x _).mpr rfl))).symm

theorem edge_map (n) (hn : w (n+1)) (hs : w (n+2)) (u : Level M (n+2))
    (x : RepNames M n) (y : RepNames M (n+1)) :
    edge M n u.val x.val y.val ↔ edge N n (h.nodes tm tn _ hs u).val
      (h.reps tm tn _ hn x).val (h.reps tm tn _ hs y).val := by
  obtain ⟨T,p,q,r⟩ := h.three (asNode hs u) (asRep hn x) (asRep hs y)
  exact ⟨p.edge q r tm u.property x.property,
    (T.flip tm p).edge (T.flip tm q) (T.flip tm r) tn
      (h.nodes tm tn _ hs u).property (h.reps tm tn _ hn x).property⟩

omit h in
private theorem carry {T : Match K e} {v : Fin (k+1) → Ground M w}
    {u : Fin (k+1) → Ground N w} (ty : signature.Typed M) (l : K.LocalTheory M)
    (pairs : ∀ i, T.Pair (v i) (u i)) (hv : ∀ i, mem M (.rep n) (v i).val) :
    (∀ d, val M n (fun i => (v i).val) d → val N n (fun i => (u i).val) d) ∧
    (∀ d, block M n (fun i => (v i).val) d → block N n (fun i => (u i).val) d) ∧
    ∀ t, deadline M n (fun i => (v i).val) t →
      deadline N n (fun i => (u i).val) (e.f t) := by
  have trans := table pairs ty l hv
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact (trans ((l.2.2 n).1.2.1 k d _ hd)).1 d hd
  · intro d hd
    obtain ⟨listed,z,strong,_⟩ := (l.2.2 n).1.2.2.1 (k+1) d _ hd
    exact (trans ⟨z,strong.1⟩).2.1 d listed hd
  · intro t ht
    have pending := ((l.2.2 n).2.1.1 (k+1) (fun i => (v i).val)).1.mpr ⟨t,ht⟩
    exact (trans pending.2.1).2.2 t ht

include lm ln in
theorem data_map (n) (hn : w (n+1)) (k : ℕ) (v : Fin (k+1) → RepNames M n) :
    let a := fun i => (v i).val
    let b := fun i => (h.reps tm tn n hn (v i)).val
    (∀ d, val M n a d ↔ val N n b d) ∧
    (∀ d, block M n a d ↔ block N n b d) ∧
    ∀ t, mem M .value t → (deadline M n a t ↔ deadline N n b (e.f t)) := by
  obtain ⟨T,p⟩ := h (fun i => asRep hn (v i))
  have left := carry (n := n) tm lm p (fun i => (v i).property)
  have right := carry (n := n) tn ln (fun i => T.flip tm (p i))
    (fun i => (h.reps tm tn n hn (v i)).property)
  refine ⟨fun d => ⟨left.1 d,right.1 d⟩,fun d => ⟨left.2.1 d,right.2.1 d⟩,
    fun t ht => ⟨left.2.2 t,?_⟩⟩
  intro hx
  have z := right.2.2 _ hx
  change deadline M n _ (e.g (e.f t)) at z
  rwa [e.left ht] at z

end Coherent
end
end Transfer.Concrete.Match

#print axioms Transfer.Concrete.Match.table

