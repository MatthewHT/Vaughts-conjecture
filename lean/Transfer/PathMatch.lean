/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathPair
import Transfer.PathMatchSlots

/-!
# Restricting finite matches to two paths

Every non-path slot participates through the indicated bound.
No control of higher slots is needed.
-/

namespace Transfer.Concrete.Spine
open PathLifting Finset
noncomputable section
open scoped Classical
variable {K : Menu} {M N : Model} {w : ℕ → Prop} {e : Scale M N w}
  {m n : ℕ} {P : Spine K M} {Q : Spine K N} {T : Match K e}
  {l r : ℕ → ℕ}

def selectedPairs (P : Spine K M) (Q : Spine K N) (T : Match K e) : Pairs P Q :=
  fun n x y => P.time x = n ∧ Q.time y = n ∧ T.Raw x.val y.val

def Carries (P : Spine K M) (Q : Spine K N) (T : Match K e) (m : ℕ) :=
  ∀ i, i ≤ m+1 → T.Raw (P.path i) (Q.path i)

theorem Cut.adjust {F G : ℕ → P.U → Prop} (h : P.Cut m F)
    (eq : ∀ n, n ≤ m → F n = G n) : P.Cut m G := by
  constructor
  · intro n hn
    rw [← eq n hn]
    exact h.1 n hn
  · intro n hn
    rw [← eq n hn.le,← eq (n+1) hn]
    exact h.2 n hn

namespace Carries
variable (c : Carries P Q T m)
include c

theorem reverse : Carries Q P (T.swap P.ty) m := fun i hi => (c i hi).flip P.ty

theorem mem_iff (hn : n ≤ m) (x : P.U) :
    src (selectedPairs P Q T) n x ↔ P.time x = n ∧ ∃ i, T.x i = x.val := by
  constructor
  · rintro ⟨y,hx,_,i,hi,_⟩
    exact ⟨hx,i,hi⟩
  · rintro ⟨hx,i,hi⟩
    have pair : T.Raw x.val (T.y i) := ⟨i,hi,rfl⟩
    have side : Q.Side n (T.y i) := by
      have a := P.side x
      rw [hx] at a
      rcases a with ⟨h,off⟩ | h
      · exact .inl ⟨pair.node P.toLocalModel Q.toLocalModel h,fun eq =>
          off (pair.unique (eq.symm ▸ c (n+1) (Nat.succ_le_succ hn)))⟩
      · exact .inr (pair.rep P.toLocalModel Q.toLocalModel h)
    let y : Q.U := ⟨_,n,side⟩
    exact ⟨y,hx,Q.time_eq (x := y) side,pair⟩

theorem source {F} (d : P.Cut m F) (dom : ∀ a, P.Pick m F a ↔ ∃ i, T.x i = a)
    (n) (hn : n ≤ m) : src (selectedPairs P Q T) n = F n := by
  funext x
  apply propext
  rw [c.mem_iff hn,← dom]
  constructor
  · rintro ⟨hx,⟨i,_,h⟩ | ⟨i,hi,y,hy,h⟩⟩
    · exact (P.off x _ h).elim
    obtain rfl := Subtype.ext h
    obtain rfl := ((d.1 i hi).2.1 _ hy).symm.trans hx
    exact hy
  · exact fun h => ⟨(d.1 n hn).2.1 x h,Or.inr ⟨n,hn,x,h,rfl⟩⟩

theorem left : P.Cut m (src (selectedPairs P Q T)) := by
  have selected := Description.selected T.l P.toLocalModel T.wd
  have hp (n) (hn : n ≤ m+1) : P.path n ∈ T.D.nodeSet T.x := by
    obtain ⟨i,hi,_⟩ := c n hn
    exact Description.slot_node T.l P.toLocalModel (P.nodes n) ⟨i,hi⟩
  apply (Selected.cut (P := P) selected hp).adjust
  intro n hn
  funext x
  apply propext
  rw [c.mem_iff hn,restrict,T.D.slot_iff]

theorem right : Q.Cut m (dst (selectedPairs P Q T)) := by
  apply c.reverse.left.adjust
  intro n _
  funext y
  apply propext
  constructor
  · rintro ⟨x,hy,hx,i,hi,hj⟩
    exact ⟨x,hx,hy,i,hj,hi⟩
  · rintro ⟨x,hx,hy,i,hi,hj⟩
    exact ⟨x,hy,hx,i,hj,hi⟩

omit c in
theorem own_iff (P : Spine K M) (Q : Spine K N) {a b u v}
    (p : T.Raw a b) (q : T.Raw u v) : owner M n a u ↔ owner N n b v :=
  ⟨p.own P.toLocalModel Q.toLocalModel q,
    (p.flip P.ty).own Q.toLocalModel P.toLocalModel (q.flip P.ty)⟩

theorem facts_eq (scale : ∀ t, mem M .value t → r (e.f t) = l t)
    (hn : n ≤ m) (k) (x : Fin k → P.U) (y : Fin k → Q.U)
    (xy : ∀ i, selectedPairs P Q T n (x i) (y i)) :
    P.facts l n k x = Q.facts r n k y := by
  have raw (i) : T.Raw (x i).val (y i).val := (xy i).2.2
  have fwd := Match.raw_tables (T := T) P.toLocalModel Q.toLocalModel n k raw
  have back := Match.raw_tables (T := T.swap P.ty) Q.toLocalModel P.toLocalModel n k
    (fun i => (raw i).flip P.ty)
  have val_eq : val M n (Subtype.val ∘ x) = val N n (Subtype.val ∘ y) :=
    funext fun d => propext ⟨fwd.1 d,back.1 d⟩
  have block_eq : block M n (Subtype.val ∘ x) = block N n (Subtype.val ∘ y) :=
    funext fun d => propext ⟨fwd.2.1 d,back.2.1 d⟩
  have time_eq : (fun z => ∃ t, deadline M n (Subtype.val ∘ x) t ∧ l t = z) =
      fun z => ∃ t, deadline N n (Subtype.val ∘ y) t ∧ r t = z := by
    funext z
    apply propext
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,fwd.2.2 _ ht,scale _ (P.deadline_mem ht)⟩
    · rintro ⟨t,ht,rfl⟩
      have eq := scale (e.g t) (e.ran (Q.deadline_mem ht))
      rw [e.right (Q.deadline_mem ht)] at eq
      exact ⟨_,back.2.2 _ ht,eq.symm⟩
  have path_eq : (∀ i, owner M n (x i).val (P.path (n+1))) =
      (∀ i, owner N n (y i).val (Q.path (n+1))) :=
    propext (forall_congr' fun i => own_iff P Q (raw i) (c (n+1) (Nat.succ_le_succ hn)))
  have owns_eq : Owns M n (Subtype.val ∘ x) = Owns N n (Subtype.val ∘ y) := by
    apply propext
    match k with
    | 0 | 1 | _+3 => exact Iff.rfl
    | 2 => exact own_iff P Q (raw 0) (raw 1)
  unfold facts
  rw [val_eq,block_eq,time_eq,path_eq,owns_eq]

omit c in
private theorem related {X Y : Type} {p : Option X} {q : Option Y} (g : X → Y → Prop)
    (left : ∀ x, p = some x → ∃ y, g x y)
    (right : ∀ y, q = some y → ∃ x, g x y)
    (agree : ∀ x y, g x y → (p = some x ↔ q = some y)) :
    Rel g p q := by
  cases p with
  | none =>
    cases q with
    | none => exact trivial
    | some y =>
      obtain ⟨x,h⟩ := right y rfl
      exact nomatch (agree x y h).mpr rfl
  | some x =>
    obtain ⟨y,h⟩ := left x rfl
    rw [(agree x y h).mp rfl]
    exact h

theorem pred_rel (hn : n < m) (x : P.U) (y : Q.U) (h : selectedPairs P Q T (n+1) x y) :
    Rel (selectedPairs P Q T n) (P.pred x) (Q.pred y) := by
  apply related _ ((c.left.2 n hn).1 x ⟨y,h⟩) ((c.right.2 n hn).1 y ⟨x,h⟩)
  intro a b g
  rw [P.pred_iff,Q.pred_iff,h.1,h.2.1]
  exact ⟨h.2.2.par P.toLocalModel Q.toLocalModel g.2.2,
    (h.2.2.flip P.ty).par Q.toLocalModel P.toLocalModel (g.2.2.flip P.ty)⟩

theorem step_rel (hn : n < m) (z : Option P.U) (s : Option Q.U)
    (hz : z = none ∨ ∃ a, src (selectedPairs P Q T) (n+1) a ∧ P.child a ∧ z = some a)
    (hs : s = none ∨ ∃ a, dst (selectedPairs P Q T) (n+1) a ∧ Q.child a ∧ s = some a)
    (target : T.Raw (P.target z n) (Q.target s n))
    (x : P.U) (y : Q.U) (h : selectedPairs P Q T n x y) :
    Rel (selectedPairs P Q T (n+1)) (P.step z x) (Q.step s y) := by
  apply related _ ((c.left.2 n hn).2 z hz x ⟨y,h⟩) ((c.right.2 n hn).2 s hs y ⟨x,h⟩)
  intro a b g
  rw [P.step_iff,Q.step_iff,h.1,h.2.1]
  exact ⟨target.ed P.toLocalModel Q.toLocalModel h.2.2 g.2.2,
    (target.flip P.ty).ed Q.toLocalModel P.toLocalModel (h.2.2.flip P.ty) (g.2.2.flip P.ty)⟩

theorem compatible (scale : ∀ t, mem M .value t → r (e.f t) = l t) :
    Compatible m (selectedPairs P Q T) l r := by
  have children (n) (x : P.U) (y : Q.U) (h : selectedPairs P Q T n x y) :
      P.child x ↔ Q.child y := by
    unfold child
    rw [h.1,h.2.1]
    exact ⟨h.2.2.node P.toLocalModel Q.toLocalModel,
      (h.2.2.flip P.ty).node Q.toLocalModel P.toLocalModel⟩
  refine ⟨c.left,c.right,fun _ _ _ _ _ a b => Subtype.ext (a.2.2.one b.2.2),
    fun _ _ _ _ _ a b => Subtype.ext (a.2.2.unique b.2.2),fun n _ => children n,
    fun _ hn => c.facts_eq scale hn,fun _ hn => c.pred_rel hn,?_,?_⟩
  · intro n hn
    exact c.step_rel hn none none (.inl rfl) (.inl rfl) (c (n+2) (by omega))
  · intro n hn z t g hz
    exact c.step_rel hn (some z) (some t) (.inr ⟨z,⟨t,g⟩,hz,rfl⟩)
      (.inr ⟨t,⟨z,g⟩,(children _ _ _ g).mp hz,rfl⟩) g.2.2

end Carries
end
end Transfer.Concrete.Spine

#print axioms Transfer.Concrete.Spine.Carries.compatible
#print axioms Transfer.Concrete.Spine.Carries.source

