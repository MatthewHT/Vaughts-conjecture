/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeDeadlines
import Transfer.NodeConcreteGeometry

/-!
# Edge and deadline transport in the numbered tree

The cut is exactly the live part of the original block. Forward
transport first takes the image and then closes it. The closure of an
empty image is empty and hence cannot carry a deadline.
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

theorem live_range (hv : Y.board.node v) (len : v.length = n+2)
    (ha : ∀ i, Y.board.point v.tail (a i))
    (hb : ∀ j, Y.board.point v.tail (b j))
    (h : Live M n (E.number (.inl v))
      (fun i => E.number (.inr (v.tail,a i))) (fun i => E.number (.inr (v.tail,b i)))) :
    live (Y.board.edge v) (univ.image a) = univ.image b := by
  ext p
  rw [mem_live]
  constructor
  · rintro ⟨hp,q,eq⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,ej⟩ := (h.2 i).mp ⟨_,(E.along hv len (ha i) _).mpr ⟨q,eq,rfl⟩⟩
    exact mem_image.mpr ⟨j,mem_univ _,(E.same_point (ha i) (hb j) ej).symm⟩
  intro hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,ei⟩ := h.1 j
  have e := E.same_point (hb j) (ha i) ei
  obtain ⟨q,ed⟩ := (h.2 i).mpr ⟨j,ei.symm⟩
  obtain ⟨z,hz,_⟩ := (E.along hv len (ha i) q).mp ed
  rw [e]
  exact ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,z,hz⟩

include E in
theorem block_cut (laws : L.Exact) (n k m : ℕ) : L.Cut M n k m := by
  intro u x y blk loc h hm
  obtain ⟨w,hw,len,a,ha,ia,rfl⟩ := E.has_tuple blk
  obtain ⟨j,hj,_,b,hb,ib,rfl⟩ := E.located_tuple hm loc
  obtain ⟨eq,_⟩ := E.align hm hb ha h.1
  subst j
  obtain ⟨i,hi⟩ := h.1 ⟨0,hm⟩
  obtain ⟨q,ed⟩ := (h.2 i).mpr ⟨⟨0,hm⟩,hi.symm⟩
  obtain ⟨v,hv,lev,rfl,ev⟩ := E.source_target (ha i) ed
  subst w
  have he : Y.board.Edge (listFrame t) v := ⟨hv,show 0 < v.length by omega⟩
  have liveEq := E.live_range hv lev ha hb h
  rw [show n = v.tail.length-1 by omega] at blk ⊢
  have law := Y.valid.map he ((E.hasBlock laws hw ha ia).mp blk)
  apply (E.hasBlock laws hw hb ib).mpr
  rw [← liveEq]
  exact law.closed (liveEq.symm ▸ one_image hm b)

theorem out_range {f : V → Option V} {b : Fin k → V}
    (ed : ∀ i, f (a i) = some (b i)) :
    out f (univ.image a) = univ.image b := by
  ext p
  rw [mem_out]
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨i,mem_univ _,Option.some.inj ((ed i).symm.trans eq)⟩
  intro hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨a j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,ed j⟩

include E in
theorem carries (n k c : ℕ) : Carries M n k c := by
  intro u x y blk ed
  cases k with
  | zero => exact False.elim blk
  | succ k =>
    obtain ⟨w,hw,len,a,ha,ia,rfl⟩ :=
      E.located_tuple (Nat.succ_pos _) (E.valid_block _ _ _ _ blk)
    obtain ⟨v,hv,lev,rfl,ev⟩ := E.source_target (ha 0) (ed 0)
    subst w
    have he : Y.board.Edge (listFrame t) v := ⟨hv,show 0 < v.length by omega⟩
    rw [show n = v.tail.length-1 by omega] at blk
    obtain ⟨_,bl,col⟩ := (E.block _ _ _ ha c).mp blk
    have law := Y.valid.map he bl
    choose b hb eb using fun i => (E.along hv lev (ha i) _).mp (ed i)
    have hit (i) : Y.board.point v (b i) := Y.valid.next he (ha i) (hb i)
    have mema (i) : a i ∈ univ.image a := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [funext eb,show n+1 = v.length-1 by omega]
    apply (E.block v k b hit c).mpr
    refine ⟨?_,?_,?_⟩
    · intro i j eq
      exact ia (law.inj _ (mema i) _ (mema j) _ (hb i) (by rw [hb j,eq]))
    · rw [← out_range hb]
      exact law.target (by rw [out_range hb]; exact one_image (Nat.succ_pos _) b)
    · rw [← law.code k a b mema hb]
      exact col

theorem image_range (hv : Y.board.node v) (len : v.length = n+2)
    (ha : ∀ i, Y.board.point v.tail (a i))
    (hb : ∀ j, Y.board.point v (b j))
    (h : Image M n (E.number (.inl v))
      (fun i => E.number (.inr (v.tail,a i))) (fun i => E.number (.inr (v,b i)))) :
    out (Y.board.edge v) (univ.image a) = univ.image b := by
  have he : Y.board.Edge (listFrame t) v := ⟨hv,show 0 < v.length by omega⟩
  ext p
  rw [mem_out]
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    have hp : Y.board.point v p := Y.valid.next he (ha i) eq
    obtain ⟨j,ej⟩ := h.1 i _ ((E.along hv len (ha i) _).mpr ⟨p,eq,rfl⟩)
    exact mem_image.mpr ⟨j,mem_univ _,(E.same_point hp (hb j) ej).symm⟩
  intro hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi⟩ := h.2 j
  obtain ⟨q,hq,eq⟩ := (E.along hv len (ha i) _).mp hi
  have e := E.same_point (hb j) (Y.valid.next he (ha i) hq) eq
  exact ⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,by rw [e]; exact hq⟩

theorem closure_range (hv : Y.board.node v) (lev : v.length = n+2)
    {z : Fin r → V} (hz : ∀ i, Y.board.point v (z i)) (iz : Function.Injective z)
    {y : Fin m → ℕ}
    (h : Concrete.Closure M (n+1) (L.N (n+1)) (E.number (.inl v)) y
      (fun i => E.number (.inr (v,z i)))) :
    ∃ b : Fin m → V, (∀ j, Y.board.point v (b j)) ∧
      (fun j => E.number (.inr (v,b j))) = y ∧
      Y.board.close v (univ.image b) = univ.image z := by
  rw [show n+1 = v.length-1 by omega] at h
  obtain ⟨b,hb,ib,rfl⟩ := E.decode_tuple hv h.1
  refine ⟨b,hb,rfl,?_⟩
  rw [Y.num.closure _ _ (at_image hb)]
  exact (E.closure hv hb ib hz iz).mp h

include E

theorem forward (n k m r : ℕ) : L.Forward M n k m r := by
  intro u x y z p q im cl dx dz
  obtain ⟨w,_,_,a,ha,_,rfl,pa,rfl⟩ := E.deadline_tuple dx
  obtain ⟨v,hv,lev,c,hc,ic,rfl,pc,rfl⟩ := E.deadline_tuple dz
  obtain ⟨_,e⟩ := pc.2.1
  obtain ⟨j,_,_⟩ := mem_image.mp e
  have own := E.own _ _ (hc j)
  rw [show v.length-1 = n+1 by omega] at own
  have home := ((E.sk.2.2 (n+1)).2).2.2.2.2.1 _ _ _ own (cl.2.2.1.1.1 j)
  subst u
  obtain ⟨b,hb,rfl,eq⟩ := E.closure_range hv lev hc ic cl
  have liveB : (univ.image b).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,Y.valid.empty] at eq
    exact pc.2.1.ne_empty eq.symm
  obtain ⟨_,hx⟩ := liveB
  obtain ⟨i,_,_⟩ := mem_image.mp hx
  obtain ⟨j,ed⟩ := im.2 i
  obtain ⟨v',hv',_,eqv,ev⟩ := E.source_target (ha j) ed
  have ev' : v' = v := Sum.inl.inj ((E.inverse (.inl v') hv').symm.trans
    ((congrArg E.slot eqv).trans (E.inverse (.inl v) hv)))
  subst v' w
  have plus : Y.board.plus v (univ.image a) = univ.image c := by
    rw [Board.plus,E.image_range hv lev ha hb im,eq]
  have he : Y.board.Edge (listFrame t) v := ⟨hv,show 0 < v.length by omega⟩
  rw [E.lt,← plus]
  exact not_lt.mpr (Y.legal.forward he pa (by rw [plus]; exact pc))

theorem transport (laws : L.Exact) (n : ℕ) : L.Transport M n :=
  ⟨E.block_cut laws n,E.carries n,E.forward n⟩

omit E in
theorem scene_of_encoding {R : ℕ → Type*} {σ : Normal.Formula R 0} {c : Normal.Codes σ}
    (C : DiagramTypes.Coding c)
    {Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams V) Prod.snd}
    (e : Encoding Y M) : C.menu.Scene M :=
  ⟨e.typed,e.sk,blocks C e,e.deadlines C.exact_menu,e.transport C.exact_menu⟩

end
end Transfer.Tree.Presentable.Encoding

#print axioms Transfer.Tree.Presentable.Encoding.transport
#print axioms Transfer.Tree.Presentable.Encoding.scene_of_encoding

