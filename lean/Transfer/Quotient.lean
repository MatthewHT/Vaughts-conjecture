/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Ideals
import Mathlib.Order.Lattice
import Mathlib.Data.Set.Finite.Basic

/-!
# The order on the quotient of surviving representatives

There is no assumed order on classes. Local comparisons are transported
in both directions along the continuing blocks. Any two classes eventually
occur together. This is sufficient even for checking a least upper bound
against an upper bound outside the original block.
-/
namespace Audit.Ideals.System

universe u v
variable {R : Type u} {B : Type v} {S : System R B}

structure OrderedBlocks (S : System R B) : Prop where
  finite : ∀ b, {x | S.mem b x}.Finite
  joint : ∀ p q, ∃ b, S.occurs b p ∧ S.occurs b q
  refl : ∀ b x, S.mem b x → S.localLE b x x
  antisymm : ∀ b x y, S.mem b x → S.mem b y → S.localLE b x y → S.localLE b y x → x = y
  trans : ∀ b x y z, S.mem b x → S.mem b y → S.mem b z →
    S.localLE b x y → S.localLE b y z → S.localLE b x z
  join : ∀ b x y, S.mem b x → S.mem b y →
    ∃ z, S.mem b z ∧ S.localLE b x z ∧ S.localLE b y z ∧
      ∀ w, S.mem b w → S.localLE b x w → S.localLE b y w → S.localLE b z w
  reflect : ∀ b x y, S.mem b x → S.mem b y →
    S.localLE (S.up b) (S.step x) (S.step y) → S.localLE b x y
  agree : ∀ b c x y, S.mem b x → S.mem b y → S.mem c x → S.mem c y →
    S.localLE b x y → S.localLE c x y

namespace OrderedBlocks
variable (H : OrderedBlocks S)
include H

theorem reflect_walk (n : ℕ) {b : B} {x y : R} (hx : S.mem b x) (hy : S.mem b y)
    (h : S.localLE (walk S.up n b) (walk S.step n x) (walk S.step n y)) :
    S.localLE b x y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (H.reflect _ _ _ (S.walk_mem n hx) (S.walk_mem n hy) h)

/-- Transport a second reading until the upper representatives agree.
The lower ones now lie in a common block and have equal classes, hence agree. -/
theorem local_iff {b : B} {x y : R} (hx : S.mem b x) (hy : S.mem b y) :
    S.below (S.cls x) (S.cls y) ↔ S.localLE b x y := by
  constructor
  · rintro ⟨c,u,v,hu,hv,huv,ex,ey⟩
    obtain ⟨i,j,hij⟩ := S.merged ey
    have hu' := S.walk_mem i hu
    have hv' := S.walk_mem i hv
    have huv' := S.walk_mono i hu hv huv
    have hx' := S.walk_mem j hx
    have hy' := S.walk_mem j hy
    rw [hij] at hv' huv'
    have hu'' := S.overlap _ _ _ _ hu' hv' hy' huv'
    have e := S.faithful hu'' hx' ((S.walk_cls i u).trans (ex.trans (S.walk_cls j x).symm))
    rw [e] at hu' huv'
    exact H.reflect_walk j hx hy (H.agree _ _ _ _ hu' hv' hx' hy' huv')
  · exact fun h => ⟨b,x,y,hx,hy,h,rfl,rfl⟩

theorem reflQ (p : S.Decoded) : S.below p p := by
  obtain ⟨b,⟨x,hx,rfl⟩,_⟩ := H.joint p p
  exact (H.local_iff hx hx).mpr (H.refl _ _ hx)

theorem antisymmQ {p q : S.Decoded} (hp : S.below p q) (hq : S.below q p) : p = q := by
  obtain ⟨b,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩ := H.joint p q
  exact congrArg S.cls (H.antisymm b x y hx hy
    ((H.local_iff hx hy).mp hp) ((H.local_iff hy hx).mp hq))

theorem transQ {p q r : S.Decoded} (hp : S.below p q) (hq : S.below q r) :
    S.below p r := by
  obtain ⟨b,⟨z,hz,rfl⟩,_⟩ := H.joint r r
  obtain ⟨y,hy,rfl⟩ := S.downward hz hq
  obtain ⟨x,hx,rfl⟩ := S.downward hy hp
  exact (H.local_iff hx hz).mpr (H.trans b x y z hx hy hz
    ((H.local_iff hx hy).mp hp) ((H.local_iff hy hz).mp hq))

/-- Compare the local join to an arbitrary upper bound by putting that
bound and the local join in a third block. Its join lies below the old
join, so it also occurs in the old block. -/
theorem joinQ (p q : S.Decoded) :
    ∃ s, S.below p s ∧ S.below q s ∧
      ∀ r, S.below p r → S.below q r → S.below s r := by
  obtain ⟨b,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩ := H.joint p q
  obtain ⟨z,hz,hxz,hyz,hmin⟩ := H.join b x y hx hy
  have xz := (H.local_iff hx hz).mpr hxz
  have yz := (H.local_iff hy hz).mpr hyz
  refine ⟨S.cls z,xz,yz,?_⟩
  intro r xr yr
  obtain ⟨c,⟨w,hw,ew⟩,⟨v,hv,rfl⟩⟩ := H.joint (S.cls z) r
  obtain ⟨a,ha,ea⟩ := S.downward hv xr
  obtain ⟨d,hd,ed⟩ := S.downward hv yr
  obtain ⟨u,hu,hau,hdu,hmin'⟩ := H.join c a d ha hd
  have cuw := hmin' w hw
    ((H.local_iff ha hw).mp (by rw [ea,ew]; exact xz))
    ((H.local_iff hd hw).mp (by rw [ed,ew]; exact yz))
  have cuv := hmin' v hv
    ((H.local_iff ha hv).mp (by rw [ea]; exact xr))
    ((H.local_iff hd hv).mp (by rw [ed]; exact yr))
  have uz := (H.local_iff hu hw).mpr cuw
  rw [ew] at uz
  obtain ⟨k,hk,ek⟩ := S.downward hz uz
  have zk := hmin k hk
    ((H.local_iff hx hk).mp (by rw [← ea,ek]; exact (H.local_iff ha hu).mpr hau))
    ((H.local_iff hy hk).mp (by rw [← ed,ek]; exact (H.local_iff hd hu).mpr hdu))
  have zu := (H.local_iff hz hk).mpr zk
  rw [ek] at zu
  exact H.transQ zu ((H.local_iff hu hv).mpr cuv)

@[instance_reducible]
noncomputable def order (H : OrderedBlocks S) : SemilatticeSup S.Decoded where
  le := S.below
  lt x y := S.below x y ∧ ¬ S.below y x
  lt_iff_le_not_ge := by intros; rfl
  le_refl := H.reflQ
  le_trans _ _ _ := H.transQ
  le_antisymm _ _ := H.antisymmQ
  sup x y := (H.joinQ x y).choose
  le_sup_left x y := (H.joinQ x y).choose_spec.1
  le_sup_right x y := (H.joinQ x y).choose_spec.2.1
  sup_le x y z := (H.joinQ x y).choose_spec.2.2 z

theorem finite_principal (p : S.Decoded) : {q | S.below q p}.Finite := by
  obtain ⟨b,⟨x,hx,rfl⟩,_⟩ := H.joint p p
  apply ((H.finite b).image S.cls).subset
  intro q hq
  exact S.downward hx hq

end OrderedBlocks
end Audit.Ideals.System

#print axioms Audit.Ideals.System.OrderedBlocks.order
#print axioms Audit.Ideals.System.OrderedBlocks.finite_principal
