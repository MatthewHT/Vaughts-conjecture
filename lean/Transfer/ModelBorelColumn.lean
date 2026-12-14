/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePresentation
import Transfer.TreeLayout

/-!
# Transport of the numerical columns by a numbering of the tree

The count predicates determine the predimension of every finite set.
Thus the bijections of the fibres transport strength and the least
strong supersets, even on fibres of infinite cardinality.
-/

namespace Transfer.Tree.Presentable.Encoding
open Concrete Concrete.Menu Finset Predimension Predimension.Amalgam Relabel
open scoped Classical
noncomputable section

set_option maxHeartbeats 750000
variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  {M : Concrete.Model} (e : Encoding Y M)
  {v : List ℕ} {a : V} {W Z : Finset V}

def rawHome (v : List ℕ) := e.number (.inl v)
def rawName := enc e.number
def rawPush (v : List ℕ) (W : Finset V) := W.image (e.rawName v)
abbrev rawFibre (v : List ℕ) := Owned M (v.length - 1) (e.rawHome v)

theorem rawRestore (ha : Y.board.point v a) : dec e.slot (e.rawName v a) = some a := by
  have s : e.slot (e.rawName v a) = Sum.inr (v,a) := e.inverse _ ha
  rw [dec,s]

theorem rawDistinct (v : List ℕ) : Set.InjOn (e.rawName v) {a | Y.board.point v a} := by
  intro a ha b hb h
  exact Option.some.inj ((e.rawRestore ha).symm.trans ((congrArg (dec e.slot) h).trans (e.rawRestore hb)))

theorem rawDecode (hv : Y.board.node v) {i : ℕ} (hi : e.rawFibre v i) :
    ∃ a, Y.board.point v a ∧ e.rawName v a = i := by
  have pt : mem M (.rep (v.length - 1)) i :=
    e.typed.support (n := 2) ⟨.owner (v.length - 1),rfl⟩ ![i,e.rawHome v] hi 0
  obtain ⟨k,u,inv⟩ := e.point _ _ pt
  have own := (e.owner _ _ _ hi).trans (e.inverse (.inl v) hv)
  cases h : e.slot i with
  | inl w => rw [h] at k; contradiction
  | inr p =>
    rcases p with ⟨w,a⟩
    rw [h] at own u inv
    obtain rfl : w = v := Sum.inl.inj own
    exact ⟨a,u,inv⟩

theorem rawCarried (hw : Within (Y.board.point v) W) : Within (e.rawFibre v) (e.rawPush v W) := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact e.own _ _ (hw _ ha)

theorem rawMember (hw : Within (Y.board.point v) W) (ha : Y.board.point v a) :
    e.rawName v a ∈ e.rawPush v W ↔ a ∈ W := by
  constructor
  · intro h
    obtain ⟨b,hb,r⟩ := mem_image.mp h
    exact e.rawDistinct v (hw _ hb) ha r ▸ hb
  · exact fun h => mem_image_of_mem _ h

theorem rawSub (hw : Within (Y.board.point v) W) (hz : Within (Y.board.point v) Z) :
    e.rawPush v W ⊆ e.rawPush v Z ↔ W ⊆ Z :=
  ⟨fun h _ ha => (e.rawMember hz (hw _ ha)).mp (h (mem_image_of_mem _ ha)),
    fun h => image_mono _ h⟩

theorem rawUnpush (hw : Within (Y.board.point v) W) : unpack e.slot (e.rawPush v W) = W := by
  ext a
  rw [mem_unpack]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact Option.some.inj ((e.rawRestore (hw _ hx)).symm.trans h) ▸ hx
  · exact fun hx => ⟨_,mem_image_of_mem (e.rawName v) hx,e.rawRestore (hw _ hx)⟩

theorem rawPreimage (hv : Y.board.node v) {A} (hA : Within (e.rawFibre v) A) :
    ∃ W, Within (Y.board.point v) W ∧ e.rawPush v W = A := by
  have good : Within (Y.board.point v) (unpack e.slot A) := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_unpack.mp ha
    obtain ⟨b,hb,rfl⟩ := e.rawDecode hv (hA _ hi)
    exact Option.some.inj ((e.rawRestore hb).symm.trans h) ▸ hb
  refine ⟨_,good,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,h⟩ := mem_unpack.mp ha
    obtain ⟨b,hb,rfl⟩ := e.rawDecode hv (hA _ hj)
    exact Option.some.inj ((e.rawRestore hb).symm.trans h) ▸ hj
  · intro hi
    obtain ⟨b,hb,rfl⟩ := e.rawDecode hv (hA _ hi)
    exact mem_image_of_mem _ (mem_unpack.mpr ⟨_,hi,e.rawRestore hb⟩)

theorem rawItems {n : ℕ} {x : Fin n → V} (hx : ∀ i, Y.board.point v (x i))
    (inj : Function.Injective x) : Items M (v.length-1) (e.rawHome v) (e.rawName v ∘ x) :=
  ⟨fun i => e.own _ _ (hx i),fun i j h => inj (e.rawDistinct v (hx i) (hx j) h)⟩

variable (s : L.Scene M)

def rawCol (v : List ℕ) (s : L.Scene M) := s.column (v.length - 1) (e.rawHome v)

theorem rawTable (hw : Within (Y.board.point v) W) :
    (Y.num.D v).d (W.subtype (Y.board.point v)) =
    (e.rawCol v s).D.d ((e.rawPush v W).subtype (e.rawFibre v)) := by
  by_cases he : W = ∅
  · subst W
    rw [rawPush,image_empty,show (∅ : Finset V).subtype (Y.board.point v) = ∅ by ext; simp,
      show (∅ : Finset ℕ).subtype (e.rawFibre v) = ∅ by ext; simp]
    exact (Nat.eq_zero_of_le_zero (by simpa using (Y.num.D v).d_upper ∅)).trans
      (Nat.eq_zero_of_le_zero (by simpa using (e.rawCol v s).D.d_upper ∅)).symm
  have list : ∃ (k : ℕ) (x : Fin (k+1) → V), Function.Injective x ∧ univ.image x = W := by
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have h : ∃ x : Fin W.card ↪ V, univ.image x = W :=
      ⟨Numerical.coord W, by rw [← map_eq_image,Numerical.coord_eq]⟩
    cases hq : W.card with
    | zero => omega
    | succ k =>
      rw [hq] at h
      obtain ⟨x,hx⟩ := h
      exact ⟨k,x,x.injective,hx⟩
  obtain ⟨k,x,inj,rfl⟩ := list
  have hx (j) := hw _ (mem_image_of_mem x (mem_univ j))
  have printed := (e.count v k x hx _).mpr ⟨inj,rfl⟩
  have eq := ((e.rawCol v s).count _ (e.rawItems hx inj) _).mp printed
  rw [← image_image] at eq
  exact eq.symm

theorem rawWeight (hw : Within (Y.board.point v) W) :
    (Y.num.D v).δ (W.subtype (Y.board.point v)) =
    (e.rawCol v s).D.δ ((e.rawPush v W).subtype (e.rawFibre v)) := by
  unfold Node.δ
  rw [e.rawTable s hw,hw.card,(e.rawCarried hw).card,rawPush,
    card_image_iff.mpr (show Set.InjOn (e.rawName v) ↑W from fun _ x _ y =>
      e.rawDistinct v (hw _ x) (hw _ y))]

theorem rawStrength (hv : Y.board.node v) (hw : Within (Y.board.point v) W) :
    Amalgam.Strong (Y.num.D v) W ↔ Amalgam.Strong (e.rawCol v s).D (e.rawPush v W) := by
  rw [Amalgam.strong_iff _ hw,Amalgam.strong_iff _ (e.rawCarried hw)]
  constructor
  · intro h A ha
    obtain ⟨Z,hz,rfl⟩ := e.rawPreimage hv ha
    intro sub ne
    rw [← e.rawWeight s hw,← e.rawWeight s hz]
    exact h _ hz ((e.rawSub hw hz).mp sub) (fun eq => ne (congrArg (e.rawPush v) eq))
  · intro h Z hz sub ne
    rw [e.rawWeight s hw,e.rawWeight s hz]
    exact h _ (e.rawCarried hz) ((e.rawSub hw hz).mpr sub) (fun eq => ne ((e.rawUnpush hw).symm.trans
      ((congrArg (unpack e.slot) eq).trans (e.rawUnpush hz))))

theorem rawCloses (hw : Within (Y.board.point v) W) :
    e.rawPush v (Y.board.close v W) = Amalgam.Closure.close (e.rawCol v s).D (e.rawPush v W) := by
  rw [Y.num.closure _ _ hw]
  by_cases h : W = ∅
  · simp [h,rawPush]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  have hv := Y.valid.support (hw _ ha)
  have hc := Amalgam.Closure.within (Y.num.D v) W
  have ht := Amalgam.Closure.within (e.rawCol v s).D (e.rawPush v W)
  apply Subset.antisymm
  · obtain ⟨Z,hz,eq⟩ := e.rawPreimage hv ht
    rw [← eq]
    apply (e.rawSub hc hz).mpr
    apply Amalgam.Closure.minimal _ hz
    · apply (e.rawSub hw hz).mp
      rw [eq]
      exact Amalgam.Closure.extensive _ (e.rawCarried hw)
    · apply (e.rawStrength s hv hz).mpr
      rw [eq]
      exact Amalgam.Closure.strong _ _
  · exact Amalgam.Closure.minimal _ (e.rawCarried hc)
      ((e.rawSub hw hc).mpr (Amalgam.Closure.extensive _ hw))
      ((e.rawStrength s hv hc).mp (Amalgam.Closure.strong _ _))

end
end Transfer.Tree.Presentable.Encoding

#print axioms Transfer.Tree.Presentable.Encoding.rawCloses

