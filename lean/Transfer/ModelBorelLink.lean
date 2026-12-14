/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelRetain
import Transfer.ModelBorelRaw
import Transfer.TreeMenuGeometry

/-!
# The numbered copy of the distinguished chain

The distinguished path in the numbered structure reads the same
individuals and the same partial successor maps. In particular, absence
of a successor can be checked before the survivor quotient is taken.
-/

namespace Transfer.Concrete.Readout

open Normal Normal.Admission DiagramTypes _root_.Transfer.Tree Finset
open Predimension.Amalgam Sorted.Signature
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} {C : Coding c}
  {V I : Type} [LinearOrder I] {t : ℕ → I}
  {Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams V) Prod.snd}
  {T : L.Theory} {M : Input T} {P : Path C M} {s : C.menu.Scene M.val.val}

private theorem depth (n) : (zeroPath n).length - 1 = n :=
  by simp [zeroPath]

private theorem tails (n) : (zeroPath (n+1)).tail = zeroPath n :=
  by simp [zeroPath,List.replicate_succ]

theorem Fibre.linked (F : Fibre s P) (e : Presentable.Encoding Y M.val.val)
    (node : ∀ n, Y.board.node (zeroPath n))
    (path : ∀ n, row.path M (n+1) = e.number (.inl (zeroPath n))) :
    Nonempty (Linked Y.board zeroPath P) := by
  have pre (x : P.X) : ∃ a,
      Y.board.point (zeroPath (P.D.level x)) a ∧
      e.rawName (zeroPath (P.D.level x)) a = F.num x := by
    apply e.rawDecode (node _)
    change Concrete.owner M.val.val ((zeroPath (P.D.level x)).length-1) (F.num x) (e.rawHome (zeroPath (P.D.level x)))
    rw [depth]
    have h := F.owner e.typed x
    rw [path] at h
    exact h
  choose f pt eq using pre
  have names {x n} (hn : P.D.level x = n) : e.rawName (zeroPath n) (f x) = F.num x :=
    hn ▸ eq x
  have atNode {x n} (hn : P.D.level x = n) : Y.board.point (zeroPath n) (f x) :=
    hn ▸ pt x
  have inside {B : Finset P.X} {n} (lev : ∀ x ∈ B, P.D.level x = n) :
      Predimension.Amalgam.Within (Y.board.point (zeroPath n)) (B.image f) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact atNode (lev x hx)
  refine ⟨⟨f,?_,pt,?_,?_,?_,?_,?_,fun _ _ _ h => (F.level h).1⟩⟩
  · intro x y h r
    apply P.h.tag.injective
    rw [F.tag,F.tag,h,← names h,← eq y,r]
  · intro n a ha
    have own := e.own _ _ ha
    rw [depth,← path] at own
    obtain ⟨x,hx,h⟩ := F.onto e.typed own
    exact ⟨x,hx,e.rawDistinct _ (atNode hx) ha ((names hx).trans h)⟩

  · intro x y h
    let n := P.D.level x
    have two : 2 ≤ (zeroPath (n+1)).length := by simp [zeroPath]
    have tail : Y.board.point (zeroPath (n+1)).tail (f x) := by
      rw [tails]; exact pt x
    have g := e.edges _ (node (n+1)) two (f x) tail (F.num y)
    change Concrete.edge _ _ _ (e.rawName _ (f x)) _ ↔
      ∃ a, Y.board.edge _ _ = some a ∧ F.num y = e.rawName _ a at g
    rw [show (zeroPath (n+1)).length - 2 = n by simp [zeroPath],
      tails,eq,← path] at g
    rw [F.edge x y h]
    refine g.trans ⟨?_,fun k => ⟨_,k,(names h).symm⟩⟩
    rintro ⟨a,k,r⟩
    have ha : Y.board.point (zeroPath (n+1)) a :=
      Y.valid.next ⟨node _,by change 0 < (zeroPath (n+1)).length; omega⟩ tail k
    exact e.rawDistinct _ ha (atNode h) (r.symm.trans (names h).symm) ▸ k
  · intro B n lev m
    apply F.mark B n lev
    have w := (e.rawMark (inside lev)).mp m
    have num : e.rawPush (zeroPath n) (B.image f) = B.image F.num := by
      rw [Presentable.Encoding.rawPush,image_image]
      exact image_congr fun x hx => names (lev x hx)
    rw [depth,num] at w
    rw [path]
    exact w
  · intro B n lev m x hx y hy rel
    apply F.order
    have px := atNode (lev x hx)
    have py := atNode (lev y hy)
    have hle := (C.tree_singleton Y.num m (mem_image_of_mem f hx)
      (mem_image_of_mem f hy)).mp rel
    have one : Predimension.Amalgam.Within (Y.board.point (zeroPath n)) {f y} := by
      simpa [Predimension.Amalgam.Within] using py
    have hmem := (e.rawMember (Y.valid.closed one) px).mpr hle
    rw [e.rawCloses s one,Presentable.Encoding.rawPush,image_singleton,
      names (lev x hx),names (lev y hy)] at hmem
    unfold Presentable.Encoding.rawCol at hmem
    rw [depth] at hmem
    rw [lev x hx,path]
    exact hmem
  · intro n B m k b z btag y _ tag
    have hy (j) := F.level (tag j)
    have used (j) : Y.board.point (zeroPath n) (f (y j)) := atNode (hy j).1
    have pr := e.block (zeroPath n) k (f ∘ y) used b
    rw [depth,show (fun j => e.number (.inr (zeroPath n,(f ∘ y) j))) = z from
      funext fun j => (names (hy j).1).trans (hy j).2] at pr
    exact (pr.mp btag).2.2

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.Fibre.linked

