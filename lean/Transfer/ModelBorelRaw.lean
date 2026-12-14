/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelColumn
import Transfer.TreeNormalized

/-!
# The tables read back along the numbering

On resolved tuples the visible block symbols recover both components
of the colour. On all other tuples the raw table uses the common
background. Missing edge values and pending deadlines are preserved.
-/

namespace Transfer.Tree.Presentable.Encoding
open Concrete Concrete.Menu Finset Predimension Predimension.Amalgam Relabel
open Normal Normal.Admission DiagramTypes
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} {C : Coding c}
  {V I : Type} [LinearOrder I] {t : ℕ → I}
  {Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams V) Prod.snd}
  {M : Concrete.Model} (e : Encoding Y M)
  {v : List ℕ} {a : V} {W Z : Finset V}

/-- A subtuple with a positive tag on a block already enumerates a block. -/
theorem rawSupported {k b} {x : Fin (k+1) → V} (h : Y.board.block v W)
    (sub : ∀ i, x i ∈ W) (tag : (Y.board.code v k x).1 b) :
    Function.Injective x ∧ Y.board.block v (univ.image x) := by
  obtain ⟨l,a,y,sh⟩ := ((Y.num.valid v).entry W h).allowed.1
  choose f hf using fun i => (sh.rng _).mp (sub i)
  have eq : y ∘ f = x := funext hf
  have placed (m r) (g : Fin (m+1) → Fin l) :
      Menu.tags (Y.board.code v) m (y ∘ g) r ↔ C.menu.part a r g :=
    sh.placed m r g (fun i => ⟨y (g i),(sh.rng _).mpr ⟨g i,rfl⟩⟩) (fun _ => rfl)
  have part : C.menu.part a b f := (placed k b f).mp (by rw [eq]; exact tag)
  constructor
  · rw [← eq]
    exact sh.inj.comp (C.part_injective part)
  · have inside : (univ.image f).image y ⊆ W := by
      rw [image_image,eq]
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact sub i
    have ne : ((univ.image f).image y).Nonempty :=
      image_nonempty.mpr (image_nonempty.mpr ⟨0,mem_univ _⟩)
    have full : C.menu.span b (univ : Finset (Fin (k+1))) = univ :=
      Subset.antisymm (subset_univ _) (C.laws.ext b _)
    have mark := (Y.num.valid v).parts W h _ inside ne
    change Y.board.block v ((C.menu.diagrams ((listFrame t).level v - 1) V).span W
      (restrictCode (Menu.tags (Y.board.code v)) W) ((univ.image f).image y)) at mark
    rw [C.laws.span_eq sh.inj sh.rng sh.mem placed,← C.laws.part part,full,image_image,eq] at mark
    exact mark

theorem rawMark (hw : Within (Y.board.point v) W) :
    Y.board.block v W ↔ numbered M (v.length-1) (e.rawHome v) (e.rawPush v W) := by
  constructor
  · intro h
    obtain ⟨l,b,x,sh⟩ := ((Y.num.valid v).entry W h).allowed.1
    cases l with
    | zero => exact (Nat.lt_irrefl 0 (C.laws.pos sh.mem)).elim
    | succ l =>
      have sub (i) : x i ∈ W := (sh.rng _).mpr ⟨i,rfl⟩
      have hx (i) := hw _ (sub i)
      have eq : W = univ.image x := by ext z; simp [sh.rng z]
      have tag : (Y.board.code v l x).1 b :=
        (sh.placed l b id (fun i => ⟨x i,sub i⟩) (fun _ => rfl)).mpr (C.laws.refl sh.mem)
      exact ⟨_,b,_,e.rawItems hx sh.inj,(e.block v l x hx b).mpr
        ⟨sh.inj,by rw [← eq]; exact h,tag⟩,by rw [rawPush,eq,image_image]⟩
  · rintro ⟨l,b,z,_,hb,eq⟩
    cases l with
    | zero => exact False.elim hb
    | succ l =>
      have pre (i) : ∃ a ∈ W, e.rawName v a = z i :=
        mem_image.mp (show z i ∈ e.rawPush v W from eq.symm ▸ mem_image_of_mem z (mem_univ i))
      choose x hx ex using pre
      have hname : e.rawName v ∘ x = z := funext ex
      subst z
      have all (i) := hw _ (hx i)
      have m := ((e.block v l x all b).mp hb).2.1
      have range : W = univ.image x := by
        apply Subset.antisymm
        · intro a ha
          have inZ : e.rawName v a ∈ univ.image (e.rawName v ∘ x) := eq ▸ mem_image_of_mem _ ha
          obtain ⟨j,hj,r⟩ := mem_image.mp inZ
          exact mem_image.mpr ⟨j,hj,e.rawDistinct v (all j) (hw _ ha) r⟩
        · intro a ha
          obtain ⟨j,_,rfl⟩ := mem_image.mp ha
          exact hx j
      rwa [range]

theorem rawCovered {k} (x : Fin (k+1) → V) (hx : ∀ i, Y.board.point v (x i)) :
    (∃ W, Y.board.block v W ∧ ∀ i, x i ∈ W) ↔ joint M (v.length-1) (e.rawHome v) (e.rawName v ∘ x) := by
  constructor
  · rintro ⟨B,hb,h⟩
    exact ⟨_,(e.rawMark (Y.valid.internal hb)).mp hb,fun i => mem_image_of_mem _ (h i)⟩
  · rintro ⟨W,m,h⟩
    obtain ⟨B,hb,rfl⟩ := e.rawPreimage (Y.valid.support (hx 0)) (numbered_internal m)
    exact ⟨_,(e.rawMark hb).mpr m,fun i => (e.rawMember hb (hx i)).mp (h i)⟩

variable (s : C.menu.Scene M) {base : TupleCode V Colour}

theorem rawPrinted {k} (h : ∀ v k (x : Fin (k+1) → V),
    ¬(∃ W, Y.board.block v W ∧ ∀ i, x i ∈ W) → Y.board.code v k x = base k x) (x : Fin (k+1) → V)
    (hx : ∀ i, Y.board.point v (x i)) :
    Y.board.code v k x =
      readCode s (v.length-1) (e.rawHome v) (e.rawName v) base k x := by
  unfold readCode
  rw [← e.rawCovered x hx]
  split
  next hit =>
    obtain ⟨W,hw,sub⟩ := hit
    apply Prod.ext
    · funext b
      apply propext
      change _ ↔ Concrete.block M (v.length-1) (e.rawName v ∘ x) b
      constructor
      · intro tag
        obtain ⟨inj,m⟩ := rawSupported hw sub tag
        exact (e.block _ _ _ hx _).mpr ⟨inj,m,tag⟩
      · exact fun r => ((e.block _ _ _ hx _).mp r).2.2
    · apply propext
      let y := x (Fin.last k)
      have hy : Within (Y.board.point v) {y} := by
        intro a ha
        obtain rfl := mem_singleton.mp ha
        exact hx _
      have eq := e.rawCloses s hy
      rw [show e.rawPush v {y} = {e.rawName v y} from image_singleton _ _] at eq
      change (Y.board.code v k x).2 ↔
        e.rawName v (x 0) ∈ Amalgam.Closure.close (e.rawCol v s).D {e.rawName v y}
      rw [← eq,e.rawMember (Y.valid.closed hy) (hx 0),Y.num.closure _ _ hy,
        (Y.num.valid v).closure hw (singleton_subset_iff.mpr (sub _))]
      let z : Fin (k+1) → ↥W := fun i => ⟨x i,sub i⟩
      exact ((Y.num.valid v).entry _ hw).allowed.2 k z
  next missed => exact h v k x missed

include s in
theorem rawGraph (hv : Y.board.Edge (listFrame t) v) (ha : Y.board.point v.tail a) :
    Y.board.edge v a = readEdge (listFrame t) M e.slot e.number v a := by
  have pos : 2 ≤ v.length := by
    have h := e.one _ _ ha
    rw [List.length_tail] at h
    omega
  have map (z) : Scene.move M (v.length-2) (e.rawHome v) (e.rawName v.tail a) = some z ↔
      ∃ b, Y.board.edge v a = some b ∧ z = e.rawName v b :=
    s.move_iff.trans (e.edges v hv.1 pos a ha z)
  change Y.board.edge v a = if 2 ≤ v.length then
    (Scene.move M (v.length-2) (e.rawHome v) (e.rawName v.tail a)).bind (dec e.slot) else none
  rw [ite_eq_left pos]
  cases he : Y.board.edge v a with
  | some b =>
    rw [(map _).mpr ⟨b,he,rfl⟩]
    exact (e.rawRestore (Y.valid.next hv ha he)).symm
  | none =>
    cases hm : Scene.move M (v.length-2) (e.rawHome v) (e.rawName v.tail a) with
    | none => rfl
    | some z =>
      obtain ⟨b,hb,_⟩ := (map _).mp hm
      rw [he] at hb
      contradiction

theorem rawTime (h : Y.board.Pending v W) :
    Y.d v W = readTime (listFrame t) M e.value e.number v W := by
  let X := e.rawPush v W
  have positive : 0 < X.card := card_pos.mpr (image_nonempty.mpr h.2.1)
  have row : ∀ (l : ℕ) (x : Fin l → ℕ), Function.Injective x → univ.image x = X →
      ∀ z, Concrete.deadline M (v.length-1) x z ↔ z = e.i (Y.d v W) := by
    intro l x inj eq z
    cases l with
    | zero => rw [← eq] at positive; simp at positive
    | succ k =>
      have pre (j) : ∃ a ∈ W, e.rawName v a = x j :=
        mem_image.mp (show x j ∈ X from eq ▸ mem_image_of_mem x (mem_univ j))
      choose y hy ey using pre
      have eqy : e.rawName v ∘ y = x := funext ey
      subst x
      have complete : univ.image y = W := by
        rw [← image_image] at eq
        have ht : Within (Y.board.point v) (univ.image y) := by
          intro a ha
          obtain ⟨j,_,rfl⟩ := mem_image.mp ha
          exact h.1 _ (hy _)
        exact (e.rawUnpush ht).symm.trans ((congrArg (unpack e.slot) eq).trans (e.rawUnpush h.1))
      exact (e.deadline _ _ y (fun j => h.1 _ (hy j)) z).trans (by
        rw [complete]
        exact and_iff_right (show Function.Injective y from fun _ _ q =>
          inj (congrArg (e.rawName v) q)) |>.trans (and_iff_right h))
  have val := row _ (Scene.enumerate X) (Numerical.coord X).injective (Scene.enumeration X)
  unfold readTime
  split
  next hz => exact ((congrArg e.value ((val _).mp hz.choose_spec)).trans (e.val_inv _)).symm
  next hn => exact (hn ⟨_,(val _).mpr rfl⟩).elim

theorem agrees_of_off (h : ∀ v k (x : Fin (k+1) → V),
    ¬(∃ W, Y.board.block v W ∧ ∀ i, x i ∈ W) → Y.board.code v k x = base k x) :
    (raw (listFrame t) s e.value e.slot e.number base).Agrees Y where
  count _ _ hw := e.rawTable s hw
  closure _ _ hw := by
    have eq := e.rawCloses s hw
    exact (e.rawUnpush (Y.valid.closed hw)).symm.trans (congrArg (unpack e.slot) eq)
  block _ _ hw := e.rawMark hw
  code _ _ x hx := e.rawPrinted s h x hx
  edge _ _ hv ha := e.rawGraph s hv ha
  deadline _ _ h := e.rawTime h

theorem agrees (h : Default Y base) :
    (raw (listFrame t) s e.value e.slot e.number base).Agrees Y :=
  e.agrees_of_off s h.off

end
end Transfer.Tree.Presentable.Encoding

#print axioms Transfer.Tree.Presentable.Encoding.agrees

