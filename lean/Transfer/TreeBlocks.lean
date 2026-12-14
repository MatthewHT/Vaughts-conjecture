/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeFibre

/-!
# Interpreting the block schemes in the numbered tree

An injective listing of a marked set may differ from its certified
presentation by a permutation. Renumbering supplies its symbol. Span
compatibility then identifies subblocks and gives the count and
closure equations in the original coordinates.
-/

namespace Transfer.Tree.Presentable.Encoding
open Concrete Concrete.Menu Configuration Finset Predimension Amalgam
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
    {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
    {M : Concrete.Model} (E : Encoding Y M)
    {v : List ℕ} {k m n u b : ℕ}

private theorem block_ordering {a : Fin k → V} (ia : Function.Injective a)
    (mark : Y.board.block v (univ.image a)) :
    ∃ (l c : ℕ) (f : Fin k → Fin l), Function.Bijective f ∧
      (l,c) ∈ L.list (v.length-1) ∧ ∀ m d (g : Fin (m+1) → Fin k),
        (Y.board.code v m (a ∘ g)).1 d ↔ L.part c d (f ∘ g) := by
  obtain ⟨l,c,y,p⟩ := ((Y.num.valid v).entry _ mark).allowed.1
  choose f hf using fun i => (p.rng (a i)).mp ((range_iff a _).mpr ⟨i,rfl⟩)
  refine ⟨l,c,f,⟨?_,?_⟩,p.mem,?_⟩
  · intro i j h
    exact ia ((hf i).symm.trans ((congrArg y h).trans (hf j)))
  · intro j
    obtain ⟨i,eq⟩ := (range_iff _ _).mp ((p.rng (y j)).mpr ⟨j,rfl⟩)
    exact ⟨i,p.inj ((hf i).trans eq)⟩
  · intro m d g
    let z : Fin (m+1) → ↥(univ.image a) := fun i => ⟨_,(range_iff a _).mpr ⟨g i,rfl⟩⟩
    exact p.placed m d (f ∘ g) z (fun i => (hf (g i)).symm)

theorem hasBlock (laws : L.Exact) (_hv : Y.board.node v) {a : Fin k → V}
    (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a) :
    L.HasBlock M (v.length-1) (fun i => E.number (.inr (v,a i))) ↔
      Y.board.block v (univ.image a) := by
  cases k with
  | zero =>
    apply iff_of_false (by rintro ⟨_,_,h⟩; exact h)
    intro h
    obtain ⟨x,hx⟩ := (Y.num.valid v).nonempty _ h
    obtain ⟨i,_⟩ := (range_iff _ _).mp hx
    exact Fin.elim0 i
  | succ k =>
    constructor
    · rintro ⟨b,_,hb⟩
      exact ((E.block _ _ a ha _).mp hb).2.1
    · intro mark
      obtain ⟨l,c,f,hf,mem,tbl⟩ := block_ordering ia mark
      obtain ⟨b,part⟩ := laws.renumber mem hf
      exact ⟨⟨(k+1,b),laws.listed mem part⟩,rfl,
        (E.block _ _ a ha _).mpr ⟨ia,mark,(tbl k b id).mpr part⟩⟩

private theorem placed (laws : L.Exact) {a : Fin (k+1) → V}
    (ia : Function.Injective a) (hb : Allowed Y v k a b) :
    (k+1,b) ∈ L.list (v.length-1) ∧ ∀ m c (g : Fin (m+1) → Fin (k+1)),
      Menu.tags (Y.board.code v) m (a ∘ g) c ↔ L.part b c g := by
  obtain ⟨l,c,f,_,mem,tbl⟩ := block_ordering ia hb.1
  have part : L.part c b f := (tbl _ b id).mp hb.2
  exact ⟨laws.listed mem part, fun m d g => (tbl m d g).trans (laws.cancel part)⟩

private theorem span (laws : L.Exact) {a : Fin (k+1) → V}
    (ia : Function.Injective a) (hb : Allowed Y v k a b) (A : Finset (Fin (k+1))) :
    (L.treeDiagrams V ((listFrame t).level v)).span (univ.image a)
      (restrictCode (Y.board.code v) (univ.image a)) (A.image a) =
      (L.span b A).image a := by
  obtain ⟨mem,tbl⟩ := placed laws ia hb
  exact laws.toLaws.span_eq (s := Menu.tags (Y.board.code v)) ia (range_iff a) mem tbl A

private theorem subblock (laws : L.Exact) {a : Fin (k+1) → V}
    (ia : Function.Injective a) (hb : Allowed Y v k a b)
    (A : Finset (Fin (k+1))) (pos : A.Nonempty) :
    Y.board.block v ((L.span b A).image a) := by
  rw [← span laws ia hb]
  exact (Y.num.valid v).parts _ hb.1 _ (image_mono _ (subset_univ _)) (image_nonempty.mpr pos)

private theorem parts_on_board (laws : L.Exact) (inj : L.InjectiveParts) {a : Fin (k+1) → V}
    (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a)
    (hb : Allowed Y v k a b) (d : ℕ) (f : Fin m → Fin (k+1)) :
    Concrete.block M (v.length-1) ((fun i => E.number (.inr (v,a i))) ∘ f) d ↔
      L.part b d f := by
  obtain ⟨mem,tbl⟩ := placed laws ia hb
  cases m with
  | zero =>
    exact iff_of_false (fun h => h) (fun h => Nat.lt_irrefl 0 (laws.pos (laws.listed mem h)))
  | succ m =>
    refine (E.block _ _ (a ∘ f) (fun i => ha _) d).trans ?_
    constructor
    · intro h
      exact (tbl m d f).mp h.2.2
    · intro h
      refine ⟨ia.comp (inj h),?_,(tbl m d f).mpr h⟩
      have eq : L.span d (univ : Finset (Fin (m+1))) = univ :=
        Subset.antisymm (subset_univ _) (laws.ext d _)
      have mark := subblock laws ia hb (univ.image f)
        (image_nonempty.mpr ⟨0,mem_univ _⟩)
      rwa [← laws.part h,eq,image_image] at mark

private theorem slice {a : Fin k → V} (A : Finset (Fin k)) :
    univ.image (a ∘ Numerical.coord A) = A.image a := by
  rw [← image_image,← map_eq_image,Numerical.coord_eq]

private theorem test_on_board (laws : L.Exact) (hv : Y.board.node v)
    {a : Fin (k+1) → V} (ha : ∀ i, Y.board.point v (a i)) (ia : Function.Injective a)
    (hb : Allowed Y v k a b) (A : Finset (Fin (k+1))) :
    L.SpanTest M (v.length-1) (E.number (.inl v)) (fun i => E.number (.inr (v,a i))) b A := by
  let B := L.span b A
  let f := Numerical.coord A
  let g := Numerical.coord B
  have hf : Function.Injective (a ∘ f) := ia.comp f.injective
  have hg : Function.Injective (a ∘ g) := ia.comp g.injective
  have ownf (j) : Y.board.point v ((a ∘ f) j) := ha _
  have owng (j) : Y.board.point v ((a ∘ g) j) := ha _
  have sub : A.image a ⊆ univ.image a := image_mono _ (subset_univ A)
  have eq := span laws ia hb A
  refine ⟨?_,(E.closure hv ownf hf owng hg).mpr ?_,?_⟩
  · have cnt := (Y.num.valid v).canonical _ hb.1 _ sub
    rw [eq,card_image_of_injective _ ia] at cnt
    have h := E.lists hv ownf hf
    apply ((E.tuple_fibre hv).table _ h.items _ h.range _).mpr
    rw [show univ.image (a ∘ f) = A.image a from slice A]
    exact cnt
  · rw [show univ.image (a ∘ f) = A.image a from slice A,
      show univ.image (a ∘ g) = B.image a from slice B]
    exact ((Y.num.valid v).closure hb.1 sub).trans eq
  · intro pos
    apply (E.hasBlock laws hv owng hg).mpr
    rw [show univ.image (a ∘ g) = B.image a from slice B]
    exact subblock laws ia hb _ (card_pos.mp pos)

theorem decode_mark {x : Fin (k+1) → ℕ} (h : Concrete.block M n x b) :
    ∃ v : List ℕ, Y.board.node v ∧ v.length-1 = n ∧ ∃ a : Fin (k+1) → V,
      (∀ i, Y.board.point v (a i)) ∧ Function.Injective a ∧
      (fun i => E.number (.inr (v,a i))) = x ∧ Allowed Y v k a b := by
  obtain ⟨u,hx⟩ := E.valid_block n k _ b h
  obtain ⟨v,hv,len,rfl⟩ := E.node_of_owner (hx.1 0)
  have eq : v.length-1 = n := by omega
  subst n
  obtain ⟨a,ha,ia,rfl⟩ := E.decode_tuple hv hx
  exact ⟨v,hv,rfl,a,ha,ia,rfl,((E.block _ _ a ha b).mp h).2⟩

include E in
theorem block_rules (laws : L.Exact) (inj : L.InjectiveParts) (n : ℕ) : L.Blocks M n := by
  refine ⟨E.numerical n,fun k d x h => E.valid_count n k x d h,?_,?_⟩
  · intro k b x h
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨v,hv,rfl,a,ha,ia,rfl,hb⟩ := E.decode_mark h
      exact ⟨(placed laws ia hb).1,E.number (.inl v),
        (E.strong hv ha ia).mpr ((Y.num.valid v).strong _ hb.1),
        E.test_on_board laws hv ha ia hb⟩
  · intro k b m d x h f
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨v,_,rfl,a,ha,ia,rfl,hb⟩ := E.decode_mark h
      exact E.parts_on_board laws inj ha ia hb d f

open DiagramTypes Normal
universe w

theorem blocks {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
    {Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams V) Prod.snd}
    (E : Encoding Y M) (n : ℕ) : C.menu.Blocks M n :=
  E.block_rules C.exact_menu (fun h => C.part_injective h) n

end
end Transfer.Tree.Presentable.Encoding
#print axioms Transfer.Tree.Presentable.Encoding.hasBlock
#print axioms Transfer.Tree.Presentable.Encoding.blocks
