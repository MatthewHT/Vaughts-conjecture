/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeAmalgamTree

/-!
# Closed finite copies in the tree

Every prescribed finite set of vertices and representatives is included
in a finite parent-closed subtree with strong fibres. Forward closure and
least strong closure at a node are computed after its parent, so no
iteration through different fibres is required.
-/

namespace Transfer.Predimension.Amalgam
open Finset Audit.Strength
open scoped Classical
noncomputable section

universe u
variable {V : Type} {N : ℕ} {P B : V → Prop} {A : Finset V}

def carrier (A : Finset V) (x : V) : Prop := x ∈ A

/-- Restrict the numerical table to a finite strong subset. -/
theorem induced [Countable V] (D : Node (Subtype B) N)
    (within : Within B A) (strong : Strong D A) :
    ∃ F : Node (Subtype (carrier A)) N, Extension F D := by
  let C := carrier A
  obtain ⟨S,b,h⟩ := symbols D
  let U := fun x : Subtype C => S x.val
  have count (X : Finset (Subtype C)) :
      D.d ((up X).subtype B) = (X.biUnion U).card := by
    rw [h,up_biUnion]
  let F : Node (Subtype C) N :=
    { d := fun X => D.d ((up X).subtype B)
      symbols := fun _ => ⟨ℕ,inferInstance,U,fun x _ => b x.val,fun X _ => count X⟩
      growth := by
        intro X
        have inside : Within B (up X) := (within_up X).down within
        have g := D.growth ((up X).subtype B)
        rwa [inside.card,up_card] at g }
  refine ⟨F,within,?_,?_⟩
  · intro X hx
    change _ = D.d ((up (X.subtype C)).subtype B)
    rw [Within.up_eq (B := C) hx]
  · refine ⟨fun _ _ => rfl,?_⟩
    intro Y _ ne
    have e : Y.filter (fun x => C x.val) = Y ∩ A.subtype B := by
      ext x
      rw [mem_filter,mem_inter,mem_subtype]
      rfl
    change Y.filter (fun x => C x.val) ≠ Y at ne
    change D.δ (Y.filter (fun x => C x.val)) < D.δ Y
    rw [e] at ne ⊢
    exact ((D.data.strong_iff _).mp strong).2 _ rfl ne

theorem Decorated.induced {K : ℕ → Type u} {J : Diagrams V K}
    {D : Node (Subtype B) N} {F : Node (Subtype P) N}
    {b : Finset V → Prop} {s : TupleCode V K}
    (h : Decorated J D b s) (ext : Extension F D) :
    Decorated J F (fun X => b X ∧ Within P X) s := by
  refine ⟨fun _ hb => hb.2,fun _ hb => h.nonempty _ hb.1,fun _ hb => h.entry _ hb.1,
    ?_,?_,fun X hx => (ext.strong_iff_within hx.2).mp (h.strong X hx.1)⟩
  · intro X hx Y sub ne
    exact ⟨h.parts X hx.1 Y sub ne,hx.2.mono ((h.entry X hx.1).inside Y sub)⟩
  · intro X hx Y sub
    exact (ext.table Y (hx.2.mono sub)).symm.trans (h.canonical X hx.1 Y sub)

end
end Transfer.Predimension.Amalgam

namespace Transfer.Tree
open Finset Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

universe u
variable {U V I : Type} {K : ℕ → Type u} {F : Frame U I}
  {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {B : Board U V K} {d : Table U V I}

/-- Parent-closed finite set of nodes. -/
structure Subtree (B : Board U V K) (F : Frame U I) (T : Finset U) : Prop where
  here : ∀ v ∈ T, B.node v
  parent : ∀ v ∈ T, 0 < F.level v → F.parent v ∈ T

namespace Subtree
variable {T R : Finset U}

theorem union (ht : Subtree B F T) (hr : Subtree B F R) : Subtree B F (T ∪ R) := by
  constructor
  · intro v hv
    exact (mem_union.mp hv).elim (ht.here v) (hr.here v)
  · intro v hv h
    exact mem_union.mpr ((mem_union.mp hv).imp (fun x => ht.parent v x h)
      (fun x => hr.parent v x h))

theorem single (hb : B.Valid F) (v) (hv : B.node v) :
    ∃ T, Subtree B F T ∧ v ∈ T := by
  by_cases h : 0 < F.level v
  · obtain ⟨T,ht,hp⟩ := single hb (F.parent v) (hb.parent ⟨hv,h⟩)
    refine ⟨insert v T,⟨?_,?_⟩,mem_insert_self _ _⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hv
      · exact ht.here w hw
    · intro w hw hw'
      apply mem_insert_of_mem
      rcases mem_insert.mp hw with rfl|hw
      · exact hp
      · exact ht.parent w hw hw'
  · refine ⟨{v},⟨?_,?_⟩,mem_singleton_self _⟩
    · intro w hw
      exact mem_singleton.mp hw ▸ hv
    · intro w hw hw'
      exact False.elim (h (mem_singleton.mp hw ▸ hw'))
termination_by F.level v
decreasing_by have := F.step v h; omega

theorem finite (hb : B.Valid F) (hs : ∀ v ∈ R, B.node v) :
    ∃ T, Subtree B F T ∧ R ⊆ T := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅,⟨by simp,by simp⟩,Subset.rfl⟩
  | @insert v R _ ih =>
    obtain ⟨T,ht,sub⟩ := ih (fun w hw => hs w (mem_insert_of_mem hw))
    obtain ⟨W,hw,hv⟩ := single hb v (hs v (mem_insert_self _ _))
    exact ⟨W ∪ T,hw.union ht,insert_subset_iff.mpr
      ⟨mem_union_left _ hv,sub.trans subset_union_right⟩⟩

end Subtree

/-- A closed finite configuration. -/
structure Selection (P : Numeric F N J B) where
  nodes : Finset U
  pts : U → Finset V
  tree : Subtree B F nodes
  support : ∀ v x, x ∈ pts v → v ∈ nodes
  here : ∀ v, B.In v (pts v)
  strong : ∀ v, Strong (P.D v) (pts v)
  forward : ∀ v ∈ nodes, 0 < F.level v → ∀ x ∈ pts (F.parent v),
    ∀ y, B.edge v x = some y → y ∈ pts v

namespace Selection
variable {P : Numeric F N J B}

/-- Stage n is used at nodes of height n. The dependence on the
finite seed is through the vertex labels in the individual fibres. -/
def follow (P : Numeric F N J B) (seed : U → Finset V) : ℕ → U → Finset V
  | 0, v => Closure.close (P.D v) (seed v)
  | k+1, v => Closure.close (P.D v)
      (seed v ∪ out (B.edge v) (follow P seed k (F.parent v)))

variable {seed : U → Finset V}

theorem follow_within (k : ℕ) (v : U) : B.In v (follow P seed k v) := by
  cases k <;> rw [follow] <;> exact Closure.within _ _

theorem follow_strong (k : ℕ) (v : U) : Strong (P.D v) (follow P seed k v) := by
  cases k <;> rw [follow] <;> exact Closure.strong _ _

theorem covers (hb : B.Valid F) (h : ∀ v, B.In v (seed v)) (v : U) (hv : B.node v) :
    seed v ⊆ follow P seed (F.level v) v ∧
      (0 < F.level v → out (B.edge v) (follow P seed (F.level (F.parent v)) (F.parent v)) ⊆
        follow P seed (F.level v) v) := by
  by_cases pos : 0 < F.level v
  · rw [F.step v pos,follow]
    have ih := follow_within (P := P) (seed := seed) (F.level (F.parent v)) (F.parent v)
    have inside := Board.In.out hb (v := v) ⟨hv,pos⟩ ih
    have full := Closure.extensive (P.D v)
      (X := seed v ∪ out (B.edge v) (follow P seed (F.level (F.parent v)) (F.parent v)))
      (fun x hx => (mem_union.mp hx).elim (h v x) (inside x))
    exact ⟨subset_union_left.trans full,fun _ => subset_union_right.trans full⟩
  · rw [Nat.eq_zero_of_not_pos pos,follow]
    exact ⟨Closure.extensive (P.D v) (h v),fun e => (Nat.lt_irrefl 0 e).elim⟩

theorem enlarge (P : Numeric F N J B) (hb : B.Valid F)
    (R : Finset U) (seed : U → Finset V)
    (hr : ∀ v ∈ R, B.node v) (hs : ∀ v, B.In v (seed v))
    (support : ∀ v x, x ∈ seed v → v ∈ R) :
    ∃ W : Selection P, R ⊆ W.nodes ∧ ∀ v, seed v ⊆ W.pts v := by
  obtain ⟨T,tree,sub⟩ := Subtree.finite hb hr
  let pts v := if v ∈ T then follow P seed (F.level v) v else ∅
  have fwd : ∀ v ∈ T, 0 < F.level v → ∀ x ∈ pts (F.parent v),
      ∀ y, B.edge v x = some y → y ∈ pts v := by
    intro v hv h x hx y e
    simp only [pts,ite_eq_left (tree.parent v hv h)] at hx
    simp only [pts,ite_eq_left hv]
    exact (covers (P := P) hb hs v (tree.here v hv)).2 h (mem_out.mpr ⟨x,hx,e⟩)
  refine ⟨⟨T,pts,tree,?_,?_,?_,fwd⟩,sub,?_⟩
  · intro v x hx
    by_contra hn
    simp [pts,hn] at hx
  · intro v
    unfold pts
    split
    · exact follow_within _ _
    · exact fun _ hx => (notMem_empty _ hx).elim
  · intro v
    unfold pts
    split
    · exact follow_strong _ _
    · simpa only [Closure.empty] using Closure.strong (P.D v) ∅
  · intro v x hx
    have hv := sub (support v x hx)
    change x ∈ pts v
    simp only [pts,ite_eq_left hv]
    exact (covers (P := P) hb hs v (tree.here v hv)).1 hx

theorem finite (P : Numeric F N J B) (hb : B.Valid F)
    (R : Finset U) (E : Finset (U × V)) (hr : ∀ v ∈ R, B.node v)
    (he : ∀ z ∈ E, B.point z.1 z.2) :
    ∃ W : Selection P, R ⊆ W.nodes ∧ ∀ z ∈ E, z.2 ∈ W.pts z.1 := by
  let seed (v : U) := (E.filter fun z => z.1 = v).image Prod.snd
  have arr (v x) : x ∈ seed v ↔ (v,x) ∈ E := by
    simp [seed]
  have ht : ∀ v ∈ R ∪ E.image Prod.fst, B.node v := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact hr v hv
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hb.support (he z hz)
  obtain ⟨W,sub,keep⟩ := enlarge P hb _ seed ht
    (fun v x hx => he (v,x) ((arr v x).mp hx))
    (fun v x hx => mem_union_right _ (mem_image.mpr ⟨(v,x),(arr v x).mp hx,rfl⟩))
  exact ⟨W,subset_union_left.trans sub,fun z hz => keep _ ((arr _ _).mpr hz)⟩

variable (W : Selection P)

def board : Board U V K where
  node v := v ∈ W.nodes
  point v := carrier (W.pts v)
  block v X := B.block v X ∧ Within (carrier (W.pts v)) X
  close := B.close
  code := B.code
  edge := B.edge

theorem within {v X} (h : W.board.In v X) : B.In v X :=
  fun x hx => W.here v x (h x hx)

theorem edge {v} (e : W.board.Edge F v) : B.Edge F v :=
  ⟨W.tree.here v e.1,e.2⟩

theorem edges (hb : B.Valid F) : Edges W.board F := by
  refine ⟨fun {_ _} h => W.support _ _ h,fun {_} e => W.tree.parent _ e.1 e.2,
    fun {_ _ _} e hx eq => W.forward _ e.1 e.2 _ hx _ eq,?_⟩
  intro v X e hX
  have tr := hb.map (W.edge e) hX.1
  refine ⟨fun ne => ⟨tr.closed ne,?_⟩,fun ne => ⟨tr.target ne,?_⟩,tr.inj,tr.code⟩
  · intro x hx
    exact hX.2 x (mem_live.mp hx).1
  · intro y hy
    obtain ⟨x,hx,eq⟩ := mem_out.mp hy
    exact W.forward _ e.1 e.2 x (hX.2 x hx) y eq

theorem pending {v X} (h : W.board.In v X) : B.Pending v X ↔ W.board.Pending v X := by
  constructor
  · rintro ⟨_,ne,hn⟩
    exact ⟨h,ne,fun ⟨Y,hy,sub⟩ => hn ⟨Y,hy.1,sub⟩⟩
  · rintro ⟨_,ne,hn⟩
    refine ⟨W.within h,ne,?_⟩
    intro old
    have sub : X ⊆ W.pts v := fun _ hx => h _ hx
    obtain ⟨block,le,contained,_⟩ :=
      (P.valid v).rules.resolution (W.here v) (W.strong v) ne sub old
    exact hn ⟨_,⟨block,fun _ hx => contained hx⟩,le⟩

theorem legal [LinearOrder I] (hd : B.Legal F d) : W.board.Legal F d where
  above {_ _} p := hd.above ((W.pending p.1).mpr p)
  mono {_ _ _} p q sub := hd.mono ((W.pending p.1).mpr p) ((W.pending q.1).mpr q) sub
  forward {_ _} e p q :=
    hd.forward (W.edge e) ((W.pending p.1).mpr p) ((W.pending q.1).mpr q)

theorem numeric [Countable V] (d : Table U V I) :
    ∃ Q : Numeric F N J W.board, StrongCopy Q P d d := by
  choose D ext using fun v => induced (P.D v) (W.here v) (W.strong v)
  let Q : Numeric F N J W.board :=
    ⟨D,fun v => (P.valid v).induced (ext v),fun v X h =>
      (P.closure v X (W.within h)).trans ((ext v).closure h)⟩
  exact ⟨Q,W.tree.here,W.here,ext,
    fun _ _ h => ⟨fun b => ⟨b,h⟩,And.left⟩,
    fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ h => W.pending h,fun _ _ _ => rfl⟩

theorem closed_copy [Countable V] [LinearOrder I] (hb : B.Valid F) (hd : B.Legal F d) :
    ∃ Q : Numeric F N J W.board, W.board.Valid F ∧ W.board.Legal F d ∧ StrongCopy Q P d d := by
  obtain ⟨Q,copy⟩ := W.numeric d
  exact ⟨Q,Q.board_valid (W.edges hb),W.legal hd,copy⟩

end Selection

/-- The finite cover lemma with arbitrarily prescribed finite sets
of vertices and representatives. The smaller table uses precisely the
same transport decisions, tuple labels and deadlines as the larger one. -/
theorem finite_cover [Countable V] [LinearOrder I] (P : Numeric F N J B)
    (hb : B.Valid F) (hd : B.Legal F d) (R : Finset U) (E : Finset (U × V))
    (hr : ∀ v ∈ R, B.node v) (he : ∀ z ∈ E, B.point z.1 z.2) :
    ∃ (W : Selection P) (Q : Numeric F N J W.board),
      R ⊆ W.nodes ∧ (∀ z ∈ E, z.2 ∈ W.pts z.1) ∧ W.board.Valid F ∧
        W.board.Legal F d ∧ StrongCopy Q P d d := by
  obtain ⟨W,nodes,points⟩ := Selection.finite P hb R E hr he
  obtain ⟨Q,ok,legal,copy⟩ := W.closed_copy hb hd
  exact ⟨W,Q,nodes,points,ok,legal,copy⟩

end
end Transfer.Tree

#print axioms Transfer.Predimension.Amalgam.induced
#print axioms Transfer.Tree.finite_cover

