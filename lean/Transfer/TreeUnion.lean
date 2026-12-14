/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeStage
import Transfer.TreeBranch

/-!
# Reading the prescribed diagram on a path in the union

The directed-union assumptions concern the raw structure only. They give
the path system over all its surviving representatives, without assuming
any classification of those survivors. This verifies the last step of
Lemma 5.2 for a chain of tree amalgams.
-/

open Finset
open scoped Classical
namespace Transfer.Tree
noncomputable section

universe u
variable {U V I A : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {M : Board U V K} {d : Table U V I}
  {C : Chain F K V} {P : Branch F M d}

/-- On a fixed path all points appear at some stage. Every positive edge
instance in the union is witnessed at a stage and vice versa. A block
with its tuple codes at stage zero persists in the union. -/
structure Direct (C : Chain F K V) (P : Branch F M d) : Prop where
  path : ∀ n, P.path n = C.path n
  points : ∀ v x, M.point v x ↔ ∃ s, (C.stages s).point v x
  edges : ∀ v x y, (C.stages 0).Edge F v → (M.edge v x = some y ↔
    ∃ s, (C.stages s).point (F.parent v) x ∧ (C.stages s).edge v x = some y)
  blocks : ∀ v W, (C.stages 0).block v W → M.block v W
  codes : ∀ v n (x : Fin (n+1) → V), (∀ j, (C.stages 0).point v (x j)) →
    M.code v n x = (C.stages 0).code v n x

namespace Direct
variable (H : Direct C P)

def limit (H : Direct C P) : C.Limit P.data where
  name := P.name
  separate := fun _ _ hl hn => P.sep hl hn
  appears x := by
    change ∃ s, (C.stages s).point (C.path (P.time x)) (P.name x)
    rw [← H.points,← H.path]
    exact x.property
  edge x y e := by
    change P.time y = P.time x + 1 at e
    change P.edge x = some y ↔ ∃ s, (C.stages s).point (C.path (P.time x)) (P.name x) ∧
      (C.stages s).edge (C.path (P.time x+1)) (P.name x) = some (P.name y)
    rw [P.edge_iff (n := P.time x) rfl,and_iff_right e,
      H.edges (P.path (P.time x + 1)) _ _ (by rw [H.path]; exact C.edge 0 _),P.parent,H.path,H.path]

variable [SemilatticeSup A]
open Realization

/-- The initial path, stated only on the representatives of the initial
tree. The embedding uses the same name at every positive level. -/
structure Initial (C : Chain F K V) (test : K 1 → Prop)
    {D : Ideals A} {L : Lists D.parts} (p : Realization.Path L) where
  i : A ↪ V
  points : ∀ n x, (C.stages 0).point (C.path n) x ↔ ∃ a, i a = x
  same : ∀ n a, (C.stages 0).edge (C.path (n+1)) (i a) = some (i a)
  block : ∀ n a, p.IsBlock n (D.down a) →
    (C.stages 0).block (C.path n) ((D.down a).image i)
  below : ∀ n a, p.IsBlock n (D.down a) →
    ∀ x ∈ D.down a, (C.stages 0).rel test (C.path n) (i x) (i a)

variable {D : Ideals A} {L : Lists D.parts} {p : Realization.Path L}
  (Z : Initial C P.test p)

def put (H : Direct C P) (Z : Initial C P.test p) (n : ℕ) (a : A) : P.Rep :=
  ⟨(n,Z.i a),by
    change M.point (P.path n) (Z.i a)
    rw [H.path,H.points]
    exact ⟨0,(Z.points n _).mpr ⟨a,rfl⟩⟩⟩

theorem names [DecidableEq P.Rep] (H : Direct C P) (Z : Initial C P.test p) (n : ℕ) (T : Finset A) :
    P.names (T.image (H.put Z n)) = T.image Z.i := by
  rw [Branch.names,image_image]
  rfl

def seed (H : Direct C P) (Z : Initial C P.test p) : Seed C H.limit p where
  loc := H.put Z
  time _ _ := rfl
  inj n := fun _ _ h => Z.i.injective (congrArg P.name h)
  starts n x := (Z.points n _).mpr ⟨x,rfl⟩
  initial x h := by
    obtain ⟨a,he⟩ := (Z.points _ _).mp h
    exact ⟨a,P.sep rfl he⟩
  map := Z.same
  blocks n a ha := by
    let _ : DecidableEq P.Rep := fun a b => Classical.propDecidable (a = b)
    refine ⟨n,?_,?_⟩
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      rfl
    · rw [H.names,H.path]
      exact H.blocks _ _ (Z.block n a ha)
  top n a h x hx := by
    change M.rel P.test (P.path n) (Z.i x) (Z.i a)
    rw [H.path,Board.rel]
    have old (j) : (C.stages 0).point (C.path n) (pair (Z.i x) (Z.i a) j) := by
      rw [Z.points]
      unfold pair
      split
      · exact ⟨x,rfl⟩
      · exact ⟨a,rfl⟩
    rw [H.codes _ _ _ old]
    exact Z.below n a h x hx

/-- A union of finite attachments over the identity path still realizes
the original semilattice. The conclusion identifies the class of each
old representative at every stage of the path. -/
theorem decoded (H : Direct C P) (Z : Initial C P.test p) :
    ∃ e : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (e a) (e b) ↔ a ≤ b) ∧
      ∀ n x, P.data.system.cls ((H.seed Z).original n x) = e x :=
  (H.seed Z).decoded P.orders

/-- The same bijection respects arbitrary finite tuple decorations. -/
theorem decorated (H : Direct C P) (Z : Initial C P.test p)
    {W R : Type} [Fintype W] [Nonempty A]
    (orig : (W → A) → R) (read : (W → P.data.system.Decoded) → R)
    (agree : ∀ n a, p.IsBlock n (D.down a) → ∀ f : W → A, (∀ j, f j ∈ D.down a) →
        read (fun j => P.data.system.cls ((H.seed Z).original n (f j))) = orig f) :
    ∃ e : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (e a) (e b) ↔ a ≤ b) ∧
      ∀ f : W → A, read (e ∘ f) = orig f := by
  let E := (H.seed Z).extension P.orders
  exact ⟨Equiv.ofBijective E.encode ⟨E.distinct,E.onto⟩,E.below_iff,E.labels orig read agree⟩

end Direct
end
end Transfer.Tree

#print axioms Transfer.Tree.Direct.decoded
#print axioms Transfer.Tree.Direct.decorated



/-!
# Combining the local node amalgams into a tree amalgam

The hypotheses on the new closure concern only one node at a time.
The conclusion combines validity of the edge transports, all deadlines,
the order and closure laws, and equality of the old tables on both
sides. For a finite attachment the tree grows by a bounded stage in
the sense used by the proof of Section 5.
-/

open Finset
open scoped Classical
namespace Transfer.Tree
noncomputable section

universe u
variable {U V I : Type} {K : ℕ → Type u}
  {F : Frame U I} {S : Bool → Board U V K} {d : Bool → Table U V I}

structure Preserved (F : Frame U I) (B C : Board U V K)
    (f h : Table U V I) : Prop where
  nodes : ∀ v, B.node v → C.node v
  points : ∀ v x, B.point v x → C.point v x
  blocks : ∀ v W, B.In v W → (C.block v W ↔ B.block v W)
  code : ∀ v n (x : Fin (n+1) → V), (∀ j, B.point v (x j)) → C.code v n x = B.code v n x
  close : ∀ v W, B.In v W → C.close v W = B.close v W
  edge : ∀ v x, B.Edge F v → B.point (F.parent v) x → C.edge v x = B.edge v x
  times : ∀ v W, B.Pending v W → h v W = f v W

namespace Merge

variable (M : Merge S) (g : Compatible F S d)
  (ok : ∀ a, (S a).Valid F)

include g ok in
theorem preserved {h : Table U V I}
    (keep : ∀ a v T, (S a).Pending v T → h v T = d a v T) (a : Bool) :
    Preserved F (S a) (M.board F) (d a) h where
  nodes _ he := ⟨a,he⟩
  points _ _ he := ⟨a,he⟩
  blocks v W hw := by
    refine ⟨?_,fun hb => ⟨a,hb⟩⟩
    rintro ⟨b,hb⟩
    have eq : W.filter ((S a).point v) = W := Finset.filter_eq_self.mpr hw
    have ne : (W.filter ((S a).point v)).Nonempty := by rw [eq]; exact (ok b).nonempty hb
    exact eq ▸ g.cut b a v W hb ne
  code _ _ _ ht := M.on_code g ht
  close v W hW := M.onSide a v W hW
  edge _ _ he hx := M.on_edge g he hx
  times := keep a

variable {test : K 1 → Prop} (geom : ∀ a, Geometry (S a) test)

include g in
theorem on_pair {v x y a} (hx : (S a).point v x) (hy : (S a).point v y) :
    (M.board F).rel test v x y ↔ (S a).rel test v x y := by
  unfold Board.rel
  rw [M.on_code g (a := a) (x := pair x y) (v := v)
    (fun j => by unfold pair; split; exact hx; exact hy)]

include g ok in
theorem on_block {v W a} (hb : (S a).block v W) :
    ∀ x ∈ W, ∀ y ∈ W, (M.board F).rel test v x y ↔ (S a).rel test v x y :=
  fun x hx y hy => M.on_pair g ((ok a).internal hb x hx) ((ok a).internal hb y hy)

include g ok geom
theorem geometry
    (extensive : ∀ v T, (M.board F).In v T → T ⊆ M.close v T) :
    Geometry (M.board F) test where
  extensive := fun {_ _} h => extensive _ _ h
  part := by
    rintro v A B ⟨a,hb⟩ hs hn
    refine ⟨a,?_⟩
    change (S a).block v (M.close v A)
    rw [M.onSide a v A (fun x hx => (ok a).internal hb x (hs hx))]
    exact (geom a).part hb hs hn
  refl := by
    rintro v B ⟨a,hb⟩ x hx
    exact (M.on_block (test := test) g ok hb _ hx _ hx).mpr ((geom a).refl hb _ hx)
  antisymm := by
    rintro v B ⟨a,hb⟩ x hx y hy h k
    exact (geom a).antisymm hb x hx y hy
      ((M.on_block (test := test) g ok hb _ hx _ hy).mp h) ((M.on_block (test := test) g ok hb _ hy _ hx).mp k)
  trans := by
    rintro v B ⟨a,hb⟩ x hx y hy z hz h k
    exact (M.on_block (test := test) g ok hb x hx z hz).mpr ((geom a).trans hb x hx y hy z hz
      ((M.on_block (test := test) g ok hb x hx y hy).mp h) ((M.on_block (test := test) g ok hb y hy z hz).mp k))
  join := by
    rintro v B ⟨a,hb⟩ x hx y hy
    obtain ⟨z,hz,hxz,hyz,least⟩ := (geom a).join hb x hx y hy
    refine ⟨z,hz,(M.on_block (test := test) g ok hb x hx z hz).mpr hxz,
      (M.on_block (test := test) g ok hb y hy z hz).mpr hyz,?_⟩
    intro w hw xw yw
    exact (M.on_block (test := test) g ok hb z hz w hw).mpr (least w hw
      ((M.on_block (test := test) g ok hb x hx w hw).mp xw) ((M.on_block (test := test) g ok hb y hy w hw).mp yw))
  greatest := by
    rintro v B ⟨a,hb⟩
    obtain ⟨y,hy,max⟩ := (geom a).greatest hb
    exact ⟨y,hy,fun x hx => (M.on_block (test := test) g ok hb x hx y hy).mpr (max x hx)⟩
  overlap := by
    rintro v B T ⟨a,hb⟩ ⟨b,ht⟩ x hx y hy yt le
    have cut : y ∈ T.filter ((S a).point v) :=
      mem_filter.mpr ⟨yt,(ok a).internal hb y hy⟩
    have hc := g.cut b a v T ht ⟨y,cut⟩
    exact (mem_filter.mp ((geom a).overlap hb hc x hx y hy cut
      ((M.on_block g ok hb x hx y hy).mp le))).1
  below := by
    rintro v B ⟨a,hb⟩ z hz
    refine ⟨a,?_⟩
    have e : B.filter (fun x => (M.board F).rel test v x z) =
        B.filter (fun x => (S a).rel test v x z) :=
      Finset.filter_congr fun x hx => M.on_block g ok hb x hx z hz
    rw [e]
    exact (geom a).below hb z hz

variable [LinearOrder I]

/-- All structure on the glued tree, conditional on the corresponding
closure laws at its nodes. No finite-branching hypothesis occurs. -/
theorem amalgamate (legal : ∀ a, (S a).Legal F (d a))
    (extensive : ∀ v T, (M.board F).In v T → T ⊆ M.close v T)
    (up : ∀ t : I, ∃ s, t < s) (finite : {v | (S false).node v}.Finite) :
    ∃ f, (M.board F).Valid F ∧ Geometry (M.board F) test ∧ (M.board F).Legal F f ∧
      (∀ a, Preserved F (S a) (M.board F) (d a) f) ∧ Stage F (S true) (M.board F) := by
  obtain ⟨f,hf,keep⟩ := M.assignment g ok legal up
  exact ⟨f,M.valid g ok,M.geometry g ok geom extensive,hf,M.preserved g ok keep,
    M.stage g (ok false) finite⟩

end Merge
end
end Transfer.Tree

#print axioms Transfer.Tree.Merge.geometry
#print axioms Transfer.Tree.Merge.amalgamate



/-!
# Directed unions of trees with deadlines

An ascending sequence of stage extensions has a union. Each finite tuple,
finite block, or finite pending set is read in one stage. The key
reflection for pending sets uses the closure of the old tuple inside a
putative new covering block. It is an old set, so preservation of old
blocks rules out such a change in pending status.
-/

open Finset
open scoped Classical

namespace Transfer.Tree
noncomputable section

universe u
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {C : Chain F K V} {d : ℕ → Table U V I} {test : K 1 → Prop}

structure Coherent (C : Chain F K V) (test : K 1 → Prop) (d : ℕ → Table U V I) : Prop where
  geom : ∀ s, Geometry (C.stages s) test
  legal : ∀ s, (C.stages s).Legal F (d s)
  kept : ∀ s, Preserved F (C.stages s) (C.stages (s+1)) (d s) (d (s+1))

namespace Coherent
variable (H : Coherent C test d)

private def readAt {A : Type*} (p : ℕ → Prop) (f : ℕ → A) (fallback : A) :=
  if h : ∃ n, p n then f h.choose else fallback

private theorem readAt_eq {A : Type*} {p : ℕ → Prop} {f : ℕ → A} {fallback : A}
    {s : ℕ} (hs : p s) (same : ∀ {i j}, i ≤ j → p i → f j = f i) :
    readAt p f fallback = f s := by
  unfold readAt
  split
  next he =>
    rcases le_total s he.choose with h | h
    · exact same h hs
    · exact (same h he.choose_spec).symm
  next he => exact (he ⟨s,hs⟩).elim

variable (C)
def board : Board U V K where
  node v := ∃ s, (C.stages s).node v
  point v x := ∃ s, (C.stages s).point v x
  block v W := ∃ s, (C.stages s).block v W
  close v W := readAt (fun s => (C.stages s).In v W) (fun s => (C.stages s).close v W) ∅
  code v n x := readAt (fun s => ∀ j, (C.stages s).point v (x j))
    (fun s => (C.stages s).code v n x) ((C.stages 0).code v n x)
  edge v x := readAt (fun s => (C.stages s).Edge F v ∧ (C.stages s).point (F.parent v) x)
    (fun s => (C.stages s).edge v x) none

def table (d : ℕ → Table U V I) : Table U V I :=
  fun v W => readAt (fun s => (C.stages s).Pending v W) (fun s => d s v W) (F.t 0)
variable {C}

omit [LinearOrder I] in
theorem node {s t v} (hst : s ≤ t) (hv : (C.stages s).node v) : (C.stages t).node v := by
  induction hst with
  | refl => exact hv
  | step _ ih => exact (C.step _).nodes _ ih

omit [LinearOrder I] in
theorem point {s t v x} (hst : s ≤ t) (hx : (C.stages s).point v x) :
    (C.stages t).point v x := by
  induction hst with
  | refl => exact hx
  | step _ ih => exact (C.step _).points _ _ ih

omit [LinearOrder I] in
theorem inside {s t v W} (hst : s ≤ t) (hw : (C.stages s).In v W) :
    (C.stages t).In v W := fun x hx => point hst (hw x hx)

omit [LinearOrder I] in
theorem finite {v W} (hw : (board C).In v W) : ∃ s, (C.stages s).In v W := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp [Board.In]⟩
  | @insert x W _ ih =>
    obtain ⟨s,hs⟩ := ih (fun y hy => hw y (mem_insert_of_mem hy))
    obtain ⟨t,ht⟩ := hw x (mem_insert_self x W)
    refine ⟨max s t,fun y hy => ?_⟩
    rcases mem_insert.mp hy with e | h
    · subst y
      exact point (Nat.le_max_right _ _) ht
    · exact point (Nat.le_max_left _ _) (hs _ h)

include H

theorem eq_block {s t v W} (hst : s ≤ t) (hw : (C.stages s).In v W) :
    (C.stages t).block v W ↔ (C.stages s).block v W := by
  induction hst with
  | refl => rfl
  | step h ih => exact ((H.kept _).blocks _ _ (inside h hw)).trans ih

theorem block {s t v W} (hst : s ≤ t) (hw : (C.stages s).block v W) :
    (C.stages t).block v W := (H.eq_block hst ((C.valid s).internal hw)).mpr hw

theorem reflect {s v W} (hw : (C.stages s).In v W) :
    (board C).block v W ↔ (C.stages s).block v W := by
  refine ⟨?_,fun hb => ⟨s,hb⟩⟩
  rintro ⟨t,ht⟩
  exact (H.eq_block (Nat.le_max_left s t) hw).mp (H.block (Nat.le_max_right s t) ht)

theorem eq_close {s t v W} (hst : s ≤ t) (hw : (C.stages s).In v W) :
    (C.stages t).close v W = (C.stages s).close v W := by
  induction hst with
  | refl => rfl
  | step h ih => exact ((H.kept _).close _ _ (inside h hw)).trans ih

theorem close {s v W} (hw : (C.stages s).In v W) :
    (board C).close v W = (C.stages s).close v W :=
  readAt_eq (p := fun j => (C.stages j).In v W) (f := fun j => (C.stages j).close v W)
    (fallback := ∅) (s := s) hw (fun h => H.eq_close h)

theorem edge {s v x} (he : (C.stages s).Edge F v) (hx : (C.stages s).point (F.parent v) x) :
    (board C).edge v x = (C.stages s).edge v x := by
  apply readAt_eq (p := fun j => (C.stages j).Edge F v ∧ (C.stages j).point (F.parent v) x)
    (f := fun j => (C.stages j).edge v x) (fallback := none) (s := s) ⟨he,hx⟩
  rintro i j h ⟨ei,xi⟩
  induction h with
  | refl => rfl
  | step h ih =>
    exact ((H.kept _).edge v x ⟨node h ei.1,ei.2⟩ (point h xi)).trans ih

theorem code {s v n} {x : Fin (n+1) → V} (hx : ∀ j, (C.stages s).point v (x j)) :
    (board C).code v n x = (C.stages s).code v n x := by
  apply readAt_eq (p := fun i => ∀ j, (C.stages i).point v (x j))
    (f := fun i => (C.stages i).code v n x) (fallback := (C.stages 0).code v n x) (s := s) hx
  intro i j h xi
  induction h with
  | refl => rfl
  | step h ih => exact ((H.kept _).code v n x (fun j => point h (xi j))).trans ih

theorem pending {s t v W} (hst : s ≤ t) (hw : (C.stages s).Pending v W) :
    (C.stages t).Pending v W := by
  refine ⟨inside hst hw.1,hw.2.1,?_⟩
  rintro ⟨B,hb,hs⟩
  have hc := (H.geom t).part hb hs hw.2.1
  rw [H.eq_close hst hw.1] at hc
  exact hw.2.2 ⟨_,(H.eq_block hst ((C.valid s).closed hw.1)).mp hc,(H.geom _).extensive hw.1⟩

theorem times {s v W} (hw : (C.stages s).Pending v W) : table C d v W = d s v W := by
  apply readAt_eq (p := fun i => (C.stages i).Pending v W)
    (f := fun i => d i v W) (fallback := F.t 0) (s := s) hw
  intro i j h hi
  induction h with
  | refl => rfl
  | step h ih => exact ((H.kept _).times _ _ (H.pending h hi)).trans ih

theorem preserved (s : ℕ) : Preserved F (C.stages s) (board C) (d s) (table C d) where
  nodes _ hs := ⟨s,hs⟩
  points _ _ hs := ⟨s,hs⟩
  blocks _ _ := H.reflect
  code _ _ _ := H.code
  close _ _ := H.close
  edge _ _ := H.edge
  times _ _ := H.times

omit H [LinearOrder I] in
theorem from_stage {v W} (hw : (board C).Pending v W) : ∃ s, (C.stages s).Pending v W := by
  obtain ⟨s,hs⟩ := finite hw.1
  exact ⟨s,hs,hw.2.1,fun ⟨B,hb,h⟩ => hw.2.2 ⟨B,⟨s,hb⟩,h⟩⟩

theorem out_eq {s v W} (he : (C.stages s).Edge F v) (hw : (C.stages s).In (F.parent v) W) :
    out ((board C).edge v) W = out ((C.stages s).edge v) W :=
  out_congr fun x hx => H.edge he (hw x hx)

theorem plus_eq {s v W} (he : (C.stages s).Edge F v) (hw : (C.stages s).In (F.parent v) W) :
    (board C).plus v W = (C.stages s).plus v W := by
  rw [Board.plus,H.out_eq he hw,Board.plus]
  apply H.close
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_out.mp hy
  exact (C.valid s).next he (hw x hx) e

theorem legal_union : (board C).Legal F (table C d) where
  above h := by
    obtain ⟨s,hs⟩ := from_stage h
    rw [H.times hs]
    exact (H.legal s).above hs
  mono h k sub := by
    obtain ⟨s,hs⟩ := from_stage h
    obtain ⟨t,ht⟩ := from_stage k
    have hs' := H.pending (Nat.le_max_left s t) hs
    have ht' := H.pending (Nat.le_max_right s t) ht
    rw [H.times hs',H.times ht']
    exact (H.legal _).mono hs' ht' sub
  forward := by
    rintro v W ⟨⟨r,hr⟩,pos⟩ h k
    obtain ⟨s,hs⟩ := from_stage h
    obtain ⟨t,ht⟩ := from_stage k
    let m := max r (max s t)
    have he : (C.stages m).Edge F v := ⟨node (Nat.le_max_left _ _) hr,pos⟩
    have hs' := H.pending (show s ≤ m by unfold m; omega) hs
    have ht' := H.pending (show t ≤ m by unfold m; omega) ht
    rw [H.times hs',H.times ht']
    rw [H.plus_eq he hs'.1] at ht' ⊢
    exact (H.legal _).forward he hs' ht'

theorem transport {s v W} (he : (C.stages s).Edge F v) (hb : (C.stages s).block (F.parent v) W) :
    (board C).Transports F v W := by
  have hw := (C.valid s).internal hb
  have tr := (C.valid s).map he hb
  have e (x) (hx : x ∈ W) := H.edge he (hw x hx)
  constructor
  · have eq : live ((board C).edge v) W = live ((C.stages s).edge v) W := by
      apply Finset.filter_congr
      intro x hx
      rw [e x hx]
    rw [eq]
    exact fun h => ⟨s,tr.closed h⟩
  · rw [H.out_eq he hw]
    exact fun h => ⟨s,tr.target h⟩
  · intro x hx y hy z ex ey
    exact tr.inj x hx y hy z ((e x hx).symm.trans ex) ((e y hy).symm.trans ey)
  · intro n x y hx f
    have g (j) := (e _ (hx j)).symm.trans (f j)
    have old (j) := hw _ (hx j)
    have new (j) := (C.valid s).next he (old j) (g j)
    rw [H.code old,H.code new]
    exact tr.code n x y hx g

theorem valid : (board C).Valid F where
  support := by rintro _ _ ⟨s,hs⟩; exact ⟨s,(C.valid s).support hs⟩
  parent := by rintro _ ⟨⟨s,hs⟩,h⟩; exact ⟨s,(C.valid s).parent ⟨hs,h⟩⟩
  internal := by rintro _ _ ⟨s,hs⟩ x hx; exact ⟨s,(C.valid s).internal hs x hx⟩
  nonempty := by rintro _ _ ⟨s,hs⟩; exact (C.valid s).nonempty hs
  empty v := (H.close (s := 0) (v := v) (W := ∅) (by simp [Board.In])).trans
    ((C.valid 0).empty v)
  inside := by
    rintro v A B ⟨s,hs⟩ sub
    rw [H.close (s := s) (v := v) (W := A)
      (fun x hx => (C.valid s).internal hs _ (sub hx))]
    exact (C.valid s).inside hs sub
  closed h := by
    obtain ⟨s,hs⟩ := finite h
    rw [H.close hs]
    exact fun x hx => ⟨s,(C.valid s).closed hs _ hx⟩
  next := by
    rintro v x y ⟨⟨s,hs⟩,p⟩ ⟨t,ht⟩ e
    have he : (C.stages (max s t)).Edge F v := ⟨node (Nat.le_max_left s t) hs,p⟩
    have hx := point (Nat.le_max_right s t) ht
    rw [H.edge he hx] at e
    exact ⟨_,(C.valid _).next he hx e⟩
  map := by
    rintro v W ⟨⟨s,hs⟩,p⟩ ⟨t,ht⟩
    exact H.transport ⟨node (Nat.le_max_left s t) hs,p⟩ (H.block (Nat.le_max_right s t) ht)

theorem rel {s v W} (hb : (C.stages s).block v W) :
    ∀ x ∈ W, ∀ y ∈ W, (board C).rel test v x y ↔ (C.stages s).rel test v x y := by
  intro x hx y hy
  have old (j) : (C.stages s).point v (pair x y j) := by
    apply (C.valid _).internal hb
    unfold pair
    split
    · exact hx
    · exact hy
  unfold Board.rel
  rw [H.code old]

theorem geometry : Geometry (board C) test where
  extensive h := by
    obtain ⟨s,hs⟩ := finite h
    rw [H.close hs]
    exact (H.geom s).extensive hs
  part := by
    rintro v A B ⟨s,hb⟩ hs hn
    rw [H.close (s := s) (v := v) (W := A)
      (fun x hx => (C.valid s).internal hb _ (hs hx))]
    exact ⟨s,(H.geom s).part hb hs hn⟩
  refl := by
    rintro v B ⟨s,hb⟩ x hx
    exact (H.rel hb _ hx _ hx).mpr ((H.geom s).refl hb _ hx)
  antisymm := by
    rintro v B ⟨s,hb⟩ x hx y hy h k
    exact (H.geom s).antisymm hb x hx y hy
      ((H.rel hb _ hx _ hy).mp h) ((H.rel hb _ hy _ hx).mp k)
  trans := by
    rintro v B ⟨s,hb⟩ x hx y hy z hz h k
    exact (H.rel hb x hx z hz).mpr ((H.geom s).trans hb x hx y hy z hz
      ((H.rel hb x hx y hy).mp h) ((H.rel hb y hy z hz).mp k))
  join := by
    rintro v B ⟨s,hb⟩ x hx y hy
    obtain ⟨z,hz,hxz,hyz,least⟩ := (H.geom s).join hb x hx y hy
    refine ⟨z,hz,(H.rel hb x hx z hz).mpr hxz,
      (H.rel hb y hy z hz).mpr hyz,?_⟩
    intro w hw xw yw
    exact (H.rel hb z hz w hw).mpr (least w hw
      ((H.rel hb x hx w hw).mp xw) ((H.rel hb y hy w hw).mp yw))
  greatest := by
    rintro v B ⟨s,hb⟩
    obtain ⟨y,hy,great⟩ := (H.geom s).greatest hb
    exact ⟨y,hy,fun x hx => (H.rel hb x hx y hy).mpr (great x hx)⟩
  overlap := by
    rintro v B T ⟨s,hb⟩ ⟨t,ht⟩ x hx y hy yt h
    have hb' := H.block (Nat.le_max_left s t) hb
    exact (H.geom _).overlap hb' (H.block (Nat.le_max_right s t) ht) x hx y hy yt
      ((H.rel hb' x hx y hy).mp h)
  below := by
    rintro v B ⟨s,hb⟩ z hz
    have e : B.filter (fun x => (board C).rel test v x z) =
        B.filter (fun x => (C.stages s).rel test v x z) :=
      Finset.filter_congr fun x hx => H.rel hb x hx z hz
    rw [e]
    exact ⟨s,(H.geom s).below hb z hz⟩

variable (inc : StrictMono F.t) (cof : ∀ b, ∃ n, ¬ F.t n ≤ b)

def branch (H : Coherent C test d) (inc : StrictMono F.t) (cof : ∀ b, ∃ n, ¬ F.t n ≤ b) :
    Branch F (board C) (table C d) where
  valid := H.valid
  legal := H.legal_union
  test := test
  geom := H.geometry
  path := C.path
  edgeNode n := ⟨⟨0,(C.edge 0 n).1⟩,(C.edge 0 n).2⟩
  parent := C.parent
  increasing := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply inc
    change F.level (C.path n) < F.level (C.path (n+1))
    rw [F.step _ (C.edge 0 n).2,C.parent]
    exact Nat.lt_succ_self _
  cofinal b := by
    obtain ⟨n,hn⟩ := cof b
    exact ⟨n,fun h => hn ((inc.monotone (C.level n)).trans h)⟩

theorem direct : Direct C (H.branch inc cof) where
  path _ := rfl
  points _ _ := Iff.rfl
  edges v x y he := by
    constructor
    · intro h
      have owned : ∃ s, (C.stages s).Edge F v ∧ (C.stages s).point (F.parent v) x := by
        by_contra no
        simp only [board,readAt,dite_eq_right no,reduceCtorEq] at h
      obtain ⟨s,hs,hx⟩ := owned
      exact ⟨s,hx,(H.edge hs hx).symm.trans h⟩
    · rintro ⟨s,hx,e⟩
      exact (H.edge ⟨node (Nat.zero_le s) he.1,he.2⟩ hx).trans e
  blocks _ _ hb := ⟨0,hb⟩
  codes _ _ _ := H.code

end Coherent
end
end Transfer.Tree

#print axioms Transfer.Tree.Coherent.direct
#print axioms Transfer.Tree.Coherent.preserved

