/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.DiagramMenu
import Transfer.TreeBranch
import Transfer.NodeConcreteBlocks
import Transfer.Skeleton
import Transfer.NodeAmalgamTree

/-!
# Reading the tree of a first-order model

Representatives start at the first positive level. We index these
levels by their predecessors. Thus an edge to a vertex of index n+1
is the interpretation of the n-th transport symbol.
-/

namespace Transfer.Concrete.Menu
open Finset _root_.Transfer.Tree Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

variable {K : Menu} {M : Model} {n u k b : ℕ}

structure Scene (K : Menu) (M : Model) : Prop where
  typed : signature.Typed M
  skeleton : Skeleton M
  blocks : ∀ n, K.Blocks M n
  times : ∀ n, K.Deadlines M n
  transport : ∀ n, K.Transport M n

theorem LocalTheory.scene (h : K.LocalTheory M) (ty : signature.Typed M) : K.Scene M :=
  ⟨ty,h.1,fun n => (h.2.2 n).1,fun n => (h.2.2 n).2.1,fun n => (h.2.2 n).2.2⟩

namespace Scene
open Skeleton

abbrev Vertex (M : Model) := Σ n : ℕ, Level M (n+1)

variable (a : K.Scene M)

include a in
theorem tree (n) : TreeLevel M n := (a.skeleton.2.2 n).2

def pred : Vertex M → Vertex M
  | ⟨0,x⟩ => ⟨0,x⟩
  | ⟨n+1,x⟩ => ⟨n,up a.typed a.skeleton (n+1) x⟩

def frame : Frame (Vertex M) (Value M) where
  level := Sigma.fst
  parent := a.pred
  step := by
    rintro ⟨n,x⟩ hn
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n => rfl
  t := cut a.typed a.skeleton

def move (M : Model) (n u x : ℕ) : Option ℕ :=
  if h : ∃ y, edge M n u x y then some h.choose else none

def arrival (M : Model) : Vertex M → ℕ → Option ℕ
  | ⟨0,_⟩ => fun _ => none
  | ⟨n+1,u⟩ => move M n u.val

include a in
theorem move_iff {x y : ℕ} : move M n u x = some y ↔ edge M n u x y := by
  unfold move
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,
      fun hy => (a.tree n).2.2.2.2.2.1 _ _ _ _ h.choose_spec hy⟩
  next h => exact iff_of_false (by simp) (fun hy => h ⟨y,hy⟩)

def column (n u : ℕ) : Column M n (K.N n) u :=
  Classical.choice (Numerical.column ((a.blocks n).1 u))

def board : Board (Vertex M) ℕ Tag where
  node _ := True
  point v := Owned M v.1 v.2.val
  block v := numbered M v.1 v.2.val
  close v := Amalgam.Closure.close (a.column v.1 v.2.val).D
  code v := tags M v.1
  edge := arrival M

private theorem switch {B : ℕ → Prop} {N} [dec : DecidablePred B]
    {d e : DecidableEq ℕ} {J : Diagrams ℕ Tag} {D : Node (Subtype B) N}
    {marks : Finset ℕ → Prop} {s : TupleCode ℕ Tag}
    (h : @Decorated ℕ B N dec d Tag J D marks s) :
    @Decorated ℕ B N dec e Tag J D marks s := by
  obtain rfl := Subsingleton.elim d e
  exact h

def numeric (laws : K.Laws) : Numeric a.frame K.N (fun n => K.diagrams n ℕ) a.board where
  D v := (a.column v.1 v.2.val).D
  valid v := switch ((a.blocks v.1).decorated (a.tree v.1) laws (a.column v.1 v.2.val))
  closure v X _ := by
    change Amalgam.Closure.close (a.column v.1 v.2.val).D X = _
    congr 1
    apply Subsingleton.elim

def enumerate (X : Finset ℕ) : Fin X.card → ℕ := Numerical.coord X

theorem enumeration (X : Finset ℕ) : univ.image (enumerate X) = X := by
  rw [enumerate,← map_eq_image,Numerical.coord_eq]

theorem member (X : Finset ℕ) (i : Fin X.card) : enumerate X i ∈ X :=
  (X.equivFin.symm i).property

theorem each {X : Finset ℕ} {x : ℕ} (h : x ∈ X) : ∃ i, enumerate X i = x := by
  apply (full_image _ _).mp
  rwa [enumeration]

theorem items {X : Finset ℕ} (h : Within (Owned M n u) X) :
    Items M n u (enumerate X) :=
  ⟨fun i => h _ (member X i),fun _ _ e => (Numerical.coord X).injective e⟩

include a in
theorem target {x y : ℕ} (e : move M n u x = some y) : Owned M (n+1) u y :=
  ((a.tree n).2.2.2.2.2.2 u x y (a.move_iff.mp e)).1

/-- A live part of a numbered tuple is itself numbered, and its whole
image carries the same symbol. This one symbol determines all subtuple
labels in both fibres, including on tuples with repeated entries. -/
theorem transports {X : Finset ℕ} (v : Level M (n+2))
    (hb : a.board.block (a.frame.parent ⟨n+1,v⟩) X) :
    a.board.Transports a.frame ⟨n+1,v⟩ X := by
  let w := (up a.typed a.skeleton (n+1) v).val
  let f := move M n v.val
  let Y := live f X
  change numbered M n w X at hb
  by_cases ne : Y.Nonempty
  · have within : Within (Owned M n w) Y :=
      (numbered_internal hb).mono (filter_subset _ _)
    have hy := items within
    have source : K.HasBlock M n (enumerate Y) := by
      obtain ⟨k,b,x,hx,tag,rfl⟩ := hb
      apply (a.transport n).1 k Y.card v.val x _
        (((a.blocks n).has_iff x).mpr ⟨b,tag⟩) ⟨w,hy⟩ _ (card_pos.mpr ne)
      constructor
      · rw [Blocks.inside_iff,enumeration]
        exact filter_subset _ _
      · intro i
        constructor
        · rintro ⟨t,et⟩
          have e : x i ∈ Y := mem_live.mpr
            ⟨(full_image x _).mpr ⟨i,rfl⟩,t,a.move_iff.mpr et⟩
          obtain ⟨j,hj⟩ := each e
          exact ⟨j,hj.symm⟩
        · rintro ⟨j,hj⟩
          have hit : x i ∈ Y := hj.symm ▸ member Y j
          obtain ⟨y,e⟩ := (mem_live.mp hit).2
          exact ⟨y,a.move_iff.mp e⟩
    obtain ⟨c,hc⟩ := ((a.blocks n).has_iff _).mp source
    choose z ez using fun i => (mem_live.mp (show enumerate Y i ∈ live f X from member Y i)).2
    have tag : block M (n+1) z c :=
      (a.transport n).2.1 _ c v.val _ _ hc (fun i => a.move_iff.mp (ez i))
    obtain ⟨_,hz⟩ := (a.blocks (n+1)).located tag
    have hz' : Items M (n+1) v.val z := ⟨fun i => a.target (ez i),hz.2⟩
    have rang : out f X = univ.image z := by
      ext y
      rw [mem_out,full_image]
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨i,rfl⟩ := each (show x ∈ Y from mem_live.mpr ⟨hx,y,e⟩)
        exact ⟨i,Option.some.inj ((ez i).symm.trans e)⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,(mem_live.mp (member Y i)).1,ez i⟩
    refine ⟨fun _ => ⟨_,_,_,hy,hc,(enumeration _).symm⟩,
      fun _ => ⟨_,_,_,hz',tag,rang⟩,?_,?_⟩
    · intro x hx y hy t ex ey
      obtain ⟨i,rfl⟩ := each (show x ∈ Y from mem_live.mpr ⟨hx,t,ex⟩)
      obtain ⟨j,rfl⟩ := each (show y ∈ Y from mem_live.mpr ⟨hy,t,ey⟩)
      exact congrArg (enumerate Y) (hz.2 i j (Option.some.inj
        (((ez i).symm.trans ex).trans (ey.symm.trans (ez j)))))
    · intro m x y hx e
      choose g hg using fun i => each (show x i ∈ Y from mem_live.mpr ⟨hx i,y i,e i⟩)
      have hy' (i) : z (g i) = y i :=
        Option.some.inj ((ez (g i)).symm.trans ((congrArg f (hg i)).trans (e i)))
      change tags M n m x = tags M (n+1) m y
      rw [← show enumerate Y ∘ g = x from funext hg,← show z ∘ g = y from funext hy']
      funext b
      exact propext (((a.blocks n).tag_table hc m b g).trans
        ((a.blocks (n+1)).tag_table tag m b g).symm)
  · refine ⟨fun h => (ne h).elim,?_,?_,?_⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,e⟩ := mem_out.mp hy
      exact (ne ⟨x,mem_live.mpr ⟨hx,y,e⟩⟩).elim
    · intro x hx y hy t e _
      exact (ne ⟨x,mem_live.mpr ⟨hx,t,e⟩⟩).elim
    · intro m x y hx e
      exact (ne ⟨x 0,mem_live.mpr ⟨hx 0,y 0,e 0⟩⟩).elim

theorem edges : Edges a.board a.frame := by
  refine ⟨fun {_ _} _ => trivial,fun {_} _ => trivial,?_,?_⟩
  · rintro ⟨n,v⟩ x y h _ e
    cases n with
    | zero => exact (Nat.lt_irrefl 0 h.2).elim
    | succ n => exact a.target e
  · rintro ⟨n,v⟩ X h b
    cases n with
    | zero => exact (Nat.lt_irrefl 0 h.2).elim
    | succ n => exact a.transports v b

theorem valid (laws : K.Laws) : a.board.Valid a.frame :=
  (a.numeric laws).board_valid a.edges

theorem pending {v : Vertex M} {X : Finset ℕ} (h : a.board.In v X) :
    a.board.Pending v X ↔ K.Pending M v.1 (enumerate X) := by
  have loc : Within (Owned M v.1 v.2.val) X := h
  rw [(a.blocks _).pending_iff (a.tree _) (items loc),enumeration]
  exact ⟨fun p => p.2,fun p => ⟨h,p⟩⟩

def clock : Table (Vertex M) ℕ (Value M) :=
  fun v X =>
    if h : ∃ t, deadline M v.1 (enumerate X) t then
      let c := (a.skeleton.2.2 v.1).1.1
      let e := ((a.times v.1).1 _ (enumerate X)).2 _ _ c.choose_spec h.choose_spec
      ⟨h.choose,(supports a.typed e).2⟩
    else cut a.typed a.skeleton v.1

theorem decided {v : Vertex M} {X : Finset ℕ} (p : a.board.Pending v X) :
    deadline M v.1 (enumerate X) (a.clock v X).val := by
  have h := ((a.times v.1).1 _ (enumerate X)).1.mp ((a.pending p.1).mp p)
  unfold clock
  rw [dite_eq_left h]
  exact h.choose_spec

include a in
theorem image (X : Finset ℕ) :
    Image M n u (enumerate X) (enumerate (out (move M n u) X)) := by
  constructor
  · intro i t h
    have hit : t ∈ out (move M n u) X := mem_out.mpr ⟨_,member X i,a.move_iff.mpr h⟩
    obtain ⟨j,hj⟩ := each hit
    exact ⟨j,hj.symm⟩
  · intro j
    obtain ⟨x,hx,e⟩ := mem_out.mp (member (out (move M n u) X) j)
    obtain ⟨i,rfl⟩ := each hx
    exact ⟨i,a.move_iff.mp e⟩

theorem forward (v : Level M (n+2)) {X : Finset ℕ}
    (p : a.board.Pending (a.frame.parent ⟨n+1,v⟩) X)
    (q : a.board.Pending ⟨n+1,v⟩ (a.board.plus ⟨n+1,v⟩ X)) :
    ¬lt M (a.clock (a.frame.parent ⟨n+1,v⟩) X).val
      (a.clock ⟨n+1,v⟩ (a.board.plus ⟨n+1,v⟩ X)).val := by
  let Y := out (move M n v.val) X
  let Z := a.board.plus ⟨n+1,v⟩ X
  have hy : Within (Owned M (n+1) v.val) Y := by
    intro y h
    obtain ⟨_,_,e⟩ := mem_out.mp h
    exact a.target e
  have hz : Within (Owned M (n+1) v.val) Z := q.1
  have cl : Concrete.Closure M (n+1) (K.N (n+1)) v.val (enumerate Y) (enumerate Z) := by
    rw [(a.column _ _).closure (items hy) (items hz),enumeration,enumeration]
    rfl
  exact (a.transport n).2.2 X.card Y.card Z.card v.val _ _ _ _ _
    (a.image X) cl (a.decided p) (a.decided q)

theorem legal :
    let _ : LinearOrder (Value M) := ordering a.skeleton.1
    a.board.Legal a.frame a.clock := by
  let _ : LinearOrder (Value M) := ordering a.skeleton.1
  constructor
  · intro v X p
    exact ((a.times v.1).1 _ (enumerate X)).2 _ _
      ((cut_iff a.typed a.skeleton v.1 _).mpr rfl) (a.decided p)
  · intro v X Y p q sub
    apply le_of_not_gt
    have ins : inside (enumerate X) (enumerate Y) := by
      rw [Blocks.inside_iff,enumeration,enumeration]
      exact sub
    exact (a.times v.1).2 X.card Y.card _ _ _ _ ins (a.decided p) (a.decided q)
  · rintro ⟨n,v⟩ X h p q
    cases n with
    | zero => exact (Nat.lt_irrefl 0 h.2).elim
    | succ n => exact le_of_not_gt (a.forward v p q)

end Scene
end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.Scene.valid
#print axioms Transfer.Concrete.Menu.Scene.legal
#print axioms Transfer.Concrete.Menu.Scene.numeric

/-!
# Reading the order on a block

The first-order signature has symbols for whole blocks. Two comparable
representatives need not form a block of size two. Their order is instead
read by membership in the strong closure of the upper representative.
This comparison is preserved on every live part of a block.
-/

namespace Transfer.Concrete.Menu.Scene
open Finset _root_.Transfer.Tree Skeleton Predimension Predimension.Amalgam
open scoped Classical
noncomputable section

variable {K : Menu} {M : Model} {n k u b : ℕ}
    (a : K.Scene M)

def relates (n u x y : ℕ) : Prop := x ∈ Amalgam.Closure.close (a.column n u).D {y}

def pairLabel (n u : ℕ) : TupleCode ℕ (fun _ => Prop)
  | 1, x => a.relates n u (x 0) (x 1)
  | _, _ => False

def ordered : Board (Vertex M) ℕ (fun _ => Prop) where
  node := a.board.node
  point := a.board.point
  block := a.board.block
  close := a.board.close
  edge := a.board.edge
  code v := a.pairLabel v.1 v.2.val

theorem rel (v : Vertex M) (x y : ℕ) :
    a.ordered.rel id v x y ↔ a.relates v.1 v.2.val x y := Iff.rfl

theorem singleton {x : Fin k → ℕ} (hx : Items M n u x) (hb : block M n x b)
    (i j : Fin k) : a.relates n u (x i) (x j) ↔ i ∈ K.span b {j} := by
  have sp := ((a.blocks n).admitted (a.tree n) hx hb).2.2 {j}
  have e := ((a.column n u).closure_slice hx _ _).mp sp.2.1
  rw [image_singleton] at e
  rw [relates,e]
  constructor
  · intro h
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    exact hx.2 l i e ▸ hl
  · exact mem_image_of_mem _

theorem carries {X : Finset ℕ} (v : Level M (n+2))
    (mark : a.board.block (a.frame.parent ⟨n+1,v⟩) X)
    (x y : Fin 2 → ℕ) (hx : ∀ i, x i ∈ X)
    (e : ∀ i, move M n v.val (x i) = some (y i)) :
    a.relates n (up a.typed a.skeleton (n+1) v).val (x 0) (x 1) ↔
      a.relates (n+1) v.val (y 0) (y 1) := by
  let f := move M n v.val
  let Y := live f X
  have h (i) : x i ∈ Y := mem_live.mpr ⟨hx i,y i,e i⟩
  have liveBlock : numbered M n (up a.typed a.skeleton (n+1) v).val Y :=
    (a.transports v mark).closed ⟨x 0,h 0⟩
  obtain ⟨k,b,z,hz,hb,ez⟩ := liveBlock
  have mem (i) : z i ∈ live f X := by
    change z i ∈ Y
    rw [ez]
    exact (full_image _ _).mpr ⟨i,rfl⟩
  choose w ew using fun i => (mem_live.mp (mem i)).2
  have bw : block M (n+1) w b :=
    (a.transport n).2.1 _ b v.val _ _ hb (fun i => a.move_iff.mp (ew i))
  obtain ⟨_,hw⟩ := (a.blocks (n+1)).located bw
  have hw' : Items M (n+1) v.val w := ⟨fun i => a.target (ew i),hw.2⟩
  have pre (i) : ∃ j, z j = x i :=
    (full_image _ _).mp (ez ▸ h i)
  choose g hg using pre
  have hg' (i) : w (g i) = y i := Option.some.inj
    ((ew (g i)).symm.trans ((congrArg f (hg i)).trans (e i)))
  rw [← hg 0,← hg 1,← hg' 0,← hg' 1,a.singleton hz hb,a.singleton hw' bw]

theorem order_valid (laws : K.Laws) : a.ordered.Valid a.frame := by
  have ok := a.valid laws
  refine ⟨ok.support,ok.parent,ok.internal,ok.nonempty,ok.empty,ok.inside,
    ok.closed,ok.next,?_⟩
  rintro ⟨n,v⟩ X e h
  have tr := ok.map (v := ⟨n,v⟩) e h
  refine ⟨tr.closed,tr.target,tr.inj,?_⟩
  intro k x y hx hy
  cases n with
  | zero => exact (Nat.lt_irrefl 0 e.2).elim
  | succ n =>
    match k with
    | 0 => rfl
    | 1 => exact propext (a.carries v h x y hx hy)
    | _+2 => rfl

theorem order_legal :
    let _ : LinearOrder (Value M) := ordering a.skeleton.1
    a.ordered.Legal a.frame a.clock := by
  let _ : LinearOrder (Value M) := ordering a.skeleton.1
  exact ⟨a.legal.above,a.legal.mono,a.legal.forward⟩

end
end Transfer.Concrete.Menu.Scene

namespace Transfer.DiagramTypes.Coding
open Normal Normal.Admission Relational Concrete Concrete.Skeleton
open Finset _root_.Transfer.Tree Predimension.Amalgam
open scoped Classical
noncomputable section

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c) {M : Concrete.Model} {n u : ℕ}

structure Numbering (M : Concrete.Model) (n u : ℕ) (X : Finset ℕ) where
  d : DiagramTypes.Entry c
  listed : d ∈ C.K.L n
  x : Fin d.val.n → ℕ
  items : Items M n u x
  symbol : block M n x (C.code d)
  range : X = univ.image x

variable (a : C.menu.Scene M)

include a in
theorem numbering {X : Finset ℕ} (h : numbered M n u X) :
    Nonempty (C.Numbering M n u X) := by
  obtain ⟨k,b,x,hx,hb,rfl⟩ := h
  obtain ⟨d,mem,rfl,rfl⟩ := C.mem_list.mp (((a.blocks n).admitted (a.tree n) hx hb).1)
  exact ⟨⟨d,mem,x,hx,hb,rfl⟩⟩

theorem entry_refl (d : DiagramTypes.Entry c) (i : Fin d.val.n) : d.val.r i i := by
  obtain ⟨_,_,had,⟨p⟩⟩ := d.property
  rw [Admissible] at had
  exact (p.order i i).mpr (had.1.refl _ (p.active i))

theorem entry_anti (d : DiagramTypes.Entry c) {i j : Fin d.val.n}
    (h : d.val.r i j) (g : d.val.r j i) : i = j := by
  obtain ⟨_,_,had,⟨p⟩⟩ := d.property
  rw [Admissible] at had
  exact p.vertex.injective
    (had.1.antisymm (p.active j) ((p.order _ _).mp h) ((p.order _ _).mp g))

theorem order_code {d : DiagramTypes.Entry c} {x : Fin d.val.n → ℕ}
    (hx : Items M n u x) (hb : block M n x (C.code d)) (i j : Fin d.val.n) :
    a.relates n u (x i) (x j) ↔ d.val.r i j := by
  rw [a.singleton hx hb,C.mem_span]
  simp only [C.rel_code,mem_singleton,forall_eq,Finset.singleton_nonempty,true_and]
  exact ⟨fun h => h j (entry_refl d j),fun h _ e => d.property.laws.2 _ _ _ h e⟩

namespace Numbering
variable {C} {X : Finset ℕ} (s : C.Numbering M n u X)

theorem here (i) : s.x i ∈ X := by
  exact s.range.symm.subset ((full_image _ _).mpr ⟨i,rfl⟩)

theorem find {x} (h : x ∈ X) : ∃ i, s.x i = x := by
  apply (full_image _ _).mp
  rwa [← s.range]

theorem order (i j) : a.relates n u (s.x i) (s.x j) ↔ s.d.val.r i j :=
  C.order_code a s.items s.symbol i j

end Numbering

/-- The local order axioms on the actual representatives follow from
legality of the corresponding finite chart. -/
theorem geometry : Geometry a.ordered id := by
  have ok := a.valid C.laws
  have mark {v : Menu.Scene.Vertex M} {X Y : Finset ℕ} (h : a.ordered.block v Y)
      (sub : X ⊆ Y) (ne : X.Nonempty) : a.ordered.block v (a.ordered.close v X) :=
    ((a.blocks _).decorated (a.tree _) C.laws (a.column v.1 v.2.val)).rules.parts Y h X sub ne
  refine ⟨fun {_ _} h => Predimension.Amalgam.Closure.extensive _ h,
    fun {_ _ _} h s e => mark h s e,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v X h x hx
    obtain ⟨s⟩ := C.numbering a (n := v.1) (u := v.2.val) (X := X) h
    obtain ⟨i,rfl⟩ := s.find hx
    exact (s.order a i i).mpr (entry_refl s.d i)
  · intro v X h x hx y hy
    obtain ⟨s⟩ := C.numbering a (n := v.1) (u := v.2.val) (X := X) h
    obtain ⟨i,rfl⟩ := s.find hx
    obtain ⟨j,rfl⟩ := s.find hy
    intro ij ji
    exact congrArg s.x (entry_anti s.d ((s.order a i j).mp ij) ((s.order a j i).mp ji))
  · intro v X h x hx y hy z hz
    obtain ⟨s⟩ := C.numbering a (n := v.1) (u := v.2.val) (X := X) h
    obtain ⟨i,rfl⟩ := s.find hx
    obtain ⟨j,rfl⟩ := s.find hy
    obtain ⟨k,rfl⟩ := s.find hz
    intro ij jk
    exact (s.order a i k).mpr (s.d.property.laws.2 _ _ _
      ((s.order a i j).mp ij) ((s.order a j k).mp jk))
  · intro v X h x hx y hy
    obtain ⟨s⟩ := C.numbering a (n := v.1) (u := v.2.val) (X := X) h
    obtain ⟨i,rfl⟩ := s.find hx
    obtain ⟨j,rfl⟩ := s.find hy
    obtain ⟨k,hk,least⟩ := s.d.property.lub {i,j} (insert_nonempty _ _)
    refine ⟨s.x k,s.here k,(s.order a i k).mpr (hk i (by simp)),
      (s.order a j k).mpr (hk j (by simp)),?_⟩
    intro z hz
    obtain ⟨l,rfl⟩ := s.find hz
    intro il jl
    apply (s.order a k l).mpr
    apply least
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact (s.order a _ _).mp il
    · obtain rfl := mem_singleton.mp ht
      exact (s.order a _ _).mp jl
  · intro v X h
    obtain ⟨s⟩ := C.numbering a (n := v.1) (u := v.2.val) (X := X) h
    refine ⟨s.x s.d.val.root,s.here _,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := s.find hx
    exact (s.order a _ _).mpr (s.d.property.laws.1 _)
  · intro v X Y _ hy x _ y _ hxy le
    exact ok.inside (v := v) (A := {y}) hy (singleton_subset_iff.mpr hxy) le
  · intro v X h x hx
    have sub : ({x} : Finset ℕ) ⊆ X := singleton_subset_iff.mpr hx
    have e : X.filter (fun y => a.ordered.rel id v y x) = a.ordered.close v {x} := by
      ext y
      rw [mem_filter]
      exact ⟨And.right,fun h' => ⟨ok.inside (v := v) h sub h',h'⟩⟩
    rw [e]
    exact mark h sub (singleton_nonempty _)

end
end Transfer.DiagramTypes.Coding

#print axioms Transfer.DiagramTypes.Coding.geometry

