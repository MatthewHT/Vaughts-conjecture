/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ExtensionTheory
import Transfer.NodeConcreteGeometry
import Transfer.ModelBorelLimit
import Transfer.ModelBorelBranch

/-!
# The decorated path read from a concrete model

Number one continuing block at a time. Each inclusion is certified by
the subtuple axiom. Across an edge, first transport a chosen listing
using the same symbol and then compare the two listings at the new
level. This supplies both directions of the restriction test without
making coherent choices of enumerations.
-/

namespace Transfer.Concrete.Readout
open DiagramTypes Normal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {I X : Type} [Preorder I] {D : Joint.Data I X} {M : Concrete.Model}

/-- The coordinates of a branch, before quotienting its surviving points. -/
structure Along (C : Coding c) (M : Concrete.Model) (D : Joint.Data I X) where
  a : C.menu.Scene M
  orders : D.LocalOrders
  subs : D.Subblocks
  path : ℕ → ℕ
  name : X → ℕ
  sep : ∀ {x y}, D.level x = D.level y → name x = name y → x = y
  owns : ∀ x, owner M (D.level x) (name x) (path (D.level x))
  moves : ∀ x y, D.edge x = some y → edge M (D.level x) (path (D.level x + 1)) (name x) (name y)
  mark : ∀ B, D.block B ↔ ∃ n, (∀ x ∈ B, D.level x = n) ∧
    numbered M n (path n) (B.image name)
  order : ∀ b x y, D.system.localLE b x y ↔
    a.relates (D.level x.val) (path (D.level x.val)) (name x.val) (name y.val)

namespace Along
variable (p : Along C M D) {d e : Entry c}

def names (p : Along C M D) (x : Fin d.val.n → D.Rep) : Fin d.val.n → ℕ :=
  fun i => p.name (x i).val

def Listed (p : Along C M D) (d : Entry c) (x : Fin d.val.n → D.Rep) :=
  ∃ n, (∀ i, D.level (x i).val = n) ∧ block M n (p.names (d := d) x) (C.code d)

variable {p} {x : Fin d.val.n → D.Rep} {y : Fin e.val.n → D.Rep}

theorem Listed.next (h : p.Listed d x) : p.Listed d (D.system.step ∘ x) := by
  obtain ⟨n,lev,hb⟩ := h
  refine ⟨n+1,fun i => (D.system.nextLevel (x i)).trans (congrArg Nat.succ (lev i)),?_⟩
  apply (p.a.transport n).2.1 _ _ (p.path (n+1)) _ _ hb
  intro i
  have he := p.moves _ _ (D.step_eq (x i))
  rw [lev] at he
  exact he

theorem Listed.restrict (h : p.Listed d x) (g : p.Listed e y)
    (sub : ∀ i, ∃ j, y j = x i) :
    ∃ f : Restriction d.val e.val, ∀ i, y (f.vertex i) = x i := by
  choose f hf using sub
  obtain ⟨n,hn,bn⟩ := h
  obtain ⟨m,hm,bm⟩ := g
  have eq : m = n := (hm (f d.val.root)).symm.trans
    ((congrArg (fun z : D.Rep => D.level z.val) (hf d.val.root)).trans (hn _))
  subst m
  have he : p.names (d := e) y ∘ f = p.names (d := d) x :=
    funext fun i => congrArg (fun z : D.Rep => p.name z.val) (hf i)
  have part := ((p.a.blocks n).2.2.2 _ _ _ (C.code d) _ bm f).mp (by rwa [he])
  obtain ⟨j,hj⟩ := (C.part_code e d f).mp part
  exact ⟨j,fun i => (congrArg y (hj i).symm).trans (hf i)⟩

theorem Listed.into (h : p.Listed d x) :
    ∃ b : D.Continuing, ∀ i, D.system.mem b (x i) := by
  obtain ⟨n,lev,hb⟩ := h
  let Xs := univ.image (fun i => (x i).val)
  have hom : ∀ z ∈ Xs, D.level z = n := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact lev i
  have alive : ∀ z ∈ Xs, D.survives z := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (x i).property
  obtain ⟨_,hi⟩ := (p.a.blocks n).located hb
  have own : Items M n (p.path n) (p.names (d := d) x) := by
    refine ⟨?_,hi.2⟩
    intro i
    have e := p.owns (x i).val
    rw [lev] at e
    exact e
  have mark : D.block Xs := by
    apply (p.mark _).mpr
    refine ⟨n,hom,_,_,_,own,hb,?_⟩
    change Xs.image p.name = univ.image (p.name ∘ fun i => (x i).val)
    unfold Xs
    rw [image_image]
  exact ⟨⟨Xs,mark,alive⟩,fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

variable (p)

structure Sheet (p : Along C M D) (b : D.Continuing) where
  d : Entry c
  row : Fin d.val.n ↪ D.Rep
  mem : ∀ x, D.system.mem b x ↔ ∃ i, row i = x
  listed : p.Listed d row

theorem sheets (b : D.Continuing) : Nonempty (p.Sheet b) := by
  obtain ⟨n,lev,hb⟩ := (p.mark b.val).mp b.property.1
  obtain ⟨q⟩ := C.numbering p.a hb
  have pre (i) : ∃ z ∈ b.val, p.name z = q.x i := mem_image.mp (q.here i)
  choose z hz eq using pre
  let r : Fin q.d.val.n ↪ D.Rep :=
    ⟨fun i => ⟨z i,b.property.2 _ (hz i)⟩,
      fun i j h => q.items.2 i j ((eq i).symm.trans
        ((congrArg (fun w : D.Rep => p.name w.val) h).trans (eq j)))⟩
  have mem (w) : D.system.mem b w ↔ ∃ i, r i = w := by
    constructor
    · intro hw
      obtain ⟨i,hi⟩ := q.find (mem_image.mpr ⟨w.val,hw,rfl⟩)
      exact ⟨i,Subtype.ext (p.sep ((lev _ (hz i)).trans (lev _ hw).symm) ((eq i).trans hi))⟩
    · rintro ⟨i,rfl⟩
      exact hz i
  have e : p.names (d := q.d) r = q.x := funext eq
  exact ⟨⟨q.d,r,mem,n,fun i => lev _ (hz i),by rw [e]; exact q.symbol⟩⟩

namespace Sheet
variable {p} {b : D.Continuing} (q : p.Sheet b)

theorem active (i) : D.system.mem b (q.row i) := (q.mem _).mpr ⟨i,rfl⟩

theorem order (i j) :
    q.d.val.r i j ↔ D.system.localLE b (q.row i) (q.row j) := by
  obtain ⟨n,lev,h⟩ := q.listed
  obtain ⟨_,items⟩ := (p.a.blocks n).located h
  have own : Items M n (p.path n) (p.names (d := q.d) q.row) := by
    refine ⟨?_,items.2⟩
    intro k
    have hi := p.owns (q.row k).val
    rw [lev] at hi
    exact hi
  rw [p.order,lev]
  exact (C.order_code p.a own h i j).symm

theorem top : q.row q.d.val.root = D.system.top b := by
  obtain ⟨i,hi⟩ := (q.mem _).mp (D.system.topMem b)
  have h := D.system.toTop b _ (q.active q.d.val.root)
  rw [← hi] at h ⊢
  exact congrArg q.row (Coding.entry_anti q.d ((q.order _ _).mpr h) (q.d.property.laws.1 i))

end Sheet

def sheet (b : D.Continuing) : p.Sheet b := Classical.choice (p.sheets b)

/-- All forward and backward comparisons of continuing blocks are
finite restrictions of actual entries in the enumerated catalogue. -/
def decoration : D.Decorated c where
  orders := p.orders
  subblocks := p.subs
  d b := (p.sheet b).d
  row b := (p.sheet b).row
  mem b := (p.sheet b).mem
  top b := (p.sheet b).top
  order b := (p.sheet b).order
  part b a sub := (p.sheet b).listed.restrict (p.sheet a).listed
    (fun i => ((p.sheet a).mem _).mp (sub _ ((p.sheet b).active i)))
  forward b := (p.sheet b).listed.next.restrict (p.sheet (D.system.up b)).listed
    (fun i => ((p.sheet (D.system.up b)).mem _).mp (D.system.forward _ _ ((p.sheet b).active i)))
  backward b := by
    apply (p.sheet (D.system.up b)).listed.restrict (p.sheet b).listed.next
    intro i
    obtain ⟨x,hx,eq⟩ := D.system.onto b _ ((p.sheet (D.system.up b)).active i)
    obtain ⟨j,rfl⟩ := ((p.sheet b).mem _).mp hx
    exact ⟨j,eq⟩

end Along

open VaughtChallenge
variable {T : L.Theory} {A : Input T}

private theorem table_iff (n : ℕ) (d : Entry c) (t : Fin d.val.n → ℕ) :
    tableAt C A n d t ↔ block A.val.val n t (C.code d) := by
  have eq {m : ℕ} (pos : 0 < m) (x : Fin m → ℕ) :
      signature.holds A.val.val
        ⟨.block n (m-1) (C.code d),Nat.sub_add_cancel pos⟩ x ↔
        block A.val.val n x (C.code d) := by
    cases m with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ _ => rfl
  exact eq (Fin.pos d.val.root) t

theorem Along.test (p : Along C A.val.val D) (h : vertices.Identifies A D)
    (tags : ∀ z, h.tag z = Nat.pair (D.level z) (p.name z)) :
    BlockTest C A h p.decoration where
  written b := by
    let q := p.sheet b
    obtain ⟨n,lev,hb⟩ := q.listed
    have listed := C.code_mem q.d (n := n)
    refine ⟨n,p.names (d := q.d) q.row,listed.mp ((p.a.blocks n).2.2.1 _ _ _ hb).1,
      (table_iff _ _ _).mpr hb,?_⟩
    intro i
    exact (tags (q.row i).val).trans (congrArg (fun m => Nat.pair m (p.name (q.row i).val)) (lev i))
  read n d t _ ht _ x hx := by
    have eq (i) : D.level (x i).val = n ∧ p.name (x i).val = t i := by
      have e := congrArg Nat.unpair ((tags (x i).val).symm.trans (hx i))
      simpa only [Nat.unpair_pair,Prod.mk.injEq] using e
    have l : p.Listed d x := by
      refine ⟨n,fun i => (eq i).1,?_⟩
      rw [show p.names (d := d) x = t from funext fun i => (eq i).2]
      exact (table_iff _ _ _).mp ht
    obtain ⟨b,sub⟩ := l.into
    exact ⟨b,l.restrict (p.sheet b).listed (fun i => ((p.sheet b).mem _).mp (sub i))⟩

/-- Extract the complete path object consumed by the Borel readout from
the concrete local theory. Its representatives retain the original
natural-number coordinates. -/
def pathOfModel (C : Coding c) (A : Input T)
    (typed : signature.Typed A.val.val) (localTheory : C.menu.LocalTheory A.val.val) :
    Path C A := by
  let a := localTheory.scene typed
  let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
  let P : Tree.Branch a.frame a.ordered a.clock :=
    { valid := a.order_valid C.laws
      legal := a.order_legal
      test := id
      geom := C.geometry a
      path := fun n => ⟨n,node A (n+1)⟩
      edgeNode := fun _ => ⟨trivial,Nat.zero_lt_succ _⟩
      parent := fun n => congrArg (fun v : Skeleton.Level A.val.val (n+1) =>
        (⟨n,v⟩ : Menu.Scene.Vertex A.val.val))
          (parent A typed a.skeleton localTheory.2.1 (n+1))
      increasing := (Skeleton.base typed a.skeleton).inc
      cofinal := cofinal A typed a.skeleton }
  let w : Along C A.val.val P.data :=
    { a := a
      orders := P.orders
      subs := P.subblocks
      path := fun n => (node A (n+1)).val
      name := P.name
      sep := fun {_ _} => P.sep
      owns := fun x => x.property
      moves := fun x y e => a.move_iff.mp ((P.edge_iff (x := x) (y := y) rfl).mp e).2
      mark := by
        intro B
        have eq : P.names B = B.image P.name := by
          ext t
          simp only [Tree.Branch.names,Finset.mem_image]
        change (∃ n, P.At B n ∧ a.ordered.block (P.path n) (P.names B)) ↔
          (∃ n, P.At B n ∧ a.ordered.block (P.path n) (B.image P.name))
        rw [eq]
      order := fun _ _ _ => Iff.rfl }
  let h := identify A typed P (fun _ _ => Iff.rfl) (fun _ _ _ => a.move_iff)
  exact { I := Skeleton.Value A.val.val
          X := P.Rep
          D := P.data
          h := h
          F := w.decoration
          test := w.test h (fun _ => rfl) }

/-- Every represented-path model of the actual extension theory has
the decorated system, with no additional hypotheses. -/
def actualPath (C : Coding c) (A : Input C.menu.theory) : Path C A :=
  let h := (C.menu.models_iff A.val.val).mp A.val.property
  pathOfModel C A h.1 h.2.1

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.Along.decoration
#print axioms Transfer.Concrete.Readout.pathOfModel

#print axioms Transfer.Concrete.Readout.actualPath

