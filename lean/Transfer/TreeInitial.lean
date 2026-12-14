/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeUnion

/-!
# The initial tree for realization

Put copies of the entire semilattice at the positive nodes of a path,
leaving room in the ambient name sort for the points of later
attachments. The root has no points. At a positive node use the
canonical core and free complement of Realization.Stage. The original
tuple codes are copied without alteration at every level.
-/

open Finset
open scoped Classical
namespace Transfer.Tree
open Realization
noncomputable section

universe u
variable {U V I A : Type} {K : ℕ → Type u} {F : Frame U I}
  [SemilatticeSup A] {D : Ideals A} {L : Lists D.parts}

structure Copy (F : Frame U I) (K : ℕ → Type u) (V : Type) (p : Realization.Path L) where
  path : ℕ → U
  level : ∀ n, F.level (path n) = n+1
  parent : ∀ n, F.parent (path (n+1)) = path n
  i : A ↪ V
  code : ∀ n, (Fin (n+1) → V) → K n
  test : K 1 → Prop
  reads : ∀ x y, test (code 1 (pair (i x) (i y))) ↔ x ≤ y

namespace Copy
variable {p : Realization.Path L} [Nonempty A] (Z : Copy F K V p)

def pull (X : Finset V) : Finset A := X.image (Function.invFun Z.i)

theorem pull_image (X : Finset A) : Z.pull (X.image Z.i) = X := by
  ext a
  rw [pull,image_image,mem_image]
  exact ⟨fun ⟨b,hb,e⟩ => by
    have h : b = a := (Function.leftInverse_invFun Z.i.injective b).symm.trans e
    exact h ▸ hb,
    fun h => ⟨a,h,Function.leftInverse_invFun Z.i.injective a⟩⟩

theorem image_pull {X : Finset V} (h : ∀ x ∈ X, ∃ a, Z.i a = x) :
    (Z.pull X).image Z.i = X := by
  rw [pull,image_image]
  have eq (x) (hx : x ∈ X) : (Z.i ∘ Function.invFun Z.i) x = x := by
    obtain ⟨a,rfl⟩ := h _ hx
    exact congrArg Z.i (Function.leftInverse_invFun Z.i.injective a)
  ext x
  rw [mem_image]
  exact ⟨fun ⟨y,hy,e⟩ => (show y = x from (eq y hy).symm.trans e) ▸ hy,fun hx => ⟨x,hx,eq x hx⟩⟩

def onPath (v : U) := v = Z.path (F.level v - 1)

def board : Board U V K where
  node v := v = F.parent (Z.path 0) ∨ Z.onPath v
  point v x := Z.onPath v ∧ ∃ a, Z.i a = x
  block v W := Z.onPath v ∧ ∃ X, p.IsBlock (F.level v - 1) X ∧ X.image Z.i = W
  close v W := ((p.level (F.level v - 1)).close (Z.pull W)).image Z.i
  edge v x := if 1 < F.level v then some x else none
  code _ := Z.code

def deadlines : Table U V I := fun _ X => F.t (p.first (Z.pull X) + 1)

omit [Nonempty A] in
theorem path_mem (n : ℕ) : Z.onPath (Z.path n) := by
  unfold onPath
  rw [Z.level,Nat.add_sub_cancel]

omit [Nonempty A] in
theorem positive {v} (h : Z.onPath v) : 0 < F.level v := by
  rw [h,Z.level]
  exact Nat.zero_lt_succ _

omit [Nonempty A] in
theorem root : F.level (F.parent (Z.path 0)) = 0 := by
  have h := F.step (Z.path 0) (by rw [Z.level]; decide)
  rw [Z.level] at h
  omega

theorem from_parent {v} (he : Z.board.Edge F v) (hp : Z.onPath (F.parent v)) :
    Z.onPath v ∧ 1 < F.level v ∧ F.level v - 1 = F.level (F.parent v) - 1 + 1 := by
  have pos := Z.positive hp
  have step := F.step v he.2
  refine ⟨?_,by omega,by omega⟩
  rcases he.1 with rfl | h
  · rw [Z.root] at step
    omega
  · exact h

theorem empty (v) : Z.board.close v ∅ = ∅ := by
  change ((p.level (F.level v - 1)).close (Z.pull ∅)).image Z.i = ∅
  have h : Z.pull ∅ = ∅ := by simp [pull]
  rw [h,(p.level _).close_on (empty_subset _),D.parts.empty,image_empty]

theorem pull_sub {W : Finset V} {X : Finset A} (h : W ⊆ X.image Z.i) :
    Z.pull W ⊆ X := by
  have hh := image_subset_image (f := Function.invFun Z.i) h
  change Z.pull W ⊆ Z.pull (X.image Z.i) at hh
  rwa [Z.pull_image] at hh

theorem inside {v X Y} (hb : Z.board.block v Y) (h : X ⊆ Y) :
    Z.board.close v X ⊆ Y := by
  obtain ⟨_,B,hB,rfl⟩ := hb
  have ht := Z.pull_sub h
  have hh := D.parts.mono ht
  rw [hB.2.2] at hh
  change ((p.level (F.level v - 1)).close (Z.pull X)).image Z.i ⊆ _
  rw [(p.level _).close_on (ht.trans hB.2.1)]
  exact image_subset_image hh

theorem id_out {v} (h : 1 < F.level v) (W : Finset V) :
    out (Z.board.edge v) W = W := by
  ext y
  simp [mem_out,board,h]

theorem transport {v W} (he : Z.board.Edge F v) (hb : Z.board.block (F.parent v) W) :
    Z.board.Transports F v W := by
  obtain ⟨hv,pos,lev⟩ := Z.from_parent he hb.1
  have eq (x) : Z.board.edge v x = some x := ite_eq_left pos
  constructor
  · have e : live (Z.board.edge v) W = W :=
      Finset.filter_eq_self.mpr (fun x _ => by simp [eq])
    rw [e]
    exact fun _ => hb
  · rw [Z.id_out pos]
    obtain ⟨_,B,hB,rfl⟩ := hb
    exact fun _ => ⟨hv,B,p.block_later hB (by rw [lev]; exact Nat.le_succ _),rfl⟩
  · intro x _ y _ z e f
    exact Option.some.inj (((eq x).symm.trans e).trans (f.symm.trans (eq y)))
  · intro n x y _ e
    have h : x = y := funext fun j => Option.some.inj ((eq (x j)).symm.trans (e j))
    subst y
    rfl

theorem valid : Z.board.Valid F where
  support h := Or.inr h.1
  parent := by
    rintro v ⟨rfl | h,pos⟩
    · rw [Z.root] at pos
      omega
    · rw [h]
      cases F.level v - 1 with
      | zero => exact Or.inl rfl
      | succ n => rw [Z.parent]; exact Or.inr (Z.path_mem n)
  internal := by
    rintro _ _ ⟨hv,A,hA,rfl⟩ x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨hv,a,rfl⟩
  nonempty := by
    rintro _ _ ⟨_,A,hA,rfl⟩
    exact hA.1.image _
  empty := Z.empty
  inside := Z.inside
  closed := by
    intro v X h
    by_cases hn : X.Nonempty
    · obtain ⟨a,ha⟩ := hn
      intro x hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      exact ⟨(h a ha).1,b,rfl⟩
    · rw [not_nonempty_iff_eq_empty.mp hn,Z.empty]
      exact fun x hx => (notMem_empty x hx).elim
  next := by
    intro v x y he hx f
    obtain ⟨hv,pos,_⟩ := Z.from_parent he hx.1
    have e : Z.board.edge v x = some x := ite_eq_left pos
    exact ⟨hv,Option.some.inj (e.symm.trans f) ▸ hx.2⟩
  map := Z.transport

theorem image_of_set {v W} (hw : Z.board.In v W) : (Z.pull W).image Z.i = W :=
  Z.image_pull (fun _ hx => (hw _ hx).2)

theorem pending {v W} (hw : Z.board.Pending v W) :
    Z.onPath v ∧ p.Pending (F.level v - 1) (Z.pull W) := by
  obtain ⟨x,hx⟩ := hw.2.1
  have hv := (hw.1 x hx).1
  refine ⟨hv,hw.2.1.image _,?_⟩
  rintro ⟨B,hb,sub⟩
  have h := image_subset_image (f := Z.i) sub
  rw [Z.image_of_set hw.1] at h
  exact hw.2.2 ⟨_,⟨hv,B,hb,rfl⟩,h⟩

variable [LinearOrder I]
theorem legal (inc : StrictMono F.t) : Z.board.Legal F Z.deadlines where
  above h := by
    obtain ⟨hv,hs⟩ := Z.pending h
    have := Z.positive hv
    have := p.pending_lt hs
    apply inc
    omega
  mono _ _ h := inc.monotone (Nat.succ_le_succ (p.first_mono (image_subset_image (f := Function.invFun Z.i) h)))
  forward := by
    intro v W he h _
    obtain ⟨hp,hs⟩ := Z.pending h
    obtain ⟨_,pos,lev⟩ := Z.from_parent he hp
    have eq : Z.pull (Z.board.plus v W) = p.plus (F.level (F.parent v) - 1) (Z.pull W) := by
      rw [Board.plus,Z.id_out pos]
      change Z.pull (((p.level (F.level v - 1)).close (Z.pull W)).image Z.i) = _
      rw [Z.pull_image,lev]
      rfl
    unfold deadlines
    rw [eq,p.first_plus hs]

omit [LinearOrder I]

theorem principal {v W} (h : Z.board.block v W) :
    ∃ a, p.IsBlock (F.level v - 1) (D.down a) ∧ (D.down a).image Z.i = W := by
  obtain ⟨_,B,hb,rfl⟩ := h
  obtain ⟨a,rfl⟩ := (D.principal_iff hb.1).mp hb.2.2
  exact ⟨a,hb,rfl⟩

theorem read (v x y) : Z.board.rel Z.test v (Z.i x) (Z.i y) ↔ x ≤ y := Z.reads x y

theorem part {v A B} (hb : Z.board.block v B) (hs : A ⊆ B) (hn : A.Nonempty) :
    Z.board.block v (Z.board.close v A) := by
  obtain ⟨hv,X,hx,rfl⟩ := hb
  have hi := Z.pull_sub hs
  have hsub := D.parts.mono hi
  rw [hx.2.2] at hsub
  refine ⟨hv,D.parts.cl (Z.pull A),
    ⟨(hn.image _).mono (D.parts.ext _),hsub.trans hx.2.1,D.parts.idem _⟩,?_⟩
  change _ = ((p.level (F.level v - 1)).close (Z.pull A)).image Z.i
  rw [(p.level _).close_on (hi.trans hx.2.1)]

theorem geometry : Geometry Z.board Z.test where
  extensive := by
    intro v X h
    have e := Z.image_of_set h
    exact (show X ⊆ (Z.pull X).image Z.i from by rw [e]).trans
      (image_subset_image ((p.level (F.level v - 1)).sub_close _))
  part := Z.part
  refl := by
    intro v W hb x hx
    obtain ⟨a,rfl⟩ := (Z.valid.internal hb x hx).2
    exact (Z.read _ _ _).mpr le_rfl
  antisymm := by
    intro v W hb x hx y hy h k
    obtain ⟨a,rfl⟩ := (Z.valid.internal hb x hx).2
    obtain ⟨b,rfl⟩ := (Z.valid.internal hb y hy).2
    exact congrArg Z.i (le_antisymm ((Z.read _ _ _).mp h) ((Z.read _ _ _).mp k))
  trans := by
    intro v W hb x hx y hy z hz h k
    obtain ⟨a,rfl⟩ := (Z.valid.internal hb x hx).2
    obtain ⟨b,rfl⟩ := (Z.valid.internal hb y hy).2
    obtain ⟨c,rfl⟩ := (Z.valid.internal hb z hz).2
    exact (Z.read _ _ _).mpr (((Z.read _ _ _).mp h).trans ((Z.read _ _ _).mp k))
  join := by
    intro v W hb x hx y hy
    obtain ⟨a,_,rfl⟩ := Z.principal hb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    refine ⟨Z.i (b ⊔ c),mem_image_of_mem _ (D.mem.mpr (sup_le (D.mem.mp hb) (D.mem.mp hc))),
      (Z.read _ _ _).mpr le_sup_left,(Z.read _ _ _).mpr le_sup_right,?_⟩
    intro w hw h k
    obtain ⟨d,_,rfl⟩ := mem_image.mp hw
    exact (Z.read _ _ _).mpr (sup_le ((Z.read _ _ _).mp h) ((Z.read _ _ _).mp k))
  greatest := by
    intro v W hb
    obtain ⟨a,_,rfl⟩ := Z.principal hb
    refine ⟨Z.i a,mem_image_of_mem _ (D.mem.mpr le_rfl),?_⟩
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact (Z.read _ _ _).mpr (D.mem.mp hb)
  overlap := by
    intro v W T hb ht x hx y _ hyt h
    obtain ⟨a,rfl⟩ := (Z.valid.internal hb x hx).2
    obtain ⟨b,_,rfl⟩ := Z.principal ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hyt
    exact mem_image_of_mem _ (D.mem.mpr (((Z.read _ _ _).mp h).trans (D.mem.mp hc)))
  below := by
    intro v W hb z hz
    have hv := hb.1
    obtain ⟨a,ha,rfl⟩ := Z.principal hb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have sub : D.down b ⊆ D.down a :=
      fun _ h => D.mem.mpr ((D.mem.mp h).trans (D.mem.mp hb))
    refine ⟨hv,D.down b,
      ⟨⟨b,D.mem.mpr le_rfl⟩,sub.trans ha.2.1,D.span_down b⟩,?_⟩
    ext x
    rw [mem_filter]
    constructor
    · intro h
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (sub hc),(Z.read _ _ _).mpr (D.mem.mp hc)⟩
    · rintro ⟨h,k⟩
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (D.mem.mpr ((Z.read _ _ _).mp k))

variable {C : Chain F K V}

/-- Every construction starting with this path has the exact stage-zero
properties required for absorption. -/
def initial (e : C.stages 0 = Z.board) (f : C.path = Z.path) :
    Direct.Initial C Z.test p where
  i := Z.i
  points n x := by rw [e,f]; exact and_iff_right (Z.path_mem n)
  same n a := by
    rw [e,f]
    exact ite_eq_left (by rw [Z.level]; omega)
  block n a h := by
    rw [e,f]
    exact ⟨Z.path_mem n,D.down a,by rw [Z.level,Nat.add_sub_cancel]; exact h,rfl⟩
  below n a _ x hx := by
    rw [e,f]
    exact (Z.read _ _ _).mpr (D.mem.mp hx)


variable [LinearOrder I]

/-- After finite attachments the path realizes the given semilattice.
Each nonempty tuple has representatives in a common continuing block
on which its original tuple code can still be read. -/
theorem realizes {M : Board U V K} {d : Table U V I} {P : Branch F M d}
    (H : Direct C P) (e : C.stages 0 = Z.board) (f : C.path = Z.path)
    (t : P.test = Z.test) :
    ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
      ∀ m (x : Fin (m+1) → A), ∃ (n : ℕ) (B : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
        (∀ j, P.data.system.mem B (y j) ∧ P.time (y j).val = n ∧
          P.data.system.cls (y j) = g (x j)) ∧
        M.code (P.path n) m (fun j => P.name (y j).val) = Z.code m (Z.i ∘ x) := by
  let W := Z.initial e f
  let R : Direct.Initial C P.test p :=
    ⟨Z.i,W.points,W.same,W.block,by rw [t]; exact W.below⟩
  let E := H.seed R
  obtain ⟨g,ord,eq⟩ := H.decoded R
  refine ⟨g,ord,?_⟩
  intro m x
  let a := Finset.univ.sup' ⟨0,mem_univ _⟩ x
  have sub (j) : x j ∈ D.down a := D.mem.mpr (Finset.le_sup' x (mem_univ j))
  obtain ⟨n,hn⟩ := p.covers (D.down a)
  have hb : p.IsBlock n (D.down a) := ⟨⟨a,D.mem.mpr le_rfl⟩,hn,D.span_down a⟩
  refine ⟨n,E.piece hb,fun j => E.original n (x j),?_,?_⟩
  · intro j
    exact ⟨(E.member hb _).mpr ⟨x j,sub j,rfl⟩,rfl,eq n (x j)⟩
  · change M.code (P.path n) m (fun j => R.i (x j)) = _
    rw [H.path,H.codes (C.path n) m (fun j => R.i (x j))
      (fun j => (R.points n _).mpr ⟨x j,rfl⟩),e]
    rfl

/-- Combining the direct union and the initial copy gives the
realization assertion from just the hypotheses on successive stages
and cofinality of the level parameters. -/
theorem realization {d : ℕ → Table U V I} (H : Coherent C Z.test d)
    (e : C.stages 0 = Z.board) (f : C.path = Z.path)
    (inc : StrictMono F.t) (cof : ∀ b, ∃ n, ¬ F.t n ≤ b) :
    let P := H.branch inc cof
    ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
      ∀ m (x : Fin (m+1) → A), ∃ (n : ℕ) (B : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
        (∀ j, P.data.system.mem B (y j) ∧ P.time (y j).val = n ∧
          P.data.system.cls (y j) = g (x j)) ∧
        (Coherent.board C).code (P.path n) m (fun j => P.name (y j).val) = Z.code m (Z.i ∘ x) :=
  Z.realizes (H.direct inc cof) e f rfl

end Copy
end
end Transfer.Tree

#print axioms Transfer.Tree.Copy.valid
#print axioms Transfer.Tree.Copy.legal
#print axioms Transfer.Tree.Copy.geometry
#print axioms Transfer.Tree.Copy.initial

#print axioms Transfer.Tree.Copy.realizes

#print axioms Transfer.Tree.Copy.realization

