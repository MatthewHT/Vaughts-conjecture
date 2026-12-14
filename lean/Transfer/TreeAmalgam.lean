/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Assign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Amalgamation of the maps and deadlines in Section 4

The vertex names on the two sides have already been identified on the
common part. A node is indexed by U and a representative in its fibre
by V. The two trees need only have finitely many common nodes. The
fibres and the sets of children of individual nodes may be infinite.

A closed nonempty part of a block is exactly a subblock. The order,
positions and decorations on a tuple in a block are encoded by its
tuple code. Codes on arguments outside a block play no role.
-/

open Finset
open scoped Classical
namespace Transfer.Tree
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u}

structure Frame (U I : Type) where
  level : U → ℕ
  parent : U → U
  step : ∀ v, 0 < level v → level v = level (parent v) + 1
  t : ℕ → I

structure Board (U V : Type) (K : ℕ → Type u) where
  node : U → Prop
  point : U → V → Prop
  block : U → Finset V → Prop
  close : U → Finset V → Finset V
  edge : U → V → Option V
  code : U → ∀ n, (Fin (n+1) → V) → K n

abbrev Table (U V I : Type) := U → Finset V → I

def live (f : V → Option V) (W : Finset V) : Finset V := W.filter (fun x => (f x).isSome)

def out (f : V → Option V) (W : Finset V) : Finset V :=
  W.biUnion fun x => (f x).elim ∅ (fun y => {y})

@[simp] theorem mem_out {f : V → Option V} {W : Finset V} {y : V} :
    y ∈ out f W ↔ ∃ x ∈ W, f x = some y := by
  rw [out,mem_biUnion]
  exact exists_congr fun x => and_congr_right fun _ => by cases f x <;> simp [eq_comm]

@[simp] theorem mem_live {f : V → Option V} {W : Finset V} {x : V} :
    x ∈ live f W ↔ x ∈ W ∧ ∃ y, f x = some y := by
  simp [live,Option.isSome_iff_exists]

theorem out_congr {f g : V → Option V} {W : Finset V}
    (h : ∀ x ∈ W, f x = g x) : out f W = out g W := by
  ext z
  simp only [mem_out]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,(h x hx).symm.trans e⟩,
    fun ⟨x,hx,e⟩ => ⟨x,hx,(h x hx).trans e⟩⟩

theorem out_mono {f : V → Option V} {A B : Finset V} (h : A ⊆ B) :
    out f A ⊆ out f B := by
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_out.mp hy
  exact mem_out.mpr ⟨x,h hx,e⟩

namespace Board
variable (M : Board U V K)

def Edge (F : Frame U I) (v : U) := M.node v ∧ 0 < F.level v
def In (v : U) (W : Finset V) := ∀ x ∈ W, M.point v x
def Pending (v : U) (W : Finset V) :=
  M.In v W ∧ W.Nonempty ∧ ¬∃ B, M.block v B ∧ W ⊆ B
def plus (v : U) (W : Finset V) := M.close v (out (M.edge v) W)

structure Transports (F : Frame U I) (v : U) (W : Finset V) : Prop where
  closed : (live (M.edge v) W).Nonempty → M.block (F.parent v) (live (M.edge v) W)
  target : (out (M.edge v) W).Nonempty → M.block v (out (M.edge v) W)
  inj : ∀ x ∈ W, ∀ y ∈ W, ∀ z, M.edge v x = some z → M.edge v y = some z → x = y
  code : ∀ n (x y : Fin (n+1) → V), (∀ j, x j ∈ W) → (∀ j, M.edge v (x j) = some (y j)) →
    M.code (F.parent v) n x = M.code v n y

/-- The finite-set and edge properties needed to combine the maps.
The additional predimension conditions are internal to each node. -/
structure Valid (F : Frame U I) : Prop where
  support : ∀ {v x}, M.point v x → M.node v
  parent : ∀ {v}, M.Edge F v → M.node (F.parent v)
  internal : ∀ {v W}, M.block v W → M.In v W
  nonempty : ∀ {v W}, M.block v W → W.Nonempty
  empty : ∀ v, M.close v ∅ = ∅
  inside : ∀ {v A B}, M.block v B → A ⊆ B → M.close v A ⊆ B
  closed : ∀ {v A}, M.In v A → M.In v (M.close v A)
  next : ∀ {v x y}, M.Edge F v → M.point (F.parent v) x → M.edge v x = some y → M.point v y
  map : ∀ {v W}, M.Edge F v → M.block (F.parent v) W → M.Transports F v W

variable [LinearOrder I]

structure Legal (F : Frame U I) (d : Table U V I) : Prop where
  above : ∀ {v T}, M.Pending v T → F.t (F.level v) < d v T
  mono : ∀ {v S T}, M.Pending v S → M.Pending v T → S ⊆ T → d v S ≤ d v T
  forward : ∀ {v T}, M.Edge F v → M.Pending (F.parent v) T → M.Pending v (M.plus v T) →
    d v (M.plus v T) ≤ d (F.parent v) T

end Board

variable {F : Frame U I} {S : Bool → Board U V K} {d : Bool → Table U V I}

structure Compatible (F : Frame U I) (S : Bool → Board U V K)
    (d : Bool → Table U V I) : Prop where
  finite : {v | (S true).node v ∧ (S false).node v}.Finite
  cut : ∀ a b v W, (S a).block v W → (W.filter ((S b).point v)).Nonempty →
    (S b).block v (W.filter ((S b).point v))
  maps : ∀ a b v x, (S a).Edge F v → (S b).Edge F v →
    (S a).point (F.parent v) x → (S b).point (F.parent v) x →
    (S a).edge v x = (S b).edge v x
  codes : ∀ a b v n (x : Fin (n+1) → V), (∀ j, (S a).point v (x j)) →
    (∀ j, (S b).point v (x j)) → (S a).code v n x = (S b).code v n x
  deadlines : ∀ a b v T, (S a).Pending v T → (S b).Pending v T → d a v T = d b v T

structure Merge (S : Bool → Board U V K) where
  close : U → Finset V → Finset V
  onSide : ∀ a v T, (S a).In v T → close v T = (S a).close v T
  onUnion : ∀ v T, (∀ x ∈ T, ∃ a, (S a).point v x) →
    ∀ x ∈ close v T, ∃ a, (S a).point v x

private def select {A : Type*} (P : Bool → Prop) (f : Bool → A) (fallback : A) : A :=
  if h : ∃ a, P a then f h.choose else fallback

private theorem select_eq {A : Type*} {P : Bool → Prop} {f : Bool → A} {fallback : A}
    {a : Bool} (h : P a) (agree : ∀ b, P b → f b = f a) :
    select P f fallback = f a := by
  unfold select
  split
  · rename_i he
    exact agree _ he.choose_spec
  · rename_i hn
    exact (hn ⟨a,h⟩).elim

namespace Merge
variable (F) (M : Merge S)

def board : Board U V K where
  node v := ∃ a, (S a).node v
  point v x := ∃ a, (S a).point v x
  block v W := ∃ a, (S a).block v W
  close := M.close
  edge v x := select (fun a => (S a).Edge F v ∧ (S a).point (F.parent v) x)
    (fun a => (S a).edge v x) none
  code v n x := select (fun a => ∀ j, (S a).point v (x j))
    (fun a => (S a).code v n x) ((S true).code v n x)

variable {F}
variable (g : Compatible F S d) (ok : ∀ a, (S a).Valid F)

theorem fallback (M : Merge S) (F : Frame U I) (v : U) (k : ℕ) (x : Fin (k+1) → V)
    (hn : ¬ ∃ a, ∀ i, (S a).point v (x i)) :
    (M.board F).code v k x = (S true).code v k x := by
  change select (fun a => ∀ j, (S a).point v (x j))
    (fun a => (S a).code v k x) ((S true).code v k x) = _
  unfold select
  rw [dite_eq_right hn]

include g in
theorem on_edge {a v x} (he : (S a).Edge F v) (hx : (S a).point (F.parent v) x) :
    (M.board F).edge v x = (S a).edge v x := by
  exact select_eq (P := fun b => (S b).Edge F v ∧ (S b).point (F.parent v) x)
    (f := fun b => (S b).edge v x) (a := a) ⟨he,hx⟩
    (fun b h => g.maps b a v x h.1 he h.2 hx)

include g in
theorem on_code {a v n} {x : Fin (n+1) → V} (hx : ∀ j, (S a).point v (x j)) :
    (M.board F).code v n x = (S a).code v n x := by
  exact select_eq (P := fun b => ∀ j, (S b).point v (x j))
    (f := fun b => (S b).code v n x) (a := a) hx (fun b h => g.codes b a v n x h hx)

theorem source {v x y} (h : (M.board F).edge v x = some y) :
    ∃ a, (S a).Edge F v ∧ (S a).point (F.parent v) x := by
  by_contra hn
  simp only [board,select,dite_eq_right hn,reduceCtorEq] at h

theorem one_side {v a} (only : ∀ b, (S b).Edge F v → b = a)
    {x y} (e : (M.board F).edge v x = some y) : (S a).point (F.parent v) x := by
  obtain ⟨b,hb,hx⟩ := M.source e
  exact only b hb ▸ hx

/-- Every block is transported entirely by the map of one side.
Choose its own side whenever that side contains the child. -/
theorem owner {v W} (he : (M.board F).Edge F v) (hw : (M.board F).block (F.parent v) W)
    (valid : ∀ b, (S b).Valid F) :
    ∃ a, (S a).Edge F v ∧ ∀ x ∈ W, ∀ y, (M.board F).edge v x = some y →
      (S a).point (F.parent v) x := by
  obtain ⟨a,ha⟩ := hw
  by_cases h : (S a).Edge F v
  · exact ⟨a,h,fun x hx _ _ => (valid a).internal ha x hx⟩
  obtain ⟨⟨b,hb⟩,hl⟩ := he
  have e : (S b).Edge F v := ⟨hb,hl⟩
  refine ⟨b,e,fun x _ y hxy => M.one_side ?_ hxy⟩
  intro c hc
  have ne : a ≠ b := by rintro rfl; exact h e
  have ne' : a ≠ c := by rintro rfl; exact h hc
  cases a <;> cases b <;> cases c <;> simp_all

include g in
theorem restrict_out {v a W} (he : (S a).Edge F v)
    (h : ∀ x ∈ W, ∀ y, (M.board F).edge v x = some y → (S a).point (F.parent v) x) :
    out ((M.board F).edge v) W = out ((S a).edge v) (W.filter ((S a).point (F.parent v))) := by
  ext y
  simp only [mem_out, mem_filter]
  constructor
  · rintro ⟨x,hx,e⟩
    have hp := h x hx y e
    exact ⟨x,⟨hx,hp⟩,(M.on_edge g he hp).symm.trans e⟩
  · rintro ⟨x,⟨hx,hp⟩,e⟩
    exact ⟨x,hx,(M.on_edge g he hp).trans e⟩

include g in
theorem restrict_live {v a W} (he : (S a).Edge F v)
    (h : ∀ x ∈ W, ∀ y, (M.board F).edge v x = some y → (S a).point (F.parent v) x) :
    live ((M.board F).edge v) W = live ((S a).edge v) (W.filter ((S a).point (F.parent v))) := by
  ext x
  simp only [mem_live, mem_filter]
  constructor
  · rintro ⟨hx,y,e⟩
    have hp := h x hx y e
    exact ⟨⟨hx,hp⟩,y,(M.on_edge g he hp).symm.trans e⟩
  · rintro ⟨⟨hx,hp⟩,y,e⟩
    exact ⟨hx,y,(M.on_edge g he hp).trans e⟩

include g ok

theorem transports {v W} (he : (M.board F).Edge F v)
    (hw : (M.board F).block (F.parent v) W) : (M.board F).Transports F v W := by
  obtain ⟨a,ha,h⟩ := M.owner he hw ok
  obtain ⟨b,hb⟩ := hw
  let R := W.filter ((S a).point (F.parent v))
  have old (hne : R.Nonempty) := (ok a).map ha (g.cut b a _ _ hb hne)
  have inR (x y) (hx : x ∈ W) (e : (M.board F).edge v x = some y) : x ∈ R :=
    mem_filter.mpr ⟨hx,h x hx y e⟩
  have olde (x y) (hx : x ∈ W) (e : (M.board F).edge v x = some y) :
      (S a).edge v x = some y := (M.on_edge g ha (h x hx y e)).symm.trans e
  constructor
  · rw [M.restrict_live g ha h]
    intro hn
    obtain ⟨x,hx⟩ := hn
    exact ⟨a,(old ⟨x,(mem_live.mp hx).1⟩).closed ⟨x,hx⟩⟩
  · rw [M.restrict_out g ha h]
    intro hn
    have ne : R.Nonempty := by
      obtain ⟨y,hy⟩ := hn
      obtain ⟨x,hx,_⟩ := mem_out.mp hy
      exact ⟨x,hx⟩
    exact ⟨a,(old ne).target hn⟩
  · intro x hx y hy z ex ey
    have xt := inR x z hx ex
    exact (old ⟨x,xt⟩).inj x xt y (inR y z hy ey) z (olde x z hx ex) (olde y z hy ey)
  · intro n x y hx heq
    have xt (j) := inR (x j) (y j) (hx j) (heq j)
    have step (j) := olde (x j) (y j) (hx j) (heq j)
    have src (j) := h (x j) (hx j) (y j) (heq j)
    have tgt (j) := (ok a).next ha (src j) (step j)
    rw [M.on_code g src,M.on_code g tgt]
    exact (old ⟨x 0,xt 0⟩).code n x y xt step

theorem valid : (M.board F).Valid F where
  support := by
    rintro v x ⟨a,h⟩
    exact ⟨a,(ok a).support h⟩
  parent := by
    rintro v ⟨⟨a,h⟩,hl⟩
    exact ⟨a,(ok a).parent ⟨h,hl⟩⟩
  internal := by
    rintro v W ⟨a,h⟩ x hx
    exact ⟨a,(ok a).internal h x hx⟩
  nonempty := by
    rintro v W ⟨a,h⟩
    exact (ok a).nonempty h
  empty := fun v => (M.onSide true v ∅ (by simp [Board.In])).trans ((ok true).empty v)
  inside := by
    rintro v A B ⟨a,h⟩ hs
    change M.close v A ⊆ B
    rw [M.onSide a v A (fun x hx => (ok a).internal h x (hs hx))]
    exact (ok a).inside h hs
  closed := fun {_ _} h => M.onUnion _ _ h
  next := by
    intro v x y _ _ e
    obtain ⟨a,he,hx⟩ := M.source e
    exact ⟨a,(ok a).next he hx ((M.on_edge g he hx).symm.trans e)⟩
  map := fun {_ _} he hw => M.transports g ok he hw

omit ok in
theorem pending_iff {a v T} (inside : (S a).In v T) :
    (M.board F).Pending v T ↔ (S a).Pending v T := by
  constructor
  · rintro ⟨_,hne,h⟩
    exact ⟨inside,hne,fun ⟨W,hw,hs⟩ => h ⟨W,⟨a,hw⟩,hs⟩⟩
  · rintro ⟨_,hne,h⟩
    refine ⟨fun x hx => ⟨a,inside x hx⟩,hne,?_⟩
    rintro ⟨W,⟨b,hb⟩,hs⟩
    have sub : T ⊆ W.filter ((S a).point v) :=
      fun x hx => mem_filter.mpr ⟨hs hx,inside _ hx⟩
    exact h ⟨_,g.cut b a v W hb (hne.mono sub),sub⟩

theorem plus_side {v a W} (he : (S a).Edge F v) (hw : (S a).In (F.parent v) W) :
    (M.board F).plus v W = (S a).plus v W := by
  have hs : (S a).In v (out ((S a).edge v) W) := by
    intro y hy
    obtain ⟨x,hx,ex⟩ := mem_out.mp hy
    exact (ok a).next he (hw x hx) ex
  unfold Board.plus
  rw [out_congr (fun x hx => M.on_edge g he (hw x hx))]
  exact M.onSide a _ _ hs

end Merge

namespace Board
theorem In.out {B : Board U V K} (h : B.Valid F) {v W} (he : B.Edge F v)
    (hw : B.In (F.parent v) W) : B.In v (Tree.out (B.edge v) W) := by
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_out.mp hy
  exact h.next he (hw x hx) e

theorem In.plus {B : Board U V K} (h : B.Valid F) {v W} (he : B.Edge F v)
    (hw : B.In (F.parent v) W) : B.In v (B.plus v W) :=
  h.closed (In.out h he hw)

/-- The trace cannot be resolved if its image closure is pending.
This is the finite-set version of the one-sided bound in Deadlines. -/
theorem pending_trace {B : Board U V K} (h : B.Valid F) {v W} (he : B.Edge F v)
    (hw : B.In (F.parent v) W) (hp : B.Pending v (B.plus v W)) :
    B.Pending (F.parent v) W := by
  have hn : (Tree.out (B.edge v) W).Nonempty := by
    by_contra e
    have z := Finset.not_nonempty_iff_eq_empty.mp e
    have hne := hp.2.1
    rw [Board.plus,z,h.empty] at hne
    simp at hne
  refine ⟨hw,?_,?_⟩
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨x,hx,_⟩ := mem_out.mp hy
    exact ⟨x,hx⟩
  · rintro ⟨B',hb,hs⟩
    have sub := out_mono (f := B.edge v) hs
    have image := (h.map he hb).target (hn.mono sub)
    exact hp.2.2 ⟨_,image,h.inside image sub⟩
end Board

namespace Merge
variable (M : Merge S) (F) (g : Compatible F S d) (ok : ∀ a, (S a).Valid F)

/-- Every pending set, including those that already have a deadline,
is a vertex of the dependency relation. -/
abbrev Job := {p : U × Finset V // (M.board F).Pending p.1 p.2}

def prior (j k : M.Job F) :=
  (k.val.1 = j.val.1 ∧ k.val.2 ⊂ j.val.2) ∨
  ((∀ a, (S a).Edge F k.val.1) ∧ j.val.1 = F.parent k.val.1 ∧
    k.val.2 = (M.board F).plus k.val.1 j.val.2)

def old (d : Bool → Table U V I) (j : M.Job F) : Option I :=
  if h : ∃ a, (S a).In j.val.1 j.val.2 then some (d h.choose j.val.1 j.val.2) else none

variable {F}

include g in
theorem finite_prev (j : M.Job F) : {k | M.prior F j k}.Finite := by
  have subsets := (j.val.2.powerset.finite_toSet).image (Prod.mk j.val.1)
  have images := g.finite.image (fun v => (v,(M.board F).plus v j.val.2))
  apply ((subsets.union images).preimage
    (f := fun k : M.Job F => k.val) (fun _ _ _ _ h => Subtype.ext h)).subset
  intro k hk
  rcases hk with ⟨eq,ss⟩ | ⟨he,_,eq⟩
  · exact Or.inl ⟨k.val.2,mem_powerset.mpr ss.1,Prod.ext eq.symm rfl⟩
  · exact Or.inr ⟨k.val.1,⟨(he true).1,(he false).1⟩,Prod.ext rfl eq.symm⟩

def prev (j : M.Job F) := (M.finite_prev g j).toFinset.toList

@[simp] theorem mem_prev {j k : M.Job F} : k ∈ M.prev g j ↔ M.prior F j k := by
  rw [prev,mem_toList,Set.Finite.mem_toFinset]
  rfl

def height (g : Compatible F S d) : ℕ := g.finite.toFinset.sup F.level

include g in
theorem decreasing (j k : M.Job F) (h : M.prior F j k) :
    height g - F.level k.val.1 < height g - F.level j.val.1 ∨
    (height g - F.level k.val.1 = height g - F.level j.val.1 ∧
      k.val.2.card < j.val.2.card) := by
  rcases h with ⟨eq,ss⟩|⟨he,eq,_⟩
  · exact Or.inr ⟨by rw [eq],card_lt_card ss⟩
  · have b : F.level k.val.1 ≤ height g :=
      Finset.le_sup (f := F.level) (g.finite.mem_toFinset.mpr ⟨(he true).1,(he false).1⟩)
    have inc := F.step k.val.1 (he true).2
    rw [eq]
    exact Or.inl (by omega)

include g in
theorem old_eq {j : M.Job F} {a} (h : (S a).In j.val.1 j.val.2) :
    M.old F d j = some (d a j.val.1 j.val.2) := by
  have ex : ∃ b, (S b).In j.val.1 j.val.2 := ⟨a,h⟩
  rw [old,dite_eq_left ex]
  exact congrArg some (g.deadlines _ _ _ _
    ((M.pending_iff g ex.choose_spec).mp j.property) ((M.pending_iff g h).mp j.property))

include g in
theorem from_old {j : M.Job F} {w} (h : M.old F d j = some w) :
    ∃ a, (S a).Pending j.val.1 j.val.2 ∧ d a j.val.1 j.val.2 = w := by
  unfold old at h
  split at h
  · rename_i ex
    exact ⟨_,(M.pending_iff g ex.choose_spec).mp j.property,Option.some.inj h⟩
  · contradiction

variable [LinearOrder I] (legal : ∀ a, (S a).Legal F (d a))
include g ok legal

/-- On any old deadline all the required inequalities hold already.
For a common child, closure of an old source is unchanged. -/
theorem kept {j k : M.Job F} {w} (hj : M.old F d j = some w) (hk : M.prior F j k) :
    ∃ z, M.old F d k = some z ∧ z ≤ w := by
  obtain ⟨a,pa,rfl⟩ := M.from_old g hj
  rcases hk with ⟨eq,ss⟩|⟨he,eq,kl⟩
  · have inside : (S a).In k.val.1 k.val.2 := by
      rw [eq]
      exact fun x hx => pa.1 x (ss.1 hx)
    have hp := (M.pending_iff g inside).mp k.property
    refine ⟨_,M.old_eq g inside,?_⟩
    rw [eq] at hp ⊢
    exact (legal a).mono hp pa ss.1
  · rw [eq] at pa
    rw [M.plus_side g ok (he a) pa.1] at kl
    have inside : (S a).In k.val.1 k.val.2 := by
      rw [kl]
      exact Board.In.plus (ok a) (he a) pa.1
    have hp := (M.pending_iff g inside).mp k.property
    refine ⟨_,M.old_eq g inside,?_⟩
    rw [kl] at hp ⊢
    rw [eq]
    exact (legal a).forward (he a) pa hp

def schedule (g : Compatible F S d) (ok : ∀ a, (S a).Valid F)
    (legal : ∀ a, (S a).Legal F (d a)) :
    Audit.Deadlines.Schedule (M.Job F) I where
  depthLeft j := height g - F.level j.val.1
  size j := j.val.2.card
  constant j := F.t (F.level j.val.1)
  old := M.old F d
  prev := M.prev g
  earlier j k hk := M.decreasing g j k ((M.mem_prev g).mp hk)
  threshold j w hj := by
    obtain ⟨a,pa,rfl⟩ := M.from_old g hj
    exact (legal a).above pa
  kept _ _ hj _ hk := M.kept g ok legal hj ((M.mem_prev g).mp hk)

/-- All common child bounds have been included in the schedule.
On a one-sided edge we take the trace of T on the side containing
the edge. Its old deadline bounds the image and is in turn bounded
by the assigned value for T. The number of such edges does not enter. -/
theorem assignment (up : ∀ t : I, ∃ s, t < s) :
    ∃ f : Table U V I, (M.board F).Legal F f ∧
      ∀ a v T, (S a).Pending v T → f v T = d a v T := by
  obtain ⟨w,hw,above,lower⟩ := (M.schedule g ok legal).exists_assignment up
  let f : Table U V I := fun v T =>
    if h : (M.board F).Pending v T then w ⟨(v,T),h⟩ else F.t (F.level v)
  have at_job (j : M.Job F) : f j.val.1 j.val.2 = w j := by
    simp only [f,dite_eq_left j.property]
  have bounds (j k : M.Job F) (h : M.prior F j k) : f k.val.1 k.val.2 ≤ f j.val.1 j.val.2 := by
    rw [at_job,at_job]
    exact lower j k ((M.mem_prev g).mpr h)
  have keep (a v T) (h : (S a).Pending v T) : f v T = d a v T := by
    let j : M.Job F := ⟨(v,T),(M.pending_iff g h.1).mpr h⟩
    exact (at_job j).trans (hw j _ (M.old_eq g h.1))
  have mono : ∀ {v A T}, (M.board F).Pending v A → (M.board F).Pending v T → A ⊆ T →
      f v A ≤ f v T := by
    intro v A T ha ht hs
    by_cases e : A = T
    · exact le_of_eq (congrArg (f v) e)
    · exact bounds ⟨(v,T),ht⟩ ⟨(v,A),ha⟩
        (.inl ⟨rfl,Finset.ssubset_iff_subset_ne.mpr ⟨hs,e⟩⟩)
  refine ⟨f,⟨?_,@mono,?_⟩,keep⟩
  · intro v T h
    let j : M.Job F := ⟨(v,T),h⟩
    exact lt_of_lt_of_eq (above j) (at_job j).symm
  · intro v T he ht hp
    by_cases shared : ∀ a, (S a).Edge F v
    · exact bounds ⟨(F.parent v,T),ht⟩ ⟨(v,_),hp⟩ (.inr ⟨shared,rfl,rfl⟩)
    obtain ⟨⟨a,ha⟩,lev⟩ := he
    have active : (S a).Edge F v := ⟨ha,lev⟩
    have only : ∀ b, (S b).Edge F v → b = a := by
      intro b hb
      by_contra ne
      apply shared
      intro c
      by_cases h : c = a
      · exact h.symm ▸ active
      · have eq : c = b := by cases a <;> cases b <;> cases c <;> simp_all
        exact eq.symm ▸ hb
    let A := T.filter ((S a).point (F.parent v))
    have inside : (S a).In (F.parent v) A := fun _ hx => (mem_filter.mp hx).2
    have eq : (M.board F).plus v T = (S a).plus v A := by
      unfold Board.plus
      rw [M.restrict_out g active (W := T) (fun _ _ _ e => M.one_side only e)]
      exact M.onSide a v _ (Board.In.out (ok a) active inside)
    rw [eq] at hp ⊢
    have hp' := (M.pending_iff g (Board.In.plus (ok a) active inside)).mp hp
    have trace := Board.pending_trace (ok a) active inside hp'
    exact calc
      _ = d a v ((S a).plus v A) := keep a _ _ hp'
      _ ≤ d a (F.parent v) A := (legal a).forward active trace hp'
      _ = f (F.parent v) A := (keep a _ _ trace).symm
      _ ≤ _ := mono ((M.pending_iff g inside).mpr trace) ht (filter_subset _ _)

end Merge

end
end Transfer.Tree

#print axioms Transfer.Tree.Merge.valid
#print axioms Transfer.Tree.Merge.assignment

