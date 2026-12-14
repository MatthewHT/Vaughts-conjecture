/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeAmalgam
import Transfer.Joint

/-!
# The path structure of a tree with deadlines

A cofinal sequence of chosen nodes gives the tagged representatives used
by Joint.Data. The order is read from the binary tuple code. The image
of a block is read from the corresponding edge rule. All closure and
order assumptions concern a single node.
-/

open Finset
open scoped Classical
namespace Transfer.Tree
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u}
  {F : Frame U I} {M : Board U V K} {d : Table U V I}

def pair (x y : V) (i : Fin 2) := if i = 0 then x else y

def Board.rel (M : Board U V K) (test : K 1 → Prop) (u : U) (x y : V) :=
  test (M.code u 1 (pair x y))

/-- Local join-semilattice laws and the fact that a strong closure
inside a block is itself a block or empty. -/
structure Geometry (M : Board U V K) (test : K 1 → Prop) : Prop where
  extensive : ∀ {v A}, M.In v A → A ⊆ M.close v A
  part : ∀ {v A B}, M.block v B → A ⊆ B → A.Nonempty → M.block v (M.close v A)
  refl : ∀ {v B}, M.block v B → ∀ x ∈ B, M.rel test v x x
  antisymm : ∀ {v B}, M.block v B → ∀ x ∈ B, ∀ y ∈ B,
    M.rel test v x y → M.rel test v y x → x = y
  trans : ∀ {v B}, M.block v B → ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
    M.rel test v x y → M.rel test v y z → M.rel test v x z
  join : ∀ {v B}, M.block v B → ∀ x ∈ B, ∀ y ∈ B,
    ∃ z ∈ B, M.rel test v x z ∧ M.rel test v y z ∧
      ∀ w ∈ B, M.rel test v x w → M.rel test v y w → M.rel test v z w
  greatest : ∀ {v B}, M.block v B → ∃ y ∈ B, ∀ x ∈ B, M.rel test v x y
  overlap : ∀ {v B C}, M.block v B → M.block v C →
    ∀ x ∈ B, ∀ y ∈ B, y ∈ C → M.rel test v x y → x ∈ C
  below : ∀ {v B}, M.block v B → ∀ z ∈ B,
    M.block v (B.filter fun x => M.rel test v x z)

variable [LinearOrder I]

structure Branch (F : Frame U I) (M : Board U V K) (d : Table U V I) where
  valid : M.Valid F
  legal : M.Legal F d
  test : K 1 → Prop
  geom : Geometry M test
  path : ℕ → U
  edgeNode : ∀ n, M.Edge F (path (n+1))
  parent : ∀ n, F.parent (path (n+1)) = path n
  increasing : StrictMono (fun n => F.t (F.level (path n)))
  cofinal : ∀ b, ∃ n, ¬ F.t (F.level (path n)) ≤ b

namespace Branch
variable (P : Branch F M d)

abbrev Rep := {x : ℕ × V // M.point (P.path x.1) x.2}
def time (x : P.Rep) := x.val.1
def name (x : P.Rep) := x.val.2
def At (T : Finset P.Rep) (n : ℕ) := ∀ x ∈ T, P.time x = n
def names (T : Finset P.Rep) := T.image P.name
def tag (n : ℕ) (T : Finset V) : Finset P.Rep :=
  (T.image (fun x => (n,x))).subtype (fun x => M.point (P.path x.1) x.2)

theorem sep {x y : P.Rep} (h : P.time x = P.time y) (e : P.name x = P.name y) : x = y :=
  Subtype.ext (Prod.ext h e)

theorem tag_mem {n T} {x : P.Rep} : x ∈ P.tag n T ↔ P.time x = n ∧ P.name x ∈ T := by
  rw [tag,Finset.mem_subtype,mem_image]
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨congrArg Prod.fst e.symm,by unfold name; rw [← e]; exact hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨P.name x,hy,Prod.ext hx.symm rfl⟩

theorem tag_names {n T} (ht : M.In (P.path n) T) : P.names (P.tag n T) = T := by
  ext y
  rw [names,mem_image]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact (P.tag_mem.mp hx).2,
    fun hy => ⟨⟨(n,y),ht _ hy⟩,P.tag_mem.mpr ⟨rfl,hy⟩,rfl⟩⟩

theorem has_name {T} {x : P.Rep} (hx : x ∈ T) : P.name x ∈ P.names T :=
  mem_image_of_mem _ hx

theorem exact_names {T n} (ht : P.At T n) {x : P.Rep} (h : P.time x = n)
    (hx : P.name x ∈ P.names T) : x ∈ T := by
  obtain ⟨y,hy,eq⟩ := mem_image.mp hx
  exact P.sep ((ht y hy).trans h.symm) eq ▸ hy

theorem inside {T n} (ht : P.At T n) : M.In (P.path n) (P.names T) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [← ht x hx]
  exact x.property

def block (T : Finset P.Rep) := ∃ n, P.At T n ∧ M.block (P.path n) (P.names T)

theorem tag_block {n T} (hb : M.block (P.path n) T) : P.block (P.tag n T) :=
  ⟨n,fun _ hx => (P.tag_mem.mp hx).1,by rw [P.tag_names (P.valid.internal hb)]; exact hb⟩

def edge (x : P.Rep) : Option P.Rep :=
  if h : ∃ y : P.Rep, P.time y = P.time x + 1 ∧
      M.edge (P.path (P.time x + 1)) (P.name x) = some (P.name y)
    then some h.choose else none

theorem edge_iff {x y n} (h : P.time x = n) : P.edge x = some y ↔
    P.time y = n + 1 ∧ M.edge (P.path (n+1)) (P.name x) = some (P.name y) := by
  subst n
  unfold edge
  split
  · rename_i ex
    constructor
    · intro e
      exact Option.some.inj e ▸ ex.choose_spec
    · rintro ⟨hy,e⟩
      exact congrArg some (P.sep (ex.choose_spec.1.trans hy.symm)
        (Option.some.inj (ex.choose_spec.2.symm.trans e)))
  · rename_i nex
    exact iff_of_false (by simp) (fun h => nex ⟨y,h⟩)

theorem parentIn {T n} (ht : P.At T n) : M.In (F.parent (P.path (n+1))) (P.names T) := by
  rw [P.parent]
  exact P.inside ht

theorem map {T n} (_ht : P.At T n) (hb : M.block (P.path n) (P.names T)) :
    M.Transports F (P.path (n+1)) (P.names T) :=
  P.valid.map (P.edgeNode n) (by rw [P.parent]; exact hb)

def stamp (T : Finset P.Rep) : ℕ := if h : ∃ n, P.At T n then h.choose else 0

theorem stamp_eq {T n} (h : P.At T n) (ne : T.Nonempty) : P.stamp T = n := by
  obtain ⟨x,hx⟩ := ne
  have hex : ∃ n, P.At T n := ⟨n,h⟩
  rw [stamp,dite_eq_left hex]
  exact (hex.choose_spec x hx).symm.trans (h x hx)

/-- On inputs of different levels, the interface only requires the
defined images to be retained. The actual iteration is homogeneous. -/
def advance (T : Finset P.Rep) :=
  if ∃ n, P.At T n then
    P.tag (P.stamp T+1) (M.plus (P.path (P.stamp T+1)) (P.names T))
  else out P.edge T

theorem out_empty (f : V → Option V) : out f ∅ = ∅ := by ext; simp

theorem adv_empty : P.advance ∅ = ∅ := by
  have e : P.names ∅ = ∅ := by simp [names]
  unfold advance
  split
  · rw [Board.plus,e,out_empty,P.valid.empty]
    ext
    simp [P.tag_mem]
  · ext; simp

theorem adv {T n} (h : P.At T n) :
    P.advance T = P.tag (n+1) (M.plus (P.path (n+1)) (P.names T)) := by
  by_cases ne : T.Nonempty
  · rw [advance,ite_eq_left (show ∃ i, P.At T i from ⟨n,h⟩),P.stamp_eq h ne]
  · have e : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    have z : P.names ∅ = ∅ := by simp [names]
    rw [e,P.adv_empty,Board.plus,z,out_empty,P.valid.empty]
    ext
    simp [P.tag_mem]

theorem names_adv {T n} (h : P.At T n) :
    P.names (P.advance T) = M.plus (P.path (n+1)) (P.names T) := by
  rw [P.adv h]
  exact P.tag_names (Board.In.plus P.valid (P.edgeNode n) (P.parentIn h))

theorem nextSet {T n} (h : P.At T n) : P.At (P.advance T) (n+1) := by
  rw [P.adv h]
  exact fun _ hx => (P.tag_mem.mp hx).1

theorem forward {T} {x y : P.Rep} (hx : x ∈ T) (e : P.edge x = some y) :
    y ∈ P.advance T := by
  by_cases h : ∃ n, P.At T n
  · obtain ⟨n,hn⟩ := h
    obtain ⟨hi,he⟩ := (P.edge_iff (hn x hx)).mp e
    rw [P.adv hn,P.tag_mem]
    exact ⟨hi,P.geom.extensive (Board.In.out P.valid (P.edgeNode n) (P.parentIn hn))
      (mem_out.mpr ⟨_,P.has_name hx,he⟩)⟩
  · rw [advance,ite_eq_right h]
    exact mem_out.mpr ⟨x,hx,e⟩

theorem resolved {T B} (hb : P.block B) (sub : T ⊆ B) :
    P.advance T = ∅ ∨ P.block (P.advance T) := by
  obtain ⟨n,hn,hb⟩ := hb
  have ht : P.At T n := fun x hx => hn x (sub hx)
  let f := M.edge (P.path (n+1))
  have hs : out f (P.names T) ⊆ out f (P.names B) := out_mono (Finset.image_subset_image sub)
  rw [P.adv ht]
  by_cases ne : (out f (P.names T)).Nonempty
  · have b := (P.map hn hb).target (ne.mono hs)
    exact Or.inr (P.tag_block (P.geom.part b hs ne))
  · have e : out f (P.names T) = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    left
    unfold Board.plus
    rw [e,P.valid.empty]
    ext
    simp [P.tag_mem]

theorem onto {B} (hb : P.block B) (y : P.Rep) (hy : y ∈ P.advance B) :
    ∃ x ∈ B, P.edge x = some y := by
  obtain ⟨n,hn,hb⟩ := hb
  rw [P.adv hn,P.tag_mem] at hy
  let A := out (M.edge (P.path (n+1))) (P.names B)
  have ne : A.Nonempty := by
    by_contra h
    have e : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hc := hy.2
    change P.name y ∈ M.close _ A at hc
    rw [e,P.valid.empty] at hc
    exact notMem_empty _ hc
  have sub := P.valid.inside ((P.map hn hb).target ne) (Finset.Subset.refl _)
  obtain ⟨z,hz,ez⟩ := mem_out.mp (sub hy.2)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨x,hx,(P.edge_iff (hn x hx)).mpr ⟨hy.1,ez⟩⟩

theorem injective {B} (hb : P.block B) (x : P.Rep) (hx : x ∈ B)
    (y : P.Rep) (hy : y ∈ B) (z : P.Rep) (ex : P.edge x = some z)
    (ey : P.edge y = some z) : x = y := by
  obtain ⟨n,hn,hb⟩ := hb
  exact P.sep ((hn x hx).trans (hn y hy).symm) ((P.map hn hb).inj
    _ (P.has_name hx) _ (P.has_name hy) (P.name z)
    ((P.edge_iff (hn x hx)).mp ex).2 ((P.edge_iff (hn y hy)).mp ey).2)

theorem pending {T n} (ht : P.At T n) (ne : T.Nonempty)
    (hp : ¬∃ B, P.block B ∧ T ⊆ B) : M.Pending (P.path n) (P.names T) := by
  refine ⟨P.inside ht,ne.image _,?_⟩
  rintro ⟨W,hw,hs⟩
  exact hp ⟨P.tag n W,P.tag_block hw,fun x hx => P.tag_mem.mpr ⟨ht x hx,hs (P.has_name hx)⟩⟩

def deadline (T : Finset P.Rep) := d (P.path (P.stamp T)) (P.names T)

theorem decreases {T n} (ht : P.At T n) (ne : T.Nonempty)
    (hp : ¬∃ B, P.block B ∧ T ⊆ B) (ne' : (P.advance T).Nonempty)
    (hp' : ¬∃ B, P.block B ∧ P.advance T ⊆ B) :
    P.deadline (P.advance T) ≤ P.deadline T := by
  have ha := P.nextSet ht
  have h := P.pending ht ne hp
  have h' := P.pending ha ne' hp'
  rw [P.names_adv ht] at h'
  rw [deadline,deadline,P.stamp_eq ht ne,P.stamp_eq ha ne',P.names_adv ht]
  rw [← P.parent n] at h ⊢
  exact P.legal.forward (P.edgeNode n) h h'

def cmp (_B : Finset P.Rep) (x y : P.Rep) := M.rel P.test (P.path (P.time x)) (P.name x) (P.name y)

theorem greatest (B : Finset P.Rep) (hb : P.block B) :
    ∃ y ∈ B, ∀ x ∈ B, P.cmp B x y := by
  obtain ⟨n,hn,hb⟩ := hb
  obtain ⟨z,hz,h⟩ := P.geom.greatest hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  refine ⟨y,hy,?_⟩
  intro x hx
  rw [cmp,hn x hx]
  exact h _ (P.has_name hx)

theorem preserve {B} (hb : P.block B) (x : P.Rep) (hx : x ∈ B)
    (y : P.Rep) (hy : y ∈ B) (x' y' : P.Rep)
    (ex : P.edge x = some x') (ey : P.edge y = some y') :
    P.cmp B x y ↔ P.cmp (P.advance B) x' y' := by
  obtain ⟨n,hn,hb⟩ := hb
  obtain ⟨t,e⟩ := (P.edge_iff (hn x hx)).mp ex
  have e' := ((P.edge_iff (hn y hy)).mp ey).2
  have code := (P.map hn hb).code 1 (pair (P.name x) (P.name y)) (pair (P.name x') (P.name y'))
    (fun i => by unfold pair; split; exact P.has_name hx; exact P.has_name hy)
    (fun i => by unfold pair; split; exact e; exact e')
  rw [P.parent] at code
  unfold cmp Board.rel
  rw [hn x hx,t,code]

theorem overlap {B C} (hb : P.block B) (hc : P.block C) (x : P.Rep) (hx : x ∈ B)
    (y : P.Rep) (hy : y ∈ B) (hy' : y ∈ C) (le : P.cmp B x y) : x ∈ C := by
  obtain ⟨n,hn,hb⟩ := hb
  obtain ⟨m,hm,hc⟩ := hc
  have eq := (hm y hy').symm.trans (hn y hy)
  subst m
  rw [cmp,hn x hx] at le
  exact P.exact_names hm (hn x hx)
    (P.geom.overlap hb hc _ (P.has_name hx) _ (P.has_name hy) (P.has_name hy') le)

/-- The quotient construction now uses the actual forward closures,
pulling the cofinality and all deadline bounds from the tree. -/
def data : Joint.Data I P.Rep where
  level := P.time
  t n := F.t (F.level (P.path n))
  increasing := P.increasing.monotone
  cofinal := P.cofinal
  edge := P.edge
  nextLevel := fun {_ _} e => ((P.edge_iff rfl).mp e).1
  block := P.block
  sameLevel := by
    rintro B ⟨n,h,_⟩ x hx y hy
    exact (h x hx).trans (h y hy).symm
  advance := P.advance
  empty := P.adv_empty
  nextSet := fun {_ _} h => P.nextSet h
  forward := P.forward
  resolved := P.resolved
  onto := P.onto
  inj := P.injective
  deadline := P.deadline
  above := by
    intro T n h ne hp
    rw [deadline,P.stamp_eq h ne]
    exact (P.legal.above (P.pending h ne hp)).le
  decrease := P.decreases
  le := P.cmp
  greatest := P.greatest
  preserve := P.preserve
  overlap := P.overlap

theorem orders : P.data.LocalOrders where
  refl := by
    rintro B ⟨n,hn,hb⟩ x hx
    change P.cmp B x x
    rw [cmp,hn x hx]
    exact P.geom.refl hb _ (P.has_name hx)
  antisymm := by
    rintro B ⟨n,hn,hb⟩ x hx y hy a b
    change P.cmp B x y at a
    change P.cmp B y x at b
    rw [cmp,hn x hx] at a
    rw [cmp,hn y hy] at b
    exact P.sep ((hn x hx).trans (hn y hy).symm)
      (P.geom.antisymm hb _ (P.has_name hx) _ (P.has_name hy) a b)
  trans := by
    rintro B ⟨n,hn,hb⟩ x hx y hy z hz a b
    change P.cmp B x y at a
    change P.cmp B y z at b
    change P.cmp B x z
    rw [cmp,hn x hx] at a ⊢
    rw [cmp,hn y hy] at b
    exact P.geom.trans hb _ (P.has_name hx) _ (P.has_name hy) _ (P.has_name hz) a b
  join := by
    rintro B ⟨n,hn,hb⟩ x hx y hy
    obtain ⟨a,ha,l,r,least⟩ := P.geom.join hb _ (P.has_name hx) _ (P.has_name hy)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    refine ⟨z,hz,?_,?_,?_⟩
    · change P.cmp B x z
      rw [cmp,hn x hx]
      exact l
    · change P.cmp B y z
      rw [cmp,hn y hy]
      exact r
    · intro w hw xw yw
      change P.cmp B x w at xw
      change P.cmp B y w at yw
      change P.cmp B z w
      rw [cmp,hn x hx] at xw
      rw [cmp,hn y hy] at yw
      rw [cmp,hn z hz]
      exact least _ (P.has_name hw) xw yw
  agree := by intros; assumption

theorem subblocks : P.data.Subblocks := by
  rintro B ⟨n,hn,hb⟩ z hz
  have part := P.geom.below hb _ (P.has_name hz)
  refine ⟨_,P.tag_block part,?_⟩
  intro x
  change x ∈ P.tag n _ ↔ x ∈ B ∧ P.cmp B x z
  rw [P.tag_mem,mem_filter]
  constructor
  · rintro ⟨h,mem,le⟩
    exact ⟨P.exact_names hn h mem,by rw [cmp,h]; exact le⟩
  · rintro ⟨h,le⟩
    rw [cmp,hn x h] at le
    exact ⟨hn x h,P.has_name h,le⟩

theorem decoded :
    ∃ s : SemilatticeSup P.data.system.Decoded,
      (∀ p q, s.le p q ↔ P.data.system.below p q) ∧
      ∀ p, {q | s.le q p}.Finite :=
  P.data.decoded P.orders

end Branch
end
end Transfer.Tree

#print axioms Transfer.Tree.Branch.data
#print axioms Transfer.Tree.Branch.subblocks
#print axioms Transfer.Tree.Branch.decoded

