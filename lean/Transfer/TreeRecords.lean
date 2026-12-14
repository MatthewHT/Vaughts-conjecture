/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeFresh

/-!
# From one finite copy at a time to compatible finite requests

A witness for a possible inclusion comes with a common set of names.
Pulling both finite copies back along the same maps gives equality of
the induced tables, including strong closures. We derive the strong
inclusion and hence availability without assuming an extension result
for a pair of diagrams.
-/

namespace Transfer.Tree
open Concrete FO Predimension.Amalgam Configuration
open scoped Classical
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {test : K 1 → Prop}

structure LocalTables (U V I : Type) (K : ℕ → Type u) where
  count : U → Finset V → ℕ
  closure : U → Finset V → Finset V
  block : U → Finset V → Prop
  code : U → ∀ n, (Fin (n+1) → V) → K n
  edge : U → V → Option V
  deadline : U → Finset V → I

namespace LocalTables

/-- These equalities are demanded only on the assigned names, so no
global model structure on the table is needed. -/
structure Agrees (M : LocalTables U V I K) (X : Configuration F N J test) : Prop where
  count : ∀ v W, X.board.In v W →
    (X.num.D v).d (W.subtype (X.board.point v)) = M.count v W
  closure : ∀ v W, X.board.In v W → X.board.close v W = M.closure v W
  block : ∀ v W, X.board.In v W → (X.board.block v W ↔ M.block v W)
  code : ∀ v n (x : Fin (n+1) → V), (∀ i, X.board.point v (x i)) →
    X.board.code v n x = M.code v n x
  edge : ∀ v x, X.board.Edge F v → X.board.point (F.parent v) x → X.board.edge v x = M.edge v x
  deadline : ∀ v W, X.board.Pending v W → X.d v W = M.deadline v W

theorem Agrees.sub {M : LocalTables U V I K} {X Y : Configuration F N J test}
    (x : M.Agrees X) (y : M.Agrees Y) (h : ∀ w, X.uses w → Y.uses w) : X.Sub Y := by
  have nodes (v) : X.board.node v → Y.board.node v := h (.inl v)
  have points (v z) : X.board.point v z → Y.board.point v z := h (.inr (v,z))
  have inside {v W} (a : X.board.In v W) : Y.board.In v W :=
    fun z hz => points _ _ (a z hz)
  have edge {v} (a : X.board.Edge F v) : Y.board.Edge F v := ⟨nodes _ a.1,a.2⟩
  have closure (v W) (a : X.board.In v W) : Y.board.close v W = X.board.close v W :=
    (y.closure _ _ (inside a)).trans (x.closure _ _ a).symm
  have blocks (v W) (a : X.board.In v W) : Y.board.block v W ↔ X.board.block v W :=
    (y.block _ _ (inside a)).trans (x.block _ _ a).symm
  have maps (v z) (e : X.board.Edge F v) (a : X.board.point (F.parent v) z) :
      Y.board.edge v z = X.board.edge v z :=
    (y.edge _ _ (edge e) (points _ _ a)).trans (x.edge _ _ e a).symm
  have pending (v W) (a : X.board.In v W) : Y.board.Pending v W ↔ X.board.Pending v W := by
    constructor
    · rintro ⟨_,ne,k⟩
      refine ⟨a,ne,?_⟩
      rintro ⟨B,hb,s⟩
      exact k ⟨B,(blocks _ _ (X.valid.internal hb)).mpr hb,s⟩
    · rintro ⟨_,ne,k⟩
      refine ⟨inside a,ne,?_⟩
      rintro ⟨B,hb,s⟩
      have c := Y.geom.part hb s ne
      rw [closure _ _ a] at c
      exact k ⟨_,(blocks _ _ (X.valid.closed a)).mp c,X.geom.extensive a⟩
  refine ⟨nodes,points,?_,blocks,closure,?_,maps,?_,pending,?_⟩
  · intro v
    refine Extension.of_closure (points v) ?_ ?_
    · intro W a
      exact (y.count _ _ (inside a)).trans (x.count _ _ a).symm
    · intro W a
      exact ((Y.num.closure v W (inside a)).symm.trans (closure v W a)).trans
        (X.num.closure v W a)
  · intro v n z a
    exact (y.code _ _ _ (fun i => points _ _ (a i))).trans (x.code _ _ _ a).symm
  · intro v W e a
    have eq : out (Y.board.edge v) W = out (X.board.edge v) W :=
      out_congr (fun z hz => maps _ _ e (a z hz))
    rw [Board.plus,eq,Board.plus,closure _ _ (Board.In.out X.valid e a)]
  · intro v W a
    exact (y.deadline _ _ ((pending _ _ a.1).mpr a)).trans (x.deadline _ _ a).symm


theorem Agrees.restrict {M : LocalTables U V I K} {X Y : Configuration F N J test}
    (y : M.Agrees Y) (h : X.Sub Y) : M.Agrees X := by
  have inside {v W} (a : X.board.In v W) : Y.board.In v W :=
    fun z hz => h.points _ _ (a z hz)
  refine ⟨fun v W a => ((h.numeric v).table W a).symm.trans (y.count v W (inside a)),
    fun v W a => (h.closure v W a).symm.trans (y.closure v W (inside a)),
    fun v W a => (h.blocks v W a).symm.trans (y.block v W (inside a)),
    fun v n x a => (h.codes v n x a).symm.trans (y.code v n x (fun i => h.points _ _ (a i))),
    fun v x e a => (h.transport v x e a).symm.trans
      (y.edge v x ⟨h.nodes _ e.1,e.2⟩ (h.points _ _ a)),
    fun v W a => (h.deadlines v W a).symm.trans
      (y.deadline v W ((h.pending _ _ a.1).mpr a))⟩

end LocalTables

namespace Registry
variable {B : Registry F N J test} {L : Menu}

/-- Pull both a diagram and the finite copy witnessing its validity
back along arbitrary assignments of coordinates. Agreement is demanded
on the concrete entries of one finite copy only. -/
structure Uniform (B : Registry F N J test) (L : Menu) where
  address : ∀ D t x R, B.code D t x = some R → Placed F D x
  order : ∀ D t x R, B.code D t x = some R → B.order D t
  names : ∀ D t x R, B.code D t x = some R → ∀ w, R.uses w ↔ ∃ i, x i = w
  tables : Model → (ℕ → I) → (ℕ → Name U V) → (Name U V → ℕ) → LocalTables U V I K
  represents : ∀ M, signature.Typed M → L.LocalTheory M → ∀ D : Description, ∀ t x,
    D.Copy L M t x → ∀ (u : ℕ → I) (f : ℕ → Name U V) (g : Name U V → ℕ),
      B.order D (u ∘ t) → Placed F D (f ∘ x) → (∀ i, g (f (x i)) = x i) →
        ∃ R, B.code D (u ∘ t) (f ∘ x) = some R ∧ (tables M u f g).Agrees R

private theorem align {E A B : Type} [Nonempty B] {x : E → A} (hx : Function.Injective x)
    (y : E → B) : ∃ f : A → B, f ∘ x = y := by
  let f := fun a => if h : ∃ i, x i = a then y h.choose else Classical.arbitrary B
  refine ⟨f,funext (fun i => ?_)⟩
  change f (x i) = y i
  unfold f
  split
  next h => exact congrArg y (hx h.choose_spec)
  next h => exact (h ⟨i,rfl⟩).elim

namespace Uniform
variable (c : Uniform B L)
include c

theorem finite_tables : B.Tables L := by
  refine ⟨c.address,c.names,?_⟩
  intro r possible t ht x R br y good same
  obtain ⟨M,s,z,ty,loc,Q,P⟩ := possible
  have ht' := c.order _ _ _ _ br
  have hx := c.address _ _ _ _ br
  have _ : Nonempty I := ⟨F.t 0⟩
  obtain ⟨a,_⟩ := Q.1.1
  have _ : Nonempty (Name U V) := ⟨y (.inl a)⟩
  obtain ⟨u,rfl⟩ := align Q.2.1.1 t
  obtain ⟨f,rfl⟩ := align Q.2.2.1.1 y
  obtain ⟨g,hg⟩ := align good.injective z
  have inv (i) : g (f (z i)) = z i := congrFun hg i
  obtain ⟨T,bt,recT⟩ := c.represents M ty loc _ _ _ Q u f g ht good inv
  have old : f ∘ (z ∘ r.slots) = x := funext same
  obtain ⟨A,ba,recA⟩ := c.represents M ty loc _ _ _ P u f g ht'
    (by rw [old]; exact hx) (fun i => inv (r.slots i))
  rw [old] at ba
  have eq : A = R := Option.some.inj (ba.symm.trans br)
  subst A
  refine ⟨T,bt,recA.sub recT ?_⟩
  intro w h
  obtain ⟨i,rfl⟩ := (c.names _ _ _ _ br _).mp h
  exact (c.names _ _ _ _ bt _).mpr ⟨r.slots i,same i⟩

theorem supply {Z : Configuration F N J test} (h : Room Z)
    (q : B.Index L) : (B.job L q).Supply Z :=
  B.supply L (B.available L c.finite_tables h) q


variable {Y : Configuration F N J test} {M : Model}

/-- A fixed interpretation of the slots and values of the one-sorted
structure. Only the tree and the raw tables are compared. -/
structure Coordinates (c : Uniform B L) (Y : Configuration F N J test) (M : Model) where
  value : ℕ → I
  slot : ℕ → Name U V
  number : Name U V → ℕ
  order : ∀ D : Description, ∀ t, D.Parameters M t → B.order D (value ∘ t)
  node : ∀ n x, mem M (.node n) x → kind F (slot x) = .node n ∧
    Y.uses (slot x) ∧ number (slot x) = x
  point : ∀ n x, mem M (.rep n) x → kind F (slot x) = .rep n ∧
    Y.uses (slot x) ∧ number (slot x) = x
  parent : ∀ n x y, Concrete.parent M n x y → parentName F (slot x) = slot y
  owner : ∀ n x y, Concrete.owner M n x y → parentName F (slot x) = slot y
  vertex : ∀ v, Y.board.node v → mem M (.node (F.level v)) (number (.inl v))
  representative : ∀ v x, Y.board.point v x →
    mem M (.rep (F.level v - 1)) (number (.inr (v,x)))
  injective : ∀ i j, mem M .value i → mem M .value j → value i = value j → i = j
  inverse : ∀ w, Y.uses w → slot (number w) = w
  agrees : (c.tables M value slot number).Agrees Y

/-- The converse over a single copied fragment. The ambient model
need not have the extension property. -/
def Reflects (c : Uniform B L) : Prop :=
  ∀ M, signature.Typed M → L.LocalTheory M →
    ∀ (Y : Configuration F N J test) (d : c.Coordinates Y M), ∀ D : Description, ∀ t, D.Parameters M t → ∀ y R,
      B.code D (d.value ∘ t) y = some R → (∀ w, R.uses w → Y.uses w) →
      (c.tables M d.value d.slot d.number).Agrees R →
      D.Formed ∧ D.Images M (d.number ∘ y) ∧ D.ClosedFibres L M (d.number ∘ y) ∧
        D.Tables L M t (d.number ∘ y)

namespace Coordinates
variable {c} (d : c.Coordinates Y M) (ty : signature.Typed M)

include ty
theorem slot_of_copy {D : Description} {t x} (h : D.Copy L M t x) (i) :
    kind F (d.slot (x i)) = D.role i ∧ Y.uses (d.slot (x i)) ∧
      d.number (d.slot (x i)) = x i := by
  cases i with
  | inl i => exact d.node _ _ (h.role ty (.inl i))
  | inr j => exact d.point _ _ (h.role ty (.inr j))

theorem placed {D : Description} {t x} (h : D.Copy L M t x) :
    Placed F D (d.slot ∘ x) := by
  refine ⟨?_,fun i => (d.slot_of_copy ty h i).1,?_⟩
  · intro a b eq
    exact h.2.2.1.1 ((d.slot_of_copy ty h a).2.2.symm.trans
      ((congrArg d.number eq).trans (d.slot_of_copy ty h b).2.2))
  · intro i hi
    cases i with
    | inl i => exact d.parent _ _ _ (h.link _ hi)
    | inr j => exact d.owner _ _ _ (h.link _ hi)

omit ty in
theorem typed {w} (hw : Y.uses w) : mem M (kind F w) (d.number w) := by
  rcases w with v | ⟨v,x⟩
  · exact d.vertex _ hw
  · exact d.representative _ _ hw

/-- Incidence in the tree already follows from the placement.
Uniqueness of the names lets us use existence of parents and owners
in the elementary skeleton to read the required graph values. -/
theorem tree (sk : Skeleton M) {D : Description} {y : D.Slots → Name U V}
    (p : Placed F D y) (hy : ∀ i, Y.uses (y i)) :
    D.Tree M (d.number ∘ y) := by
  have kindY (i) : mem M (D.role i) (d.number (y i)) := by
    rw [← p.typed i]
    exact d.typed (hy i)
  have unique (i) (n w) (hw : mem M (.node n) w) (hi : 0 < D.rank i)
      (h : parentName F (d.slot (d.number (y i))) = d.slot w) :
      w = d.number (y (D.back i)) := by
    rw [d.inverse _ (hy i),p.links i hi] at h
    exact (d.node n w hw).2.2.symm.trans (congrArg d.number h.symm)
  refine ⟨?_,fun i => kindY (.inl i),?_,?_⟩
  · intro i j e
    exact p.injective ((d.inverse _ (hy i)).symm.trans
      ((congrArg d.slot e).trans (d.inverse _ (hy j))))
  · intro i pos
    have h := kindY (.inl i)
    change mem M (.node (D.level i)) _ at h
    have k : mem M (.node (D.level i - 1 + 1)) (d.number (y (.inl i))) := by
      rw [Nat.sub_add_cancel pos]
      exact h
    obtain ⟨w,hw⟩ := (sk.2.2 (D.level i - 1)).2.1 _ k
    have tag : mem M (.node (D.level i - 1)) w :=
      ty.support (n := 2) ⟨.parent (D.level i - 1),rfl⟩ ![d.number (y (.inl i)),w] hw 1
    have eq := unique (.inl i) _ w tag (by change 0 < 2 * D.level i; omega)
      (d.parent _ _ _ hw)
    rw [eq] at hw
    exact hw
  · intro i
    let n := D.level (D.over i) - 1
    obtain ⟨w,hw⟩ := (sk.2.2 n).2.2.2.2.1 _ (kindY (.inr i))
    have tag : mem M (.node (n+1)) w :=
      ty.support (n := 2) ⟨.owner n,rfl⟩ ![d.number (y (.inr i)),w] hw 1
    have eq := unique (.inr i) _ w tag (by change 0 < 2 * (n + 1) + 1; omega)
      (d.owner _ _ _ hw)
    rw [eq] at hw
    exact hw

def reading (d : c.Coordinates Y M) (ty : signature.Typed M) (loc : L.LocalTheory M)
    (reflect : c.Reflects) : B.Reading L Y M where
  value := d.value
  slot := d.slot
  parameters := d.order
  into D t x h := by
    obtain ⟨R,hr,r⟩ := c.represents _ ty loc D t x h d.value d.slot d.number
      (d.order _ _ h.2.1) (d.placed ty h) (fun i => (d.slot_of_copy ty h i).2.2)
    refine ⟨R,hr,r.sub d.agrees ?_⟩
    intro w used
    obtain ⟨i,rfl⟩ := (c.names _ _ _ _ hr _).mp used
    exact (d.slot_of_copy ty h i).2.1
  out D t ht y R hr sub := by
    have eq (i) : d.slot (d.number (y i)) = y i :=
      d.inverse _ (sub_uses sub _ ((c.names _ _ _ _ hr _).mpr ⟨i,rfl⟩))
    obtain ⟨formed,table⟩ := reflect _ ty loc Y d D t ht _ _ hr (sub_uses sub) (d.agrees.restrict sub)
    have tree := d.tree ty loc.1 (c.address _ _ _ _ hr) (fun i =>
      sub_uses sub _ ((c.names _ _ _ _ hr _).mpr ⟨i,rfl⟩))
    exact ⟨_,⟨formed,ht,tree,table⟩,eq⟩
  separate _ _ _ _ _ _ h g i j e :=
    (d.slot_of_copy ty h i).2.2.symm.trans
      ((congrArg d.number e).trans (d.slot_of_copy ty g j).2.2)

include d in
theorem satisfies (loc : L.LocalTheory M) (reflect : c.Reflects)
    (g : Y.Generic (B.job L)) : sat M L.theory :=
  (d.reading ty loc reflect).models ty loc g

end Coordinates
end Uniform
end Registry
end
end Transfer.Tree

#print axioms Transfer.Tree.LocalTables.Agrees.sub
#print axioms Transfer.Tree.Registry.Uniform.finite_tables
#print axioms Transfer.Tree.Registry.Uniform.supply

#print axioms Transfer.Tree.Registry.Uniform.Coordinates.satisfies

