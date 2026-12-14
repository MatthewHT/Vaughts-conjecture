/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowsTransport

/-!
# The countable rows over varying countable bases

We use natural numbers for indices of the named constants. Constant i
is the precision on level i+1. Level zero is a singleton with an
inessential precision equal to the first constant. Similarity ∞ is
implemented by the top element of WithTop I, so the order I itself has
no endpoints.

The base can carry additional structure, for example the entire system
of representatives and deadlines. Isomorphisms on that additional
structure are accounted for by restricting the allowed isomorphisms
on the order and tree below.
-/

namespace Transfer.Rows
open Recovery

/-- The data from a countable base needed by the extra sorts. -/
structure Base where
  I : Type
  [ord : LinearOrder I]
  [small : Countable I]
  [dense : DenselyOrdered I]
  [lo : NoMinOrder I]
  [hi : NoMaxOrder I]
  t : ℕ → I
  inc : StrictMono t
  X : ℕ → Type
  smallX : ∀ n, Countable (X n)
  root : X 0
  single : ∀ x : X 0, root = x
  parent : ∀ n, X (n+1) → X n
  onto : ∀ n, Function.Surjective (parent n)

attribute [instance] Base.ord Base.small Base.dense Base.lo Base.hi

namespace Base
variable (B : Base)

def prec (n : ℕ) : WithTop B.I := ↑(B.t (n-1))

theorem finite (n : ℕ) : B.prec n < ⊤ := WithTop.coe_lt_top _

theorem mono : Monotone B.prec :=
  fun _ _ h => WithTop.coe_le_coe.mpr (B.inc.monotone (Nat.sub_le_sub_right h 1))

theorem higher (s : WithTop B.I) (hs : s < ⊤) : ∃ t, s < t ∧ t < ⊤ := by
  obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp hs.ne
  obtain ⟨y,hy⟩ := exists_gt x
  exact ⟨↑y,WithTop.coe_lt_coe.mpr hy,WithTop.coe_lt_top _⟩

noncomputable def kind : Fin 3 := Orders.kind B.t

theorem unbounded : Cofinal ⊤ B.prec ↔ B.kind = 0 := by
  rw [kind,← Orders.cofinal_iff B.inc]
  constructor
  · intro h x
    obtain ⟨n,hn⟩ := h (↑x) (WithTop.coe_lt_top _)
    exact ⟨n-1,WithTop.coe_lt_coe.mp hn⟩
  · intro h x hx
    obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.mp hx.ne
    obtain ⟨n,hn⟩ := h a
    exact ⟨n+1,WithTop.coe_lt_coe.mpr hn⟩

theorem kind_iff (C : Base) :
    B.kind = C.kind ↔ ∃ e : B.I ≃o C.I, ∀ i, e (B.t i) = C.t i :=
  (Orders.classify B.inc C.inc).symm

/-- The restriction of a base isomorphism to its order and tree. -/
structure Iso (B C : Base) where
  order : B.I ≃o C.I
  constants : ∀ i, order (B.t i) = C.t i
  labels : ∀ i, B.X i ≃ C.X i
  comm : ∀ i x, labels i (B.parent i x) = C.parent i (labels (i+1) x)

namespace Iso
variable {B C D : Base}

def refl (B : Base) : Iso B B :=
  ⟨OrderIso.refl _,fun _ => rfl,fun _ => Equiv.refl _,fun _ _ => rfl⟩

def symm (e : Iso B C) : Iso C B where
  order := e.order.symm
  constants i := by rw [← e.constants,e.order.symm_apply_apply]
  labels i := (e.labels i).symm
  comm i x := by
    apply (e.labels i).injective
    rw [Equiv.apply_symm_apply,e.comm,Equiv.apply_symm_apply]

def trans (e : Iso B C) (f : Iso C D) : Iso B D where
  order := e.order.trans f.order
  constants i := (congrArg f.order (e.constants i)).trans (f.constants i)
  labels i := (e.labels i).trans (f.labels i)
  comm i x := (congrArg (f.labels i) (e.comm i x)).trans (f.comm i _)

theorem prec (e : Iso B C) (i) : e.order.withTopCongr (B.prec i) = C.prec i :=
  congrArg (fun x : C.I => (↑x : WithTop C.I)) (e.constants (i-1))

theorem kind_eq (e : Iso B C) : B.kind = C.kind :=
  (B.kind_iff C).mpr ⟨e.order,e.constants⟩

theorem cofinal (e : Iso B C) : Cofinal ⊤ B.prec ↔ Cofinal ⊤ C.prec := by
  rw [B.unbounded,C.unbounded,e.kind_eq]

end Iso
end Base

/-- A countable expansion by the sorts A_n and the actual marked
predicates. In particular the center choices are not part of the data. -/
structure Expansion (B : Base) where
  A : ℕ → Type
  small : ∀ i, Countable (A i)
  tower : Tower B.parent A (⊤ : WithTop B.I)
  marking : Marking tower B.prec

namespace Expansion
variable {B C D : Base} (P : Expansion B) (Q : Expansion C) (R : Expansion D)

noncomputable def row : Row P.tower B.prec := chooseCenters P.marking B.finite B.mono

theorem at_level (n k) (a : P.A n) : P.row.C n k a ↔ project P.marking n k a :=
  centers_correct _ _ _ n k a

theorem marked (n) (a : P.A n) : P.row.C n 0 a ↔ P.marking.C n a := by
  rw [P.at_level,project]

def Good : Prop := Cofinal ⊤ B.prec ∧ ∀ n, P.row.Realized n

theorem bad_iff : ¬ P.Good ↔ P.row.Exceptional :=
  ⟨fun h co all => h ⟨co,all⟩, fun h good => h good.1 good.2⟩

/-- A single countable unmarked tower supports every prescribed path.
The resulting expansion realizes each projected marked set by the
specified points and all the projections agree exactly. -/
theorem realizes (B : Base) :
    ∃ (A : ℕ → Type) (S : Tower B.parent A (⊤ : WithTop B.I)),
      (∀ n, Countable (A n)) ∧ ∀ u, Path B.parent u →
        ∃ (F : Marking S B.prec) (a : ∀ n, A n), Witness F u a := by
  have : ∀ n, Countable (B.X n) := B.smallX
  obtain ⟨S⟩ := towerExists B.higher B.root B.single B.onto
  exact ⟨_,S,smallCarrier,fun u hu => mark_path B.finite B.mono S u hu⟩

theorem encode {u} (hu : Path B.parent u) :
    ∃ P : Expansion B, P.row.Reads u ∧ ∃ a, Witness P.marking u a := by
  obtain ⟨A,S,small,f⟩ := realizes B
  obtain ⟨F,a,h⟩ := f u hu
  let M : Expansion B := ⟨A,small,S,F⟩
  refine ⟨M,?_,a,h⟩
  exact fun n => ⟨a n,fun k => (M.at_level _ _ _).mpr (h.2.2.1 n k),h.2.1 n⟩

theorem encode_good (co : Cofinal ⊤ B.prec) {u} (hu : Path B.parent u) :
    ∃ P : Expansion B, P.Good ∧ P.row.Reads u := by
  obtain ⟨M,hm,_⟩ := encode hu
  exact ⟨M,⟨co,fun n => by obtain ⟨x,hx,_⟩ := hm n; exact ⟨x,hx⟩⟩,hm⟩

noncomputable def path (h : P.Good) (n) : B.X n :=
  P.tower.lab n (h.2 n).choose

theorem reads (h : P.Good) : P.row.Reads (P.path h) :=
  fun n => ⟨_,(h.2 n).choose_spec,rfl⟩

theorem is_path (h : P.Good) : Path B.parent (P.path h) := by
  intro n
  unfold path
  rw [P.tower.commute]
  exact congrArg (P.tower.lab n) (P.row.unique h.1
    (P.row.projects (h.2 (n+1)).choose_spec) (h.2 n).choose_spec)

theorem recover (h : P.Good) :
    ∃ a, Witness P.marking (P.path h) a :=
  (witnesses P.marking B.finite B.mono h.1 _).mp (P.reads h)

/-- An isomorphism of all added sorts over an identification of the
base sorts. Only the actual unary marked predicates occur here. -/
structure Over (e : B.Iso C) (f : ∀ i, P.A i ≃ Q.A i) : Prop where
  metric : ∀ n x y, e.order.withTopCongr ((P.tower.U n).v x y) =
    (Q.tower.U n).v (f n x) (f n y)
  labels : ∀ n x, e.labels n (P.tower.lab n x) = Q.tower.lab n (f n x)
  balls : ∀ n x, P.marking.C n x ↔ Q.marking.C n (f n x)
  links : ∀ n x, f n (P.tower.p n x) = Q.tower.p n (f (n+1) x)

def Lifts (e : B.Iso C) : Prop := ∃ f, P.Over Q e f

theorem lift_predicate (e : B.Iso C) : P.Lifts Q e ↔
    ∃ f, Lift e.order.withTopCongr e.labels P.row Q.row f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h.metric,h.labels,fun n x => (P.marked _ _).trans
      ((h.balls n x).trans (Q.marked _ _).symm),h.links⟩
  · rintro ⟨f,h⟩
    exact ⟨f,h.metric,h.labels,fun n x => (P.marked _ _).symm.trans
      ((h.balls n x).trans (Q.marked _ _)),h.links⟩

theorem identity : P.Lifts P (Base.Iso.refl B) := by
  refine ⟨fun _ => Equiv.refl _,?_,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  intro n x y
  rw [show (Base.Iso.refl B).order = OrderIso.refl _ from rfl,
    OrderIso.withTopCongr_refl]
  rfl

variable {P Q R}

theorem Lifts.symm {e : B.Iso C} (h : P.Lifts Q e) : Q.Lifts P e.symm := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => (f i).symm,?_,?_,?_,?_⟩
  · intro n x y
    obtain ⟨a,rfl⟩ := (f n).surjective x
    obtain ⟨b,rfl⟩ := (f n).surjective y
    change e.order.symm.withTopCongr _ = _
    rw [OrderIso.withTopCongr_symm,← hf.metric,OrderIso.symm_apply_apply,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro n x
    obtain ⟨a,rfl⟩ := (f n).surjective x
    change (e.labels n).symm _ = _
    rw [← hf.labels,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro n x
    obtain ⟨a,rfl⟩ := (f n).surjective x
    rw [Equiv.symm_apply_apply]
    exact (hf.balls n a).symm
  · intro n x
    obtain ⟨a,rfl⟩ := (f (n+1)).surjective x
    rw [← hf.links,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem Lifts.trans {e : B.Iso C} {d : C.Iso D} (h : P.Lifts Q e) (k : Q.Lifts R d) :
    P.Lifts R (e.trans d) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun i => (f i).trans (g i),?_,?_,?_,?_⟩
  · intro n x y
    change (e.order.trans d.order).withTopCongr _ = _
    rw [OrderIso.withTopCongr_trans]
    exact (congrArg d.order.withTopCongr (hf.metric n x y)).trans (hg.metric n _ _)
  · exact fun n x => (congrArg (d.labels n) (hf.labels n x)).trans (hg.labels n _)
  · exact fun n x => (hf.balls n x).trans (hg.balls n _)
  · exact fun n x => (congrArg (g n) (hf.links n x)).trans (hg.links n _)

variable (P Q)

/-- A single test for all three cases, over an arbitrary prescribed
change of order and label tree. -/
theorem criterion (e : B.Iso C) :
    P.Lifts Q e ↔
    ((∀ n, P.row.Realized n ↔ Q.row.Realized n) ∧
      (Cofinal ⊤ B.prec → ∀ n x y, P.row.Rep n x → Q.row.Rep n y →
        e.labels n (P.tower.lab n x) = Q.tower.lab n y)) := by
  have a := P.small
  have b := Q.small
  rw [P.lift_predicate Q e]
  exact classify e.order.withTopCongr (show e.order.withTopCongr ⊤ = ⊤ from rfl)
    e.labels e.comm e.prec P.row Q.row

theorem lifts_good {e : B.Iso C} (h : P.Lifts Q e) : P.Good ↔ Q.Good :=
  and_congr e.cofinal (forall_congr' ((P.criterion Q e).mp h).1)

theorem lifts_bounded (e : B.Iso C) (bd : ¬ Cofinal ⊤ B.prec) :
    P.Lifts Q e ↔ ∀ n, P.row.Realized n ↔ Q.row.Realized n :=
  (P.criterion Q e).trans ⟨And.left,fun h => ⟨h,fun co => (bd co).elim⟩⟩

theorem lifts_good_iff (e : B.Iso C) (h : P.Good) (k : Q.Good) :
    P.Lifts Q e ↔ ∀ n, e.labels n (P.path h n) = Q.path k n := by
  have a := P.small
  have b := Q.small
  rw [P.lift_predicate Q e]
  exact lift_of_reads e.order.withTopCongr (show e.order.withTopCongr ⊤ = ⊤ from rfl)
    e.labels e.comm e.prec P.row Q.row h.1 (P.reads h) (Q.reads k)

/-- Change the entire base, leaving the added point sorts fixed. -/
noncomputable def transport (e : B.Iso C) : Expansion C where
  A := P.A
  small := P.small
  tower := changeTower e.order.withTopCongr rfl e.labels e.comm P.tower
  marking := forget (changeRow e.order.withTopCongr rfl e.labels e.comm e.prec P.row)

theorem transported (e : B.Iso C) : P.Lifts (P.transport e) e := by
  refine ⟨fun _ => Equiv.refl _,fun _ _ _ => rfl,fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro n x
  exact (P.marked n x).symm.trans
    (change_C e.order.withTopCongr rfl e.labels e.comm e.prec P.row n 0 x).symm

/-- The exceptional row over its original base. This keeps all finite
levels even if some of them are not represented. -/
noncomputable def exceptional (h : ¬ P.Good) : Recovery.Exception B.parent ⊤ B.prec :=
  ⟨P.A,P.small,P.tower,P.row,P.bad_iff.mp h⟩

theorem same_exception {P Q : Expansion B} {hp : ¬ P.Good} {hq : ¬ Q.Good}
    (eq : (Recovery.Exception.iso B.parent ⊤ B.prec).r
      (P.exceptional hp) (Q.exceptional hq)) :
    P.Lifts Q (Base.Iso.refl B) := by
  obtain ⟨f,hf⟩ := (show P.row.Isomorphic Q.row from eq)
  refine ⟨f,?_,hf.labels,fun n x => (P.marked n x).symm.trans
    ((hf.balls n x).trans (Q.marked n _)),hf.links⟩
  intro n x y
  rw [show (Base.Iso.refl B).order = OrderIso.refl _ from rfl,
    OrderIso.withTopCongr_refl]
  exact hf.metric n x y

end Expansion


/-- Restriction of a base isomorphism to the order and levels at most n.
The constants at later levels are forgotten. -/
structure Prefix (B C : Base) (n : ℕ) where
  order : B.I ≃o C.I
  constants : ∀ i, i < n → order (B.t i) = C.t i
  labels : ∀ i, i ≤ n → B.X i ≃ C.X i
  comm : ∀ i (hi : i+1 ≤ n) x, labels i (Nat.le_of_succ_le hi) (B.parent i x) =
    C.parent i (labels (i+1) hi x)

variable {B C : Base} {n : ℕ}

namespace Expansion
variable (P : Expansion B) (Q : Expansion C)

/-- Finite match on the additional sorts through level n. -/
structure Initial (e : Prefix B C n) where
  f : ∀ i, i ≤ n → P.A i ≃ Q.A i
  metric : ∀ i hi x y, e.order.withTopCongr ((P.tower.U i).v x y) =
    (Q.tower.U i).v (f i hi x) (f i hi y)
  labels : ∀ i hi x, e.labels i hi (P.tower.lab i x) = Q.tower.lab i (f i hi x)
  balls : ∀ i hi x, P.marking.C i x ↔ Q.marking.C i (f i hi x)
  links : ∀ i (hi : i+1 ≤ n) x,
    f i (Nat.le_of_succ_le hi) (P.tower.p i x) = Q.tower.p i (f (i+1) hi x)

/-- An arbitrary finite match of the base lifts if it sends the labels
of the selected last centers to one another. At level zero we use only
the singleton property, since not even the first constant is retained. -/
theorem finite_lift (e : Prefix B C n) (x : P.A n) (y : Q.A n)
    (hx : P.marking.C n x) (hy : Q.marking.C n y)
    (lab : e.labels n le_rfl (P.tower.lab n x) = Q.tower.lab n y) :
    ∃ L : P.Initial Q e, L.f n le_rfl x = y := by
  cases n with
  | zero =>
    let f : P.A 0 ≃ Q.A 0 :=
      ⟨fun _ => y, fun _ => x,fun a => (P.tower.trivial x).trans (P.tower.trivial a).symm,
        fun b => (Q.tower.trivial y).trans (Q.tower.trivial b).symm⟩
    let d (i : ℕ) (h : i ≤ 0) : P.A i ≃ Q.A i := by
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact f
    refine ⟨⟨d,?_,?_,?_,?_⟩,rfl⟩
    · intro i hi a b
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [P.tower.trivial a,P.tower.trivial b,(P.tower.U 0).diag,(Q.tower.U 0).diag]
      rfl
    · intro i hi a
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [(P.tower.trivial a).trans (P.tower.trivial x).symm]
      exact lab
    · intro i hi a
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact iff_of_true (root_marked P.marking B.finite _) (root_marked Q.marking C.finite _)
    · intro i hi
      omega
  | succ n =>
    have a := P.small
    have b := Q.small
    let o := e.order.withTopCongr
    have ontop : o ⊤ = ⊤ := rfl
    let g := fun i => Equiv.refl (B.X i)
    have par : ∀ i x, g i (B.parent i x) = B.parent i (g (i+1) x) := fun _ _ => rfl
    let v := fun i => o (B.prec i)
    have tv : ∀ i, o (B.prec i) = v i := fun _ => rfl
    let U := changeRow o ontop g par tv P.row
    have mark (i) (a : P.A i) : U.C i 0 a ↔ P.marking.C i a :=
      (change_C o ontop g par tv P.row i 0 a).trans (P.marked i a)
    have agree (i) (hi : i ≤ n+1) : v i = C.prec i :=
      congrArg (fun z : C.I => (↑z : WithTop C.I)) (e.constants (i-1) (by omega))
    obtain ⟨L,h⟩ := U.finite_lift Q.row (n+1) e.labels e.comm agree
      x y ((mark _ _).mpr hx) ((Q.marked _ _).mpr hy) lab
    exact ⟨⟨L.map,L.metric,L.labels,fun i hi z =>
      (mark i z).symm.trans ((L.balls i hi z).trans (Q.marked _ _)),L.links⟩,h⟩

/-- The first-order completeness argument only needs transitivity on
finite base paths. No isomorphism of full bases is used here. -/
theorem finite (n : ℕ) (allowed : Prefix B C n → Prop)
    (homogeneous : ∀ o : B.I ≃o C.I, (∀ i, i < n → o (B.t i) = C.t i) →
      ∀ x : B.X n, ∀ y : C.X n, ∃ e, allowed e ∧ e.order = o ∧ e.labels n le_rfl x = y) :
    ∃ e, allowed e ∧ Nonempty (P.Initial Q e) := by
  obtain ⟨o,ho⟩ := Orders.finite_iso B.inc C.inc n
  obtain ⟨x,hx⟩ := P.row.inhabited n 0
  obtain ⟨y,hy⟩ := Q.row.inhabited n 0
  obtain ⟨e,he,_,lab⟩ := homogeneous o ho (P.tower.lab n x) (Q.tower.lab n y)
  obtain ⟨m,_⟩ := P.finite_lift Q e x y ((P.marked _ _).mp hx) ((Q.marked _ _).mp hy) lab
  exact ⟨e,he,⟨m⟩⟩

end Expansion

universe u v

/-- A collection of actual countable presentations. `allowed` restricts
isomorphisms to those which also preserve the other data on the base.
`extend` is the conclusion of uniqueness over a given order with its
named constants, restricted to these presentations. -/
structure Family (ι : Type u) where
  B : ι → Base
  M : ∀ i, Expansion (B i)
  allowed : ∀ i j, (B i).Iso (B j) → Prop
  identity : ∀ i, allowed i i (Base.Iso.refl (B i))
  inverse : ∀ {i j e}, allowed i j e → allowed j i e.symm
  compose : ∀ {i j k e d}, allowed i j e → allowed j k d → allowed i k (e.trans d)
  extend : ∀ i j (e : (B i).I ≃o (B j).I), (∀ n, e ((B i).t n) = (B j).t n) →
    ∃ f, allowed i j f ∧ f.order = e

namespace Family

variable {ι : Type u} (F : Family ι)

def iso : Setoid ι where
  r i j := ∃ e, F.allowed i j e ∧ (F.M i).Lifts (F.M j) e
  iseqv := by
    constructor
    · intro i
      exact ⟨_,F.identity i,(F.M i).identity⟩
    · rintro i j ⟨e,h,l⟩
      exact ⟨_,F.inverse h,l.symm⟩
    · rintro i j k ⟨e,h,l⟩ ⟨d,g,m⟩
      exact ⟨_,F.compose h g,l.trans m⟩

theorem invariant {i j} (h : F.iso.r i j) : (F.M i).Good ↔ (F.M j).Good := by
  obtain ⟨e,_,he⟩ := h
  exact (F.M i).lifts_good (F.M j) he

/-- For good rows this is exactly comparison of the decoded paths
over the allowed base identifications. -/
theorem good_iff {i j} (hi : (F.M i).Good) (hj : (F.M j).Good) :
    F.iso.r i j ↔ ∃ e, F.allowed i j e ∧
      ∀ n, e.labels n ((F.M i).path hi n) = (F.M j).path hj n :=
  exists_congr fun e => and_congr Iff.rfl ((F.M i).lifts_good_iff (F.M j) e hi hj)

abbrev Bad := { i : ι // ¬ (F.M i).Good }

abbrev Part (k : Fin 3) := { i : F.Bad // (F.B i.val).kind = k }

/-- First fix the order kind. There is no definable choice of a
representative assumed here. Choose a single reference base from the
part if it is nonempty, then pull the classification to that base. -/
theorem index_part (k : Fin 3) :
    ∃ code : F.Part k → ℕ, ∀ i j, code i = code j → F.iso.r i.val.val j.val.val := by
  cases isEmpty_or_nonempty (F.Part k) with
  | inl empty => exact ⟨fun _ => 0,fun i => isEmptyElim i⟩
  | inr occupied =>
    obtain ⟨b⟩ := occupied
    let C := F.B b.val.val
    have bases (i : F.Part k) : ∃ e, F.allowed i.val.val b.val.val e := by
      have same : (F.B i.val.val).kind = C.kind := i.property.trans b.property.symm
      obtain ⟨o,ho⟩ := ((F.B i.val.val).kind_iff C).mp same
      obtain ⟨e,he,_⟩ := F.extend _ b.val.val o ho
      exact ⟨e,he⟩
    choose e he using bases
    let R := fun i : F.Part k => (F.M i.val.val).transport (e i)
    have lifts (i : F.Part k) : (F.M i.val.val).Lifts (R i) (e i) :=
      (F.M _).transported (e i)
    have bad (i : F.Part k) : ¬ (R i).Good :=
      fun h => i.val.property (((F.M _).lifts_good _ (lifts i)).mpr h)
    let setoid := Recovery.Exception.iso C.parent (⊤ : WithTop C.I) C.prec
    let idx (i : F.Part k) : Quotient setoid := Quotient.mk setoid ((R i).exceptional (bad i))
    have small := C.smallX
    have count : Countable (Quotient setoid) := Recovery.Exception.countable
    obtain ⟨embed⟩ := nonempty_embedding_nat (Quotient setoid)
    refine ⟨fun i => embed (idx i),?_⟩
    intro i j h
    have eq : setoid.r ((R i).exceptional (bad i)) ((R j).exceptional (bad j)) :=
      @Quotient.exact _ setoid _ _ (embed.injective h)
    have l : (R i).Lifts (R j) (Base.Iso.refl C) := Expansion.same_exception eq
    exact ⟨_,F.compose (F.compose (he i) (F.identity b.val.val)) (F.inverse (he j)),
      ((lifts i).trans l).trans (lifts j).symm⟩

/-- One natural number distinguishes all exceptional isomorphism types
across the three order kinds and all presentations of their trees. -/
theorem index :
    ∃ code : F.Bad → ℕ, ∀ i j, code i = code j → F.iso.r i.val j.val := by
  choose f hf using F.index_part
  obtain ⟨embed⟩ := nonempty_embedding_nat (Fin 3 × ℕ)
  let tag (i : F.Bad) := (F.B i.val).kind
  have key (i j : F.Bad) (a b : Fin 3) (hi : tag i = a) (hj : tag j = b)
      (h : (a,f a ⟨i,hi⟩) = (b,f b ⟨j,hj⟩)) : F.iso.r i.val j.val := by
    obtain ⟨ab,eq⟩ := Prod.mk.inj h
    cases ab
    exact hf a ⟨i,hi⟩ ⟨j,hj⟩ eq
  refine ⟨fun i => embed (tag i,f (tag i) ⟨i,rfl⟩),?_⟩
  exact fun i j h => key i j _ _ rfl rfl (embed.injective h)

def exceptionalIso : Setoid F.Bad where
  r i j := F.iso.r i.val j.val
  iseqv := ⟨fun i => F.iso.refl i.val,fun h => F.iso.symm h,
    fun a b => F.iso.trans a b⟩

theorem countable_exceptions :
    Countable (Quotient F.exceptionalIso) := by
  obtain ⟨f,hf⟩ := F.index
  let s := F.exceptionalIso
  let key (q : Quotient s) := f q.out
  suffices h : Function.Injective key from h.countable
  intro a b h
  exact a.out_eq.symm.trans
    ((@Quotient.sound _ s a.out b.out (hf _ _ h)).trans b.out_eq)

/-- For the exceptional rows of Section 7 there can also be good paths
with finite decoded diagrams. Allow a countable list of codes for those
diagrams. Equality need only lift to a base map matching the paths. -/
theorem index_with_finite {K : Type v} [Countable K]
    (code : ∀ i, (F.M i).Good → K)
    (paths : ∀ i j hi hj, code i hi = code j hj →
      ∃ e, F.allowed i j e ∧ ∀ n, e.labels n ((F.M i).path hi n) = (F.M j).path hj n) :
    ∃ idx : ι → ℕ, ∀ i j, idx i = idx j → F.iso.r i j := by
  classical
  obtain ⟨f,hf⟩ := F.index
  obtain ⟨embed⟩ := nonempty_embedding_nat (K ⊕ ℕ)
  let tag (i : ι) : K ⊕ ℕ :=
    if h : (F.M i).Good then .inl (code i h) else .inr (f ⟨i,h⟩)
  refine ⟨fun i => embed (tag i),?_⟩
  intro i j eq
  have he : tag i = tag j := embed.injective eq
  unfold tag at he
  split at he <;> split at he
  · rename_i hi hj
    exact (F.good_iff hi hj).mpr (paths i j hi hj (Sum.inl.inj he))
  · cases he
  · cases he
  · rename_i hi hj
    exact hf ⟨i,hi⟩ ⟨j,hj⟩ (Sum.inr.inj he)

/-- Restricting to an arbitrary collection of presentations preserves
all extension hypotheses. In particular this applies to the exceptional
set defined on presentations of a first-order theory. -/
def restrict (E : ι → Prop) : Family (Subtype E) where
  B i := F.B i.val
  M i := F.M i.val
  allowed i j := F.allowed i.val j.val
  identity i := F.identity i.val
  inverse h := F.inverse h
  compose h k := F.compose h k
  extend i j := F.extend i.val j.val

/-- On any collection of rows the exceptional types without a
represented cofinal path add only countably many classes. Consequently
it suffices to index those rows of the collection which do have a path. -/
theorem index_on (E : ι → Prop) {K : Type v} [Countable K]
    (code : ∀ i : Subtype E, (F.M i.val).Good → K)
    (paths : ∀ i j hi hj, code i hi = code j hj →
      ∃ e, F.allowed i.val j.val e ∧
        ∀ n, e.labels n ((F.M i.val).path hi n) = (F.M j.val).path hj n) :
    ∃ idx : Subtype E → ℕ, ∀ i j, idx i = idx j → F.iso.r i.val j.val :=
  (F.restrict E).index_with_finite code paths

end Family

#print axioms Expansion.realizes
#print axioms Expansion.encode
#print axioms Expansion.criterion
#print axioms Expansion.finite
#print axioms Family.countable_exceptions
#print axioms Family.index_with_finite
end Transfer.Rows

