/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePresentation

/-!
# The sorted base and its countable presentation

Every vertex, including the root, is retained. The representatives at
a positive level are pairs of a vertex and a local name. Read both sorts
back directly from the inverse of the numbering of the disjoint union.
-/

namespace Transfer.Tree.Presentable
open Concrete Concrete.Menu Configuration Finset Rows
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  (P : Presentable Y)

include P in
theorem positive {v : List ℕ} {a : V} (h : Y.board.point v a) :
    0 < v.length := by
  cases v with
  | nil => exact (P.no_root a h).elim
  | cons => simp

abbrev Nodes (Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd)
    (n : ℕ) := {v : List ℕ // Y.board.node v ∧ v.length = n}

abbrev Reps (Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd)
    (n : ℕ) := {p : List ℕ × V // Y.board.point p.1 p.2 ∧ p.1.length = n+1}

def up (n) (x : Nodes Y (n+1)) : Nodes Y n :=
  ⟨x.val.tail,Y.valid.parent ⟨x.property.1,by change 0 < x.val.length; rw [x.property.2]; omega⟩,
    by simp [x.property.2]⟩

variable [Countable I] [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I]
  [Countable V] (ht : StrictMono t)

def base (P : Presentable Y) (ht : StrictMono t) : Base where
  I := I
  t n := t (n+1)
  inc := fun _ _ h => ht (Nat.succ_lt_succ h)
  X := Nodes Y
  smallX := fun _ => inferInstance
  root := ⟨[],P.root,rfl⟩
  single x := Subtype.ext (List.eq_nil_of_length_eq_zero x.property.2).symm
  parent := up
  onto n x := by
    obtain ⟨i,h⟩ := P.children _ x.property.1
    exact ⟨⟨i :: x.val,h,by simp [x.property.2]⟩,Subtype.ext rfl⟩

def here {n k} (x : Fin (k+1) → Reps Y n) :=
  (∀ j, (x j).val.1 = (x 0).val.1) ∧ Function.Injective (fun j => (x j).val.2)

def representatives : Representatives (P.base ht) where
  R := Reps Y
  inhabited n := by
    obtain ⟨v,a,hv,h⟩ := P.reps n
    exact ⟨⟨(v,a),h,hv⟩⟩
  small _ := inferInstance
  owner _ a := ⟨a.val.1,Y.valid.support a.property.1,a.property.2⟩
  count _ _ d x := here x ∧ (Y.num.D (x 0).val.1).d
    ((univ.image fun j => (x j).val.2).subtype (Y.board.point (x 0).val.1)) = d
  block _ k b x := here x ∧ Allowed Y (x 0).val.1 k (fun j => (x j).val.2) b
  deadline _ _ x z := here x ∧
    Y.board.Pending (x 0).val.1 (univ.image fun j => (x j).val.2) ∧
    z = Y.d (x 0).val.1 (univ.image fun j => (x j).val.2)
  edge _ u a b := a.val.1 = u.val.tail ∧ b.val.1 = u.val ∧
    Y.board.edge u.val a.val.2 = some b.val.2
  functional := by
    intro n u a b c hb hc
    exact Subtype.ext (Prod.ext (hb.2.1.trans hc.2.1.symm)
      (Option.some.inj (hb.2.2.symm.trans hc.2.2)))
  endpoints := fun h => ⟨Subtype.ext h.2.1,Subtype.ext h.1.symm⟩

def pres (A : Expansion (P.base ht)) : Rows.Presentation (P.base ht) := ⟨P.representatives ht,A⟩

variable (A : Expansion (P.base ht)) (e : (P.pres ht A).Numbering Empty)

def slotAt : ∀ s, (P.pres ht A).carrier s → Names V
  | .node _, x => .inl x.val
  | .rep _, x => .inr x.val
  | .value, _ => .inl []
  | .row _, _ => .inl []

def timeAt : ∀ s, (P.pres ht A).carrier s → I
  | .value, x => x
  | _, _ => t 0

def slot (z : ℕ) : Names V :=
  (e.symm z).elim (fun x => P.slotAt ht A x.fst x.snd) Empty.elim

def value (z : ℕ) : I :=
  (e.symm z).elim (fun x => P.timeAt ht A x.fst x.snd) Empty.elim

theorem val_i (u : I) : P.value ht A e ((P.pres ht A).i e u) = u := by
  unfold value Rows.Presentation.i Rows.Presentation.put Sorted.Signature.Data.put
  rw [Equiv.symm_apply_apply]
  rfl

theorem slot_x (n) (x : Nodes Y n) : P.slot ht A e ((P.pres ht A).x e n x) = .inl x.val := by
  unfold slot Rows.Presentation.x Rows.Presentation.put Sorted.Signature.Data.put
  rw [Equiv.symm_apply_apply]
  rfl

theorem slot_r (n) (x : Reps Y n) : P.slot ht A e ((P.pres ht A).r e n x) = .inr x.val := by
  unfold slot Rows.Presentation.r Rows.Presentation.put Sorted.Signature.Data.put
  rw [Equiv.symm_apply_apply]
  rfl

def number : Names V → ℕ
  | .inl v => if h : Y.board.node v then
      (P.pres ht A).x e v.length ⟨v,h,rfl⟩ else 0
  | .inr (v,a) => if h : Y.board.point v a then
      (P.pres ht A).r e (v.length-1) ⟨(v,a),h,(Nat.sub_add_cancel (P.positive h)).symm⟩ else 0

theorem num_x (n) (x : Nodes Y n) :
    P.number ht A e (.inl x.val) = (P.pres ht A).x e n x := by
  obtain ⟨v,h,rfl⟩ := x
  simp only [number,h,dite_eq_left]

theorem num_r (n) (x : Reps Y n) :
    P.number ht A e (.inr x.val) = (P.pres ht A).r e n x := by
  obtain ⟨⟨v,a⟩,h,hv⟩ := x
  change Y.board.point v a at h
  change v.length = n+1 at hv
  have e1 : n = v.length-1 := by omega
  subst n
  simp only [number,h,dite_eq_left]

end
end Transfer.Tree.Presentable


/-!
# Reading the finite tables after numbering

The support of every nonempty tuple is a single vertex. The guard
against repeated entries makes the tuple an enumeration of a set.
-/
namespace Transfer.Tree.Presentable
open Concrete Concrete.Menu Configuration Finset Rows
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  (P : Presentable Y)

variable [Countable I] [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I]
  [Countable V] (ht : StrictMono t)
  (A : Expansion (P.base ht)) (e : (P.pres ht A).Numbering Empty)

local notation "Q" => P.pres ht A
local notation "M" => Rows.Presentation.model (P.pres ht A) e
local notation "f" => P.number ht A e
set_option maxHeartbeats 1000000


theorem read_time (n k) (x : Fin (k+1) → ℕ) (z)
    (h : deadline M n x z) : ∃ u : I, (Q).i e u = z := by
  apply ((Q).mem_iff e .value z).mp
  have m := ((Q).typed e).support (n := k+2) ⟨.deadline n k,rfl⟩ (Fin.snoc x z) h (Fin.last (k+1))
  change mem M (if (Fin.last (k+1)).val = k+1 then .value else .rep n)
      ((Fin.snoc x z : Fin (k+2) → ℕ) (Fin.last (k+1))) at m
  simpa using m

theorem tuple (n k) (x : Fin (k+1) → ℕ) (m : ∀ j, mem M (.rep n) (x j)) :
    ∃ y : Fin (k+1) → Reps Y n, (Q).r e n ∘ y = x := by
  choose y yx using fun j => ((Q).mem_iff e (.rep n) _).mp (m j)
  exact ⟨y,funext yx⟩

theorem located_here (n k) (y : Fin (k+1) → Reps Y n) (h : here y) :
    Located M n ((Q).r e n ∘ y) := by
  refine ⟨(Q).x e _ ((Q).reps.owner n (y 0)),fun j => ?_,?_⟩
  · exact ((Q).owner_iff e n _ _).mpr (Subtype.ext (h.1 j))
  · intro i j eq
    have hy : y i = y j := (Q).inj e (.rep n) eq
    exact h.2 (congrArg (fun z : Reps Y n => z.val.2) hy)

theorem count_loc (n k) (x : Fin (k+1) → ℕ) (d)
    (h : Concrete.val M n x d) : Located M n x := by
  obtain ⟨y,rfl⟩ := P.tuple ht A e n k x (fun j =>
    ((Q).typed e).support (n := k+1) ⟨.count n k d,rfl⟩ x h j)
  exact P.located_here ht A e n k y (((Q).count_iff e n k d y).mp h).1

theorem block_loc (n k) (x : Fin (k+1) → ℕ) (b)
    (h : block M n x b) : Located M n x := by
  obtain ⟨y,rfl⟩ := P.tuple ht A e n k x (fun j =>
    ((Q).typed e).support (n := k+1) ⟨.block n k b,rfl⟩ x h j)
  exact P.located_here ht A e n k y (((Q).block_iff e n k b y).mp h).1

theorem deadline_loc (n k) (x : Fin (k+1) → ℕ) (z)
    (h : deadline M n x z) : Located M n x := by
  obtain ⟨u,rfl⟩ := P.read_time ht A e n k x z h
  have m : ∀ j, mem M (.rep n) (x j) := by
    intro j
    have hj := ((Q).typed e).support (n := k+2) ⟨.deadline n k,rfl⟩
      (Fin.snoc x ((Q).i e u)) h j.castSucc
    change mem M ((Symbol.deadline n k).sorts j.castSucc)
      ((Fin.snoc x ((Q).i e u) : Fin (k+2) → ℕ) j.castSucc) at hj
    rwa [Rows.Presentation.arg_rep,Fin.snoc_castSucc] at hj
  obtain ⟨y,rfl⟩ := P.tuple ht A e n k x m
  exact P.located_here ht A e n k y (((Q).deadline_iff e n k y u).mp h).1

def entries {v : List ℕ} {k} {x : Fin (k+1) → V} (h : ∀ j, Y.board.point v (x j))
    (i : Fin (k+1)) : Reps Y (v.length-1) :=
  ⟨(v,x i),h i,(Nat.sub_add_cancel (P.positive (h i))).symm⟩

theorem tuple_number (v) (k) (x : Fin (k+1) → V) (h : ∀ j, Y.board.point v (x j)) :
    (fun j => f (.inr (v,x j))) = (Q).r e (v.length-1) ∘ P.entries h :=
  funext fun j => P.num_r ht A e _ (P.entries h j)

omit [Countable I] [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I] [Countable V] in
theorem here_entries (v) (k) (x : Fin (k+1) → V) (h : ∀ j, Y.board.point v (x j)) :
    here (P.entries h) ↔ Function.Injective x :=
  ⟨fun h => h.2,fun hx => ⟨fun _ => rfl,hx⟩⟩

theorem count_read (v) (k) (x : Fin (k+1) → V) (h : ∀ j, Y.board.point v (x j)) (d) :
    Concrete.val M (v.length-1) (fun j => f (.inr (v,x j))) d ↔
      Function.Injective x ∧ (Y.num.D v).d ((univ.image x).subtype (Y.board.point v)) = d := by
  rw [P.tuple_number ht A e v k x h]
  exact ((Q).count_iff e _ k d _).trans (and_congr (P.here_entries v k x h) Iff.rfl)

theorem block_read (v) (k) (x : Fin (k+1) → V) (h : ∀ j, Y.board.point v (x j)) (b) :
    block M (v.length-1) (fun j => f (.inr (v,x j))) b ↔
      Function.Injective x ∧ Allowed Y v k x b := by
  rw [P.tuple_number ht A e v k x h]
  exact ((Q).block_iff e _ k b _).trans (and_congr (P.here_entries v k x h) Iff.rfl)

theorem deadline_read (v) (k) (x : Fin (k+1) → V) (h : ∀ j, Y.board.point v (x j)) (z) :
    deadline M (v.length-1) (fun j => f (.inr (v,x j))) z ↔
      Function.Injective x ∧ Y.board.Pending v (univ.image x) ∧ z = (Q).i e (Y.d v (univ.image x)) := by
  rw [P.tuple_number ht A e v k x h]
  constructor
  · intro g
    obtain ⟨u,rfl⟩ := P.read_time ht A e _ _ _ _ g
    obtain ⟨h1,h2,h3⟩ := ((Q).deadline_iff e _ k (P.entries h) u).mp g
    exact ⟨h1.2,h2,congrArg ((Q).i e) h3⟩
  · rintro ⟨inj,p,rfl⟩
    exact ((Q).deadline_iff e _ k (P.entries h) _).mpr ⟨⟨fun _ => rfl,inj⟩,p,rfl⟩

end
end Transfer.Tree.Presentable



/-!
# Correspondence between the numbered graph and the tree

This constructs the encoding used to pass from tree extensions to
first-order witnesses. In particular the last argument of an edge
ranges over all natural numbers.
-/

namespace Transfer.Tree.Presentable
open Concrete Concrete.Menu Configuration Finset Rows
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  (P : Presentable Y)

variable [Countable I] [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I]
  [Countable V] (ht : StrictMono t)
  (A : Expansion (P.base ht)) (e : (P.pres ht A).Numbering Empty)

local notation "Q" => P.pres ht A
local notation "M" => Rows.Presentation.model (P.pres ht A) e
local notation "f" => P.number ht A e
set_option maxHeartbeats 1000000


theorem vertex_num {n} {v : List ℕ} (h : Y.board.node v) (hv : v.length = n) :
    f (.inl v) = (Q).x e n ⟨v,h,hv⟩ := P.num_x ht A e _ ⟨v,h,hv⟩

theorem point_num {n} {v : List ℕ} {a} (h : Y.board.point v a) (hv : v.length = n+1) :
    f (.inr (v,a)) = (Q).r e n ⟨(v,a),h,hv⟩ := P.num_r ht A e _ ⟨(v,a),h,hv⟩

theorem own_read (v a) (h : Y.board.point v a) :
    owner M (v.length-1) (f (.inr (v,a))) (f (.inl v)) := by
  have hv : v.length = v.length-1+1 := (Nat.sub_add_cancel (P.positive h)).symm
  rw [P.point_num ht A e h hv,P.vertex_num ht A e (Y.valid.support h) hv]
  exact ((Q).owner_iff e _ _ _).mpr rfl

theorem edges_read' (n) (v : List ℕ) (h : Y.board.node v) (hv : v.length = n+2)
    (a) (ha : Y.board.point v.tail a) (z) :
    edge M n (f (.inl v)) (f (.inr (v.tail,a))) z ↔
      ∃ b, Y.board.edge v a = some b ∧ z = f (.inr (v,b)) := by
  have hl : v.tail.length = n+1 := by simp [hv]
  rw [P.vertex_num ht A e h hv,P.point_num ht A e ha hl]
  constructor
  · intro g
    obtain ⟨w,rfl⟩ := ((Q).edge_args e g).2.2
    have k := ((Q).edge_iff e n _ _ w).mp g
    refine ⟨(w : Reps Y (n+1)).val.2,k.2.2,?_⟩
    have hw : (v,(w : Reps Y (n+1)).val.2) = (w : Reps Y (n+1)).val :=
      Prod.ext k.2.1.symm rfl
    rw [hw]
    exact (P.num_r ht A e _ w).symm
  · rintro ⟨b,g,rfl⟩
    have hb := Y.valid.next (v := v) ⟨h,by change 0 < v.length; omega⟩ ha g
    rw [P.point_num ht A e hb hv]
    exact ((Q).edge_iff e _ _ _ _).mpr ⟨rfl,rfl,g⟩

def encode : Encoding Y M where
  number := f
  slot := P.slot ht A e
  value := P.value ht A e
  i := (Q).i e
  typed := (Q).typed e
  sk := (Q).skeleton e
  row := (Q).valid e
  node n x m := by
    obtain ⟨v,rfl⟩ : ∃ v : Nodes Y n, (Q).x e n v = x := ((Q).mem_iff e _ _).mp m
    rw [P.slot_x]
    exact ⟨congrArg SortId.node v.property.2,v.property.1,P.num_x ht A e n v⟩
  point n x m := by
    obtain ⟨v,rfl⟩ : ∃ v : Reps Y n, (Q).r e n v = x := ((Q).mem_iff e _ _).mp m
    rw [P.slot_r]
    exact ⟨congrArg SortId.rep (show v.val.1.length - 1 = n by rw [v.property.2]; omega),
      v.property.1,P.num_r ht A e n v⟩
  parent n x y h := by
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := (Q).parent_args e h
    have eq := ((Q).parent_iff e _ _ _).mp h
    subst b
    exact (congrArg (parentName (listFrame t)) (P.slot_x ht A e (n+1) a)).trans
      (P.slot_x ht A e n ((P.base ht).parent n a)).symm
  owner n x y h := by
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := (Q).owner_args e h
    have eq := ((Q).owner_iff e _ _ _).mp h
    subst b
    exact (congrArg (parentName (listFrame t)) (P.slot_r ht A e n a)).trans
      (P.slot_x ht A e (n+1) ((Q).reps.owner n a)).symm
  vertex v h := ((Q).mem_iff e _ _).mpr ⟨_,(P.vertex_num ht A e h rfl).symm⟩
  representative v a h := ((Q).mem_iff e _ _).mpr
    ⟨_,(P.point_num ht A e h (Nat.sub_add_cancel (P.positive h)).symm).symm⟩
  injective x y hx hy eq := by
    obtain ⟨a,rfl⟩ : ∃ a : I, (Q).i e a = x := ((Q).mem_iff e _ _).mp hx
    obtain ⟨b,rfl⟩ : ∃ b : I, (Q).i e b = y := ((Q).mem_iff e _ _).mp hy
    rw [P.val_i,P.val_i] at eq
    exact congrArg ((Q).i e) eq
  inverse w h := by
    rcases w with v | ⟨v,a⟩
    · change Y.board.node v at h
      rw [P.vertex_num ht A e h rfl,P.slot_x]
    · change Y.board.point v a at h
      rw [P.point_num ht A e h (Nat.sub_add_cancel (P.positive h)).symm,P.slot_r]
  one _ _ h := P.positive h
  val_mem u := ((Q).mem_iff e .value _).mpr ⟨u,rfl⟩
  val_inv := P.val_i ht A e
  val_onto x hx := by
    obtain ⟨a,rfl⟩ : ∃ a : I, (Q).i e a = x := ((Q).mem_iff e _ _).mp hx
    rw [P.val_i]
  lt := (Q).lt_iff e
  cut := (Q).threshold_iff e
  own := P.own_read ht A e
  edges v h hv a ha z := P.edges_read' ht A e _ v h (by omega) a ha z
  count := P.count_read ht A e
  block := P.block_read ht A e
  deadline := P.deadline_read ht A e
  valid_count := P.count_loc ht A e
  valid_block := P.block_loc ht A e
  valid_deadline := P.deadline_loc ht A e

/- The extra level zero of the row tower is the root of the base. -/
variable (nodes : ∀ n, Y.board.node (zeroPath n))

def branch : ∀ n, (P.base ht).X n
  | 0 => (P.base ht).root
  | n+1 => ⟨zeroPath n,nodes n,zero_level t n⟩

omit [Countable V] in
theorem isPath : Recovery.Path (P.base ht).parent (P.branch ht nodes) := by
  intro n
  cases n with
  | zero => exact ((P.base ht).single _).symm
  | succ n => exact Subtype.ext (zero_parent t n)

omit [Countable V] in
theorem cofinal (co : ∀ b, ∃ n, ¬ t n ≤ b) :
    Recovery.Cofinal ⊤ (P.base ht).prec := by
  intro x hx
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp hx.ne
  obtain ⟨n,h⟩ := co b
  exact ⟨n+1,WithTop.coe_lt_coe.mpr ((lt_of_not_ge h).trans (ht (Nat.lt_succ_self n)))⟩

omit [Countable I] [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I] [Countable V] in
theorem change_model {U : Concrete.Model} (E : Encoding Y U)
    (W : Readout.Input L.theory) (eq : W.val.val = U)
    (read : ∀ n, Readout.row.path W (n+1) = E.number (.inl (zeroPath n))) :
    ∃ g : Encoding Y W.val.val, ∀ n,
      Readout.row.path W (n+1) = g.number (.inl (zeroPath n)) := by
  subst U
  exact ⟨E,read⟩

include P ht nodes in
theorem realize (cof : ∀ b, ∃ n, ¬ t n ≤ b) (ok : ∀ U, Encoding Y U → FO.sat U L.theory) :
    ∃ W : Readout.Input L.theory, Sorted.Signature.Clean W.val ∧
      ∃ g : Encoding Y W.val.val, ∀ n,
        Readout.row.path W (n+1) = g.number (.inl (zeroPath n)) := by
  have co := P.cofinal ht cof
  obtain ⟨D,good,read⟩ := Expansion.encode_good co (P.isPath ht nodes)
  have path := D.row.path_unique co (D.reads good) read
  let T := P.pres ht D
  obtain ⟨d⟩ := T.number Empty
  have sat := ok _ (P.encode ht D d)
  obtain ⟨W,eq,cl,r⟩ := L.read_numbering T d ((L.numbered_iff T d).mp sat) good
  refine ⟨W,cl,change_model (P.encode ht D d) W eq (fun n => ?_)⟩
  exact (r (n+1)).trans ((congrArg (T.x d _) (congrFun path (n+1))).trans
    (P.vertex_num ht D d (nodes n) (zero_level t n)).symm)

end
end Transfer.Tree.Presentable
#print axioms Transfer.Tree.Presentable.encode

#print axioms Transfer.Tree.Presentable.realize

