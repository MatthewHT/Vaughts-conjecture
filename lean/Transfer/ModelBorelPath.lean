/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelSyntax
import Transfer.Assembly

/-!
# The represented path on the actual sorts of a countable presentation

Membership of the sorts, order, marked balls, projections and label maps are
all coordinates of the one-sorted challenge tables. The carriers of the
sorts need not be the same sets of integers in different presentations.
The `Interprets` comparison with a semantic row is made separately for
each presentation. Neither a uniform enumeration of each sort nor a
measurable choice of an isomorphism to a semantic row is needed.
-/

open FirstOrder VaughtChallenge Set
open Transfer.ModelBorel
open scoped Classical

namespace Transfer.Sorted.Signature

variable {S : Signature} {T : S.lang.Theory}

section Coordinates

variable [Countable S.Idx] [∀ n, Countable (S.symbol n)]

theorem model_embedding (T : S.lang.Theory) : MeasurableEmbedding (tables (T := T)) := by
  have := S.countable
  exact tables_embedding T

theorem member_measurable (i : S.Idx) (a : ℕ) :
    Measurable (fun M : NatModel T => S.member M.val i a) := by
  have h := (measurable_relation (L := S.lang) (n := 1)
    (.inl ⟨i,rfl⟩) (fun _ => a)).comp (model_embedding T).measurable
  have he : (fun M : NatModel T => S.member M.val i a) =
      (fun M : NatModel T => S.member (ModelBorel.decode (tables M)) i a) :=
    funext fun M => congrArg (fun s : S.Str => S.member s i a) (decode_tables M).symm
  rw [he]
  exact h

theorem holds_measurable {n} (r : S.symbol n) (a : Fin n → ℕ) :
    Measurable (fun M : NatModel T => S.holds M.val r a) := by
  have h := (measurable_relation (L := S.lang) (n := n)
    (.inr r) a).comp (model_embedding T).measurable
  have he : (fun M : NatModel T => S.holds M.val r a) =
      (fun M : NatModel T => S.holds (ModelBorel.decode (tables M)) r a) :=
    funext fun M => congrArg (fun s : S.Str => S.holds s r a) (decode_tables M).symm
  rw [he]
  exact h

end Coordinates

/-- The relation names needed to recover a path. Constants are given by
unary graphs. `cut n` names the threshold of the ball on level n.
The zeroth threshold may use the same symbol as the first threshold.
The marked predicates and labels are indexed by the predecessor of the
positive ball level, and both zeroth-level tests are built in. Binary graphs
have their argument first and value second. -/
structure RowSymbols (S : Signature) where
  value : S.Idx
  point : ℕ → S.Idx
  node : ℕ → S.Idx
  lt : S.symbol 2
  cut : ℕ → S.symbol 1
  mark : ℕ → S.symbol 1
  proj : ℕ → S.symbol 2
  lab : ℕ → S.symbol 2
  parent : ℕ → S.symbol 2

def pair (a b : ℕ) : Fin 2 → ℕ := Fin.cons a (fun _ => b)

namespace RowSymbols

variable (F : RowSymbols S)

/-- The sequence of named thresholds is cofinal in the value sort. -/
def cofinal (M : NatModel T) : Prop :=
  ∀ a, S.member M.val F.value a → ∃ n b, S.member M.val F.value b ∧
    S.holds M.val (F.cut n) (fun _ => b) ∧ S.holds M.val F.lt (pair a b)

def marked (M : NatModel T) (n a : ℕ) : Prop :=
  match n with
  | 0 => True
  | j+1 => S.holds M.val (F.mark j) (fun _ => a)

def labelled (M : NatModel T) (n a u : ℕ) : Prop :=
  match n with
  | 0 => a = u
  | j+1 => S.holds M.val (F.lab j) (pair a u)

/-- Project the marked predicate k levels. The recursion quantifies only
over ordinary natural numbers, checking the appropriate unary sort at
every level. -/
def projected (M : NatModel T) (n : ℕ) : ℕ → ℕ → Prop
  | 0, a => S.member M.val (F.point n) a ∧ F.marked M n a
  | k+1, a => S.member M.val (F.point n) a ∧ ∃ b,
      S.holds M.val (F.proj n) (pair b a) ∧ projected M (n+1) k b

def rep (M : NatModel T) (n a : ℕ) : Prop := ∀ k, F.projected M n k a

def chosen (M : NatModel T) (n u : ℕ) : Prop :=
  S.member M.val (F.node n) u ∧ ∃ a, F.rep M n a ∧ F.labelled M n a u

def good (T : S.lang.Theory) : Set (NatModel T) :=
  {M | F.cofinal M ∧ ∀ n, ∃ u, F.chosen M n u}

abbrev Domain (T : S.lang.Theory) := ↥(F.good T)

noncomputable def input (M : F.Domain T) : Tables S.lang := tables M.val

noncomputable def path (M : F.Domain T) (n : ℕ) : ℕ := Nat.find (M.property.2 n)

theorem path_spec (M : F.Domain T) (n : ℕ) : F.chosen M.val n (F.path M n) :=
  Nat.find_spec (M.property.2 n)

theorem point_mem {M : NatModel T} {n k a} (ha : F.projected M n k a) :
    S.member M.val (F.point n) a := by
  cases k <;> rw [projected] at ha <;> exact ha.1

section Measurable

variable [Countable S.Idx] [∀ n, Countable (S.symbol n)]

theorem measurable_cofinal : Measurable (fun M : NatModel T => F.cofinal M) := by
  exact Measurable.forall fun a => (member_measurable F.value a).imp
    (Measurable.exists fun n => Measurable.exists fun b =>
      (member_measurable F.value b).and
        ((holds_measurable (F.cut n) (fun _ => b)).and (holds_measurable F.lt (pair a b))))

theorem measurable_projected (n k a : ℕ) :
    Measurable (fun M : NatModel T => F.projected M n k a) := by
  induction k generalizing n a with
  | zero =>
    apply (member_measurable (F.point n) a).and
    cases n with
    | zero => exact measurable_const
    | succ j => exact holds_measurable (F.mark j) (fun _ => a)
  | succ k ih =>
    exact (member_measurable (F.point n) a).and (Measurable.exists fun b =>
      (holds_measurable (F.proj n) (pair b a)).and (ih (n+1) b))

theorem measurable_rep (n a : ℕ) : Measurable (fun M : NatModel T => F.rep M n a) :=
  Measurable.forall fun k => F.measurable_projected n k a

theorem measurable_chosen (n u : ℕ) : Measurable (fun M : NatModel T => F.chosen M n u) :=
  by
    refine (member_measurable (F.node n) u).and (Measurable.exists fun a =>
      (F.measurable_rep n a).and ?_)
    cases n with
    | zero => exact measurable_const
    | succ j => exact holds_measurable (F.lab j) (pair a u)

theorem measurable_good (T : S.lang.Theory) : MeasurableSet (F.good T) :=
  (F.measurable_cofinal.and
    (Measurable.forall fun n => Measurable.exists fun u => F.measurable_chosen n u)).setOf

theorem input_embedding (T : S.lang.Theory) :
    MeasurableEmbedding (F.input (T := T)) :=
  (model_embedding T).comp (MeasurableEmbedding.subtype_coe (F.measurable_good T))

theorem path_coord (n : ℕ) : Measurable (fun M : F.Domain T => F.path M n) := by
  apply measurable_find
  exact fun a => ((F.measurable_chosen n a).comp measurable_subtype_coe).setOf

theorem path_measurable (T : S.lang.Theory) : Measurable (F.path (T := T)) :=
  Measurable.of_eval fun n => F.path_coord n

/-- A graph predicate evaluated at a varying node of the recovered path. -/
theorem at_path (n : ℕ) (p : NatModel T → ℕ → Prop)
    (hp : ∀ u, Measurable (fun M => p M u)) :
    Measurable (fun M : F.Domain T => p M.val (F.path M n)) := by
  have h : Measurable (fun z : NatModel T × ℕ => p z.1 z.2) :=
    measurable_from_prod_countable_left hp
  exact h.comp (measurable_subtype_coe.prodMk (F.path_coord n))

end Measurable

section Correct

open Recovery

variable {M : NatModel T} {V : Type} [LE V] [LT V] {inf : V}
  {X A : ℕ → Type} {π : ∀ n, X (n+1) → X n} {prec : ℕ → V}
  {U : Tower π A inf}

/-- A comparison at a single presentation. Its sorts may have arbitrary
countable carriers. All conditions concern individual graph entries, not
their limits or the correctness of the recovered path. -/
structure Interprets (M : NatModel T) (D : Row U prec) where
  values : {v : V // v < inf} ≃ S.Carrier M.val F.value
  points : ∀ n, A n ≃ S.Carrier M.val (F.point n)
  nodes : ∀ n, X n ≃ S.Carrier M.val (F.node n)
  order : ∀ v w, S.holds M.val F.lt (pair (values v) (values w)) ↔ v.val < w.val
  threshold : ∀ n v, S.holds M.val (F.cut n) (fun _ => values v) ↔ v.val = prec n
  marks : ∀ n a, F.marked M n (points n a) ↔ D.C n 0 a
  projection : ∀ n a b, S.holds M.val (F.proj n) (pair (points (n+1) a) (points n b)) ↔
    U.p n a = b
  labels : ∀ n a l, F.labelled M n (points n a) (nodes n l) ↔
    U.lab n a = l
  parents : ∀ n l b, S.holds M.val (F.parent n) (pair (nodes (n+1) l) (nodes n b)) ↔
    π n l = b

namespace Interprets

variable {F} {D : Row U prec} (h : F.Interprets M D)
include h

theorem cofinal_iff : F.cofinal M ↔ Cofinal inf prec := by
  constructor
  · intro hc v hv
    let a : {v : V // v < inf} := ⟨v,hv⟩
    obtain ⟨n,b,hb,ht,hl⟩ := hc (h.values a) (h.values a).property
    obtain ⟨w,hw⟩ := h.values.surjective ⟨b,hb⟩
    have e : w.val = prec n := (h.threshold n w).mp (by rw [hw]; exact ht)
    exact ⟨n, e ▸ (h.order a w).mp (by rw [hw]; exact hl)⟩
  · intro hc a ha
    obtain ⟨v,hv⟩ := h.values.surjective ⟨a,ha⟩
    obtain ⟨n,hn⟩ := hc v v.property
    let w : {v : V // v < inf} := ⟨prec n,D.finite n⟩
    refine ⟨n,h.values w,(h.values w).property,(h.threshold n w).mpr rfl,?_⟩
    have hh := (h.order v w).mpr hn
    rw [hv] at hh
    exact hh

theorem projected_iff (n k : ℕ) (a : A n) :
    F.projected M n k (h.points n a) ↔ D.C n k a := by
  induction k generalizing n with
  | zero => rw [projected, and_iff_right (h.points n a).property,h.marks]
  | succ k ih =>
    rw [projected, and_iff_right (h.points n a).property, D.step]
    constructor
    · rintro ⟨b,hba,hb⟩
      obtain ⟨c,hc⟩ := (h.points (n+1)).surjective ⟨b,F.point_mem hb⟩
      refine ⟨c,(h.projection n c a).mp ?_, (ih (n+1) c).mp ?_⟩
      · rw [hc]; exact hba
      · rw [hc]; exact hb
    · rintro ⟨c,hca,hc⟩
      exact ⟨_,(h.projection n c a).mpr hca,(ih (n+1) c).mpr hc⟩

theorem rep_iff (n : ℕ) (a : A n) : F.rep M n (h.points n a) ↔ D.Rep n a :=
  forall_congr' fun k => h.projected_iff n k a

theorem chosen_iff (n : ℕ) (l : X n) :
    F.chosen M n (h.nodes n l) ↔ ∃ a, D.Rep n a ∧ U.lab n a = l := by
  rw [chosen, and_iff_right (h.nodes n l).property]
  constructor
  · rintro ⟨a,ha,hl⟩
    obtain ⟨b,hb⟩ := (h.points n).surjective ⟨a,F.point_mem (ha 0)⟩
    refine ⟨b,(h.rep_iff n b).mp ?_,(h.labels n b l).mp ?_⟩
    · rw [hb]; exact ha
    · rw [hb]; exact hl
  · rintro ⟨a,ha,hl⟩
    exact ⟨_,(h.rep_iff n a).mpr ha,(h.labels n a l).mpr hl⟩

theorem good_iff : M ∈ F.good T ↔ Cofinal inf prec ∧ ∀ n, D.Realized n := by
  constructor
  · rintro ⟨hc,ha⟩
    refine ⟨h.cofinal_iff.mp hc,?_⟩
    intro n
    obtain ⟨u,hu⟩ := ha n
    obtain ⟨l,hl⟩ := (h.nodes n).surjective ⟨u,hu.1⟩
    obtain ⟨a,hb,_⟩ := (h.chosen_iff n l).mp (by rw [hl]; exact hu)
    exact ⟨a,hb⟩
  · rintro ⟨hc,ha⟩
    refine ⟨h.cofinal_iff.mpr hc,?_⟩
    intro n
    obtain ⟨a,hb⟩ := ha n
    exact ⟨_,(h.chosen_iff n (U.lab n a)).mpr ⟨a,hb,rfl⟩⟩

theorem missed_iff : M ∉ F.good T ↔ D.Exceptional := by
  rw [h.good_iff]
  exact not_and

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

theorem path_eq (hm : M ∈ F.good T) {u : ∀ n, X n} (hu : D.Reads u) (n : ℕ) :
    F.path ⟨M,hm⟩ n = (h.nodes n (u n)).val := by
  let z : F.Domain T := ⟨M,hm⟩
  have hs := F.path_spec z n
  obtain ⟨l,hl⟩ := (h.nodes n).surjective ⟨F.path z n,hs.1⟩
  obtain ⟨a,ha,he⟩ := (h.chosen_iff n l).mp (by rw [hl]; exact hs)
  obtain ⟨b,hb,hb'⟩ := hu n
  have e : l = u n := he.symm.trans (by rw [D.unique (h.cofinal_iff.mp hm.1) ha hb]; exact hb')
  rw [← e,hl]

theorem parent_path (hm : M ∈ F.good T) (n : ℕ) :
    S.holds M.val (F.parent n)
      (pair (F.path ⟨M,hm⟩ (n+1)) (F.path ⟨M,hm⟩ n)) := by
  obtain ⟨a,_,ha,hp⟩ := D.recover (h.good_iff.mp hm).1 (h.good_iff.mp hm).2
  have hu : D.Reads (fun n => U.lab n (a n)) := fun i => ⟨_,ha i,rfl⟩
  rw [h.path_eq hm hu,h.path_eq hm hu]
  exact (h.parents _ _ _).mpr (hp n)

end Interprets
end Correct
end RowSymbols
end Transfer.Sorted.Signature

