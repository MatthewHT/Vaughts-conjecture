/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BallIso
import Transfer.Recovery
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Countable.Basic

/-!
# Existence of a countable labelled level

Use a finite set of triples (similarity, label, auxiliary integer) in
each fiber. The fiber similarity is the first similarity at which
membership differs. Inserting a triple with a fresh integer separates a
point from a finite list of open balls. Inserting the desired label
strictly above all existing coordinates ensures density.
-/

namespace Audit.Balls
namespace Model
open Finset
open scoped Classical
noncomputable section

variable {V A D L : Type} [LinearOrder V] {inf : V}

abbrev Coord (inf : V) (L : Type) := {s : V // s < inf} × L × Nat
abbrev Point (inf : V) (L : Type) := Finset (Coord inf L)

def height (w : Coord inf L) : V := w.1.val


theorem countablePoint [Countable V] [Countable L] : Countable (Point inf L) := by
  let code : (Σ n, Fin n → Coord inf L) → Point inf L :=
    fun p => (List.ofFn p.2).toFinset
  have onto : Function.Surjective code := by
    intro s
    refine ⟨⟨s.toList.length,s.toList.get⟩, ?_⟩
    change (List.ofFn (fun i : Fin s.toList.length => s.toList[i.val])).toFinset = s
    rw [List.ofFn_getElem, Finset.toList_toFinset]
  have : Countable (Coord inf L) := by unfold Coord; infer_instance
  have (n : Nat) : Countable (Fin n → Coord inf L) := by
    induction n with
    | zero => infer_instance
    | succ n ih =>
      exact Countable.of_equiv (Coord inf L × (Fin n → Coord inf L)) (Fin.consEquiv fun _ => Coord inf L)
  exact onto.countable

variable (x y : Point inf L)

def differences : Finset V :=
  insert inf (((x ∪ y).filter (fun w => ¬ (w ∈ x ↔ w ∈ y))).image height)

theorem diag_mem : inf ∈ differences x y := by
  simp [differences]

def v : V := (differences x y).min' ⟨inf,diag_mem x y⟩

theorem le_v (s : V) :
    s ≤ v x y ↔ s ≤ inf ∧ ∀ w, height w < s → (w ∈ x ↔ w ∈ y) := by
  constructor
  · intro h
    refine ⟨le_trans h (min'_le _ _ (diag_mem x y)), ?_⟩
    intro w hw
    by_contra ne
    have hu : w ∈ x ∪ y := by
      rw [mem_union]
      by_cases h : w ∈ x
      · exact Or.inl h
      · exact Or.inr (by by_contra k; exact ne (by simp [h,k]))
    have hm : height w ∈ differences x y :=
      mem_insert_of_mem (mem_image.mpr ⟨w,mem_filter.mpr ⟨hu,ne⟩,rfl⟩)
    exact (not_lt_of_ge (le_trans h (min'_le _ _ hm))) hw
  · rintro ⟨h,agree⟩
    apply le_min'
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      exact not_lt.mp (fun low => (mem_filter.mp hw).2 (agree w low))

theorem diag : v x x = inf := by
  apply le_antisymm
  · exact ((le_v x x _).mp le_rfl).1
  · exact (le_v x x _).mpr ⟨le_rfl,fun _ _ => Iff.rfl⟩

theorem sym : v x y = v y x := by
  have symm (x y : Point inf L) : v x y ≤ v y x := by
    obtain ⟨h,agree⟩ := (le_v x y _).mp le_rfl
    exact (le_v y x _).mpr ⟨h, fun w hw => (agree w hw).symm⟩
  exact le_antisymm (symm _ _) (symm _ _)

theorem off {x y : Point inf L} (ne : x ≠ y) : v x y < inf := by
  by_contra! h
  apply ne
  ext w
  exact ((le_v x y _).mp h).2 w w.1.property

theorem via {x y z : Point inf L} {s : V} (h : s ≤ v x y) (k : s ≤ v y z) :
    s ≤ v x z := by
  obtain ⟨hs,hxy⟩ := (le_v x y s).mp h
  obtain ⟨_,hyz⟩ := (le_v y z s).mp k
  exact (le_v x z s).mpr ⟨hs, fun w hw => (hxy w hw).trans (hyz w hw)⟩

variable (R : Ultra D inf)

def product (R : Ultra D inf) (L : Type) : Ultra (D × Point inf L) inf where
  v a b := min (R.v a.1 b.1) (v a.2 b.2)
  sym a b := by rw [R.sym, sym]
  diag a := by rw [R.diag, diag, min_self]
  off := by
    intro a b h
    by_cases he : a.1 = b.1
    · exact lt_of_le_of_lt (min_le_right _ _) (off (fun h2 => h (Prod.ext he h2)))
    · exact lt_of_le_of_lt (min_le_left _ _) (R.off he)
  via := by
    intro a b c s h k
    obtain ⟨h1,h2⟩ := le_min_iff.mp h
    obtain ⟨k1,k2⟩ := le_min_iff.mp k
    exact le_min (R.via h1 k1) (via h2 k2)

theorem inserted (w : Coord inf L) : height w ≤ v (insert w x) x := by
  apply (le_v _ _ _).mpr
  refine ⟨le_of_lt w.1.property, ?_⟩
  intro z hz
  have ne : z ≠ w := fun eq => (lt_irrefl _) (eq ▸ hz)
  simp [ne]

theorem separated {w : Coord inf L} (h : w ∉ y) : v (insert w x) y ≤ height w := by
  apply not_lt.mp
  intro low
  have e := ((le_v (insert w x) y _).mp le_rfl).2 w low
  exact h (e.mp (mem_insert_self _ _))

theorem fresh (xs : List (D × Point inf L)) :
    ∃ n : Nat, ∀ x ∈ xs, ∀ w ∈ x.2, w.2.2 < n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, old⟩ := ih
    by_cases hx : x.2.Nonempty
    · obtain ⟨w,_,hw⟩ := x.2.exists_max_image (fun w => w.2.2) hx
      refine ⟨max (w.2.2+1) n, List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · intro u hu
        exact lt_of_le_of_lt (hw _ hu) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      · intro z hz u hu
        exact lt_of_lt_of_le (old z hz u hu) (le_max_right _ _)
    · exact ⟨n,List.forall_mem_cons.mpr ⟨fun w hw => False.elim (hx ⟨w,hw⟩),old⟩⟩

theorem fibers [Nonempty L] : Fibers (product R L) R Prod.fst := by
  constructor
  · intro s c d hs h
    refine ⟨(d,c.2),rfl,le_min h ?_⟩
    rw [diag]
    exact le_of_lt hs
  · intro s hs c xs _
    obtain ⟨n,hn⟩ := fresh xs
    let w : Coord inf L := (⟨s,hs⟩,Classical.choice ‹Nonempty L›,n)
    refine ⟨(c.1, insert w c.2), rfl, le_min ?_ (inserted c.2 w), ?_⟩
    · rw [R.diag]
      exact le_of_lt hs
    · intro z hz
      exact le_trans (min_le_right _ _) (separated c.2 z.2 (w := w)
        (fun h => (lt_irrefl n) (hn z hz w h)))

def TopLabel (x : Point inf L) (z : L) : Prop :=
  ∃ w ∈ x, w.2.1 = z ∧ ∀ u ∈ x, u ≠ w → height u < height w

theorem topLabel_unique {x : Point inf L} {z z' : L}
    (hz : TopLabel x z) (hz' : TopLabel x z') : z = z' := by
  obtain ⟨w,hw,rfl,h⟩ := hz
  obtain ⟨u,hu,rfl,k⟩ := hz'
  by_cases e : w = u
  · rw [e]
  · exact False.elim ((not_lt_of_ge (le_of_lt (h u hu (Ne.symm e)))) (k w hw e))

theorem topLabel_exists (higher : ∀ s, s < inf → ∃ t, s < t ∧ t < inf)
    (x : Point inf L) {s : V} (hs : s < inf) (z : L) :
    ∃ y, s < v y x ∧ TopLabel y z := by
  have bound : ∃ t, t < inf ∧ s < t ∧ ∀ u ∈ x, height u < t := by
    by_cases hx : x.Nonempty
    · obtain ⟨u,_,h⟩ := x.exists_max_image height hx
      obtain ⟨t,ht,lt⟩ := higher _ (max_lt hs u.1.property)
      exact ⟨t,lt,lt_of_le_of_lt (le_max_left _ _) ht,
        fun w hw => lt_of_le_of_lt (le_trans (h w hw) (le_max_right _ _)) ht⟩
    · obtain ⟨t,ht,lt⟩ := higher _ hs
      exact ⟨t,lt,ht, fun u hu => False.elim (hx ⟨u,hu⟩)⟩
  obtain ⟨t, lt, ht, all⟩ := bound
  let w : Coord inf L := (⟨t,lt⟩,z,0)
  refine ⟨insert w x, lt_of_lt_of_le ht (inserted _ w), w, mem_insert_self _ _, rfl, ?_⟩
  intro u hu ne
  exact all u ((mem_insert.mp hu).resolve_left ne)

variable (allowed : D → L → Prop) (hasLabel : ∀ d, ∃ z, allowed d z)

include hasLabel in
theorem tag (a : D × Point inf L) :
    ∃ z, allowed a.1 z ∧ ∀ z', allowed a.1 z' → TopLabel a.2 z' → z = z' := by
  by_cases h : ∃ z, allowed a.1 z ∧ TopLabel a.2 z
  · obtain ⟨z, hz, ht⟩ := h
    exact ⟨z,hz,fun _ _ htop => topLabel_unique ht htop⟩
  · obtain ⟨z, hz⟩ := hasLabel a.1
    exact ⟨z,hz,fun _ hz' ht => False.elim (h ⟨_,hz',ht⟩)⟩

/-- Existence of the next level over any previously constructed one. -/
theorem exists_level [Nonempty D] (higher : ∀ s, s < inf → ∃ t, s < t ∧ t < inf)
    (admissible : ∀ d, ∃ z, allowed d z) :
    ∃ l, Level (product R L) R Prod.fst l allowed := by
  have : Nonempty L := ⟨(admissible (Classical.choice ‹Nonempty D›)).choose⟩
  let l := fun a => (tag (inf := inf) allowed admissible a).choose
  have spec := fun a => (tag (inf := inf) allowed admissible a).choose_spec
  refine ⟨l, fun d => ⟨(d,∅),rfl⟩, fun _ _ => min_le_left _ _, fibers R,
    fun a => (spec a).1, ?_⟩
  intro d z hz s hs a ha
  change a.1 = d at ha
  subst d
  obtain ⟨y, hy, ht⟩ := topLabel_exists higher a.2 hs z
  refine ⟨(a.1,y),rfl,lt_min ?_ hy,(spec (a.1,y)).2 z hz ht⟩
  rw [R.diag]
  exact hs

end
end Model
end Audit.Balls

namespace Transfer.Recovery
open Audit.Balls Audit.Balls.Model

noncomputable section

variable {V : Type} [LinearOrder V] {inf : V}
  {X : Nat → Type} {π : ∀ n, X (n+1) → X n} {t : Nat → V}

/-- Taking a fresh product at each level fixes all carrier types in advance. -/
def Carrier (inf : V) (X : Nat → Type) : Nat → Type
  | 0 => Unit
  | n+1 => Carrier inf X n × Point inf (X (n+1))

theorem populated (n : Nat) : Nonempty (Carrier inf X n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih => exact ⟨(Classical.choice ih,∅)⟩

theorem smallCarrier [Countable V] [∀ n, Countable (X n)] (n : Nat) :
    Countable (Carrier inf X n) := by
  induction n with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ n ih =>
    have : Countable (Point inf (X (n+1))) := countablePoint
    exact inferInstanceAs (Countable (Carrier inf X n × Point inf (X (n+1))))

def sim (inf : V) (X : Nat → Type) : ∀ n, Ultra (Carrier inf X n) inf
  | 0 => ⟨fun _ _ => inf, fun _ _ => rfl, fun _ => rfl,
      fun {a b} h => False.elim (h (Subsingleton.elim (α := Unit) a b)),
      fun h _ => h⟩
  | n+1 => product (sim inf X n) (X (n+1))

/-- The parent map on every label sort is onto. At the root there is
just one possible label. These are the only hypotheses on the tree. -/
theorem towerExists (higher : ∀ s, s < inf → ∃ t, s < t ∧ t < inf)
    (root : X 0) (trivial : ∀ x : X 0, root = x)
    (onto : ∀ n, Function.Surjective (π n)) :
    Nonempty (Tower π (Carrier inf X) inf) := by
  let State (n : Nat) := Carrier inf X n → X n
  have extend (n : Nat) (f : State n) : ∃ g : State (n+1),
      Level (sim inf X (n+1)) (sim inf X n) Prod.fst g
        (fun d z => π n z = f d) := by
    have : Nonempty (Carrier inf X n) := populated _
    exact exists_level (sim inf X n) (fun d z => π n z = f d) higher
      (fun d => onto n (f d))
  let lab : ∀ n, State n := Nat.rec (motive := State) (fun _ => root)
    (fun n f => (extend n f).choose)
  have spec (n : Nat) : Level (sim inf X (n+1)) (sim inf X n) Prod.fst
      (lab (n+1)) (fun d z => π n z = lab n d) :=
    (extend n (lab n)).choose_spec
  exact ⟨⟨sim inf X, fun _ => Prod.fst, lab, (), fun a => Subsingleton.elim (α := Unit) a (),
    trivial, fun n => (spec n).admissible, fun n => (spec n).onto,
    fun n => (spec n).nondecrease, fun n => (spec n).fibers, fun n => (spec n).dense⟩⟩

/-- Section 6, existence. One countable tower over the given label tree
supports a choice of marked balls reading any prescribed infinite path. -/
theorem countableTower [Countable V] [∀ n, Countable (X n)]
    (higher : ∀ s, s < inf → ∃ t, s < t ∧ t < inf)
    (root : X 0) (trivial : ∀ x : X 0, root = x)
    (onto : ∀ n, Function.Surjective (π n))
    (finite : ∀ n, t n < inf) (mono : ∀ {i j}, i ≤ j → t i ≤ t j) :
    ∃ (A : Nat → Type) (S : Tower π A inf), (∀ n, Countable (A n)) ∧
      ∀ u, Path π u → ∃ D : Row S t, D.Reads u := by
  obtain ⟨S⟩ := towerExists higher root trivial onto
  exact ⟨Carrier inf X, S, smallCarrier, Row.encode S finite mono⟩

end
end Transfer.Recovery
