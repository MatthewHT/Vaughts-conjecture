/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
# Attaching a finite copy under a new greatest vertex

These checks concern joins, distances and termination in Lemma 2.2.
The join proof uses the non-strict order including the top s. The
distance proof uses strict comparisons among vertices below s.
The top s is implicit. The old type includes the formal bottom *.
The fresh type contains just the vertices outside the identified ideal.
An old vertex strictly below a fresh one must lie at or below the
identification vertex t. This includes the empty identification, t = *.

We assume the old and fresh strict comparisons, a list covering the
fresh vertices of length at most m, and a chain of length at least 2m
from t. The proof does not need a choice of longest chain in the new
order. It compares every new chain with an old one. The queue proof
allows arbitrary finite branching and arbitrary choices of which demand
to process. It assumes all new demands arise over fresh vertices and
have the size bound proved in the first part.

Constructing the identified poset and the labelled copies, and verifying
that unchanged labels and ideals preserve the list of old demands,
remain separate mathematical arguments.
-/

namespace Audit.Attachments

variable {α β : Type}

/-! ## Joins in the union

The two sides exclude s. Each is downward closed with joins for
bounded pairs. Their intersection can be empty. When it is a principal
ideal its greatest vertex supplies the directedness hypothesis below.
Only transitivity of the glued non-strict order is needed here.
-/

def Upper (le : α → α → Prop) (x y z : α) := le x z ∧ le y z

def HasJoin (le : α → α → Prop) (x y : α) :=
  ∃ j, Upper le x y j ∧ ∀ w, Upper le x y w → le j w

structure Side (le : α → α → Prop) (L : α → Prop) : Prop where
  down : ∀ {u v}, L v → le u v → L u
  joins : ∀ {x y z}, L z → Upper le x y z →
    ∃ j, L j ∧ Upper le x y j ∧ ∀ w, L w → Upper le x y w → le j w

def Overlap (le : α → α → Prop) (L H : α → Prop) :=
  ∀ x y, L x → H x → L y → H y → ∃ u, L u ∧ H u ∧ Upper le x y u

section Joins

variable {le : α → α → Prop} {L H : α → Prop} {s : α}

private theorem from_side (tr : ∀ {x y z}, le x y → le y z → le x z)
    (top : ∀ x, le x s) (cover : ∀ z, z = s ∨ L z ∨ H z)
    (left : Side le L) (right : Side le H) (both : Overlap le L H)
    {x y z : α} (lz : L z) (uz : Upper le x y z) : HasJoin le x y := by
  obtain ⟨j, _, uj, least⟩ := left.joins lz uz
  refine ⟨j, uj, ?_⟩
  intro w uw
  rcases cover w with eq | lw | hw
  · rw [eq]
    exact top _
  · exact least w lw uw
  · obtain ⟨u, lu, hu, uu⟩ := both x y
      (left.down lz uz.1) (right.down hw uw.1)
      (left.down lz uz.2) (right.down hw uw.2)
    obtain ⟨k, _, uk, least'⟩ := right.joins hw uw
    have lk := left.down lu (least' u hu uu)
    exact tr (least k lk uk) (least' w hw uw)

/-- A pair with no proper upper bound has the new top as join.
Any other pair has a join computed in a side containing a bound. -/
theorem joins_after_gluing (tr : ∀ {x y z}, le x y → le y z → le x z)
    (top : ∀ x, le x s) (cover : ∀ z, z = s ∨ L z ∨ H z)
    (left : Side le L) (right : Side le H) (both : Overlap le L H)
    (x y : α) : HasJoin le x y := by
  by_cases ex : ∃ z, z ≠ s ∧ Upper le x y z
  · obtain ⟨z, ne, uz⟩ := ex
    rcases cover z with eq | lz | hz
    · exact False.elim (ne eq)
    · exact from_side (le := le) tr top cover left right both lz uz
    · have swap : Overlap le H L := by
        intro a b ha la hb lb
        obtain ⟨u, lu, hu, uu⟩ := both a b la ha lb hb
        exact ⟨u, hu, lu, uu⟩
      exact from_side (le := le) tr top (fun w => (cover w).imp_right Or.symm)
        right left swap hz uz
  · refine ⟨s, ⟨top x, top y⟩, ?_⟩
    intro w uw
    have eq : w = s := by
      apply Classical.byContradiction
      intro ne
      exact ex ⟨w, ne, uw⟩
    rw [eq]
    exact top s

end Joins

/-! ## Chain lengths -/

/-- Number of strict steps, counting the final step to s. -/
inductive Steps (R : α → α → Prop) : α → Nat → Prop where
  | last (x : α) : Steps R x 1
  | cons {x y : α} {n : Nat} (xy : R x y) (tail : Steps R y n) :
      Steps R x (n+1)

def Longest (R : α → α → Prop) (x : α) (n : Nat) : Prop :=
  Steps R x n ∧ ∀ k, Steps R x k → k ≤ n

/-- Only upward crossings are allowed from old to fresh. -/
def glue (R : α → α → Prop) (S : β → β → Prop) (C : α → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | .inl x, .inl y => R x y
  | .inl x, .inr y => C x y
  | .inr x, .inr y => S x y
  | .inr _, .inl _ => False

variable {R : α → α → Prop} {S : β → β → Prop} {C : α → β → Prop}

/-- A list covering the upward cone bounds the length of any chain.
Repeated entries in the list are harmless. -/
theorem cone_bound (irr : ∀ x, ¬ S x x)
    (tr : ∀ {x y z}, S x y → S y z → S x z)
    {x : β} {n : Nat} (p : Steps S x n)
    (xs : List β) (covers : ∀ y, y = x ∨ S x y → y ∈ xs) :
    n ≤ xs.length := by
  classical
  induction p generalizing xs with
  | last x =>
    have hx := covers x (.inl rfl)
    cases xs with
    | nil => simp at hx
    | cons => simp
  | @cons x y n xy _ ih =>
    have hx := covers x (.inl rfl)
    have aux : ∀ z, z = y ∨ S y z → z ∈ xs.erase x := by
      intro z hz
      have xz : S x z := by
        rcases hz with rfl | yz
        · exact xy
        · exact tr xy yz
      have ne : z ≠ x := by
        intro eq
        subst z
        exact irr x xz
      exact (List.mem_erase_of_ne ne).mpr (covers z (.inr xz))
    have h := ih (xs.erase x) aux
    rw [List.length_erase_of_mem hx] at h
    have pos : 0 < xs.length := List.length_pos_of_mem hx
    omega

structure Attachment (R : α → α → Prop) (S : β → β → Prop)
    (C : α → β → Prop) (t : α) (m : Nat) where
  fresh : List β
  covers : ∀ b, b ∈ fresh
  small : fresh.length ≤ m
  positive : 0 < m
  irr : ∀ b, ¬ S b b
  tr : ∀ {x y z}, S x y → S y z → S x z
  crossing : ∀ a b, C a b → a = t ∨ R a t
  distance : ∃ k, Steps R t k ∧ 2*m ≤ k

variable {t : α} {m : Nat}

theorem old_chain {x : α} {n : Nat} (p : Steps R x n) :
    Steps (glue R S C) (.inl x) n := by
  induction p with
  | last => exact .last _
  | @cons x y n xy _ ih =>
    exact @Steps.cons (α ⊕ β) (glue R S C) (.inl x) (.inl y) n xy ih

/-- An old starting point admits an old chain at least as long.
A fresh starting point can only visit fresh vertices before s. -/
theorem compare_chains (A : Attachment R S C t m)
    {z : α ⊕ β} {n : Nat} (p : Steps (glue R S C) z n) :
    match z with
    | .inl a => ∃ k, Steps R a k ∧ n ≤ k
    | .inr b => Steps S b n := by
  induction p with
  | last z =>
    cases z with
    | inl x => exact ⟨1, .last x, Nat.le_refl _⟩
    | inr x => exact Steps.last x
  | @cons x y n xy _ ih =>
    cases x with
    | inr b =>
      cases y with
      | inl => exact False.elim xy
      | inr c => exact Steps.cons xy ih
    | inl a =>
      cases y with
      | inl a' =>
        obtain ⟨k, q, hn⟩ := ih
        exact ⟨k+1, .cons xy q, Nat.succ_le_succ hn⟩
      | inr b =>
        have bound := cone_bound A.irr A.tr (x := b) (n := n) ih A.fresh
          (fun u _ => A.covers u)
        obtain ⟨k, q, hk⟩ := A.distance
        have hlen := A.small
        have hm := A.positive
        rcases A.crossing a b xy with rfl | at'
        · exact ⟨k, q, by omega⟩
        · exact ⟨k+1, .cons at' q, by omega⟩

/-- This applies also to the formal bottom and hence to the height of s. -/
theorem old_distance_unchanged (A : Attachment R S C t m)
    {a : α} {n : Nat} (d : Longest R a n) :
    Longest (glue R S C) (.inl a) n := by
  refine ⟨old_chain d.1, ?_⟩
  intro k p
  obtain ⟨l, q, h⟩ := compare_chains A p
  exact Nat.le_trans h (d.2 l q)

theorem fresh_chain_bound (A : Attachment R S C t m)
    {b : β} {n : Nat} (p : Steps (glue R S C) (.inr b) n) :
    n ≤ m := by
  have q : Steps S b n := compare_chains A p
  exact Nat.le_trans (cone_bound A.irr A.tr q A.fresh
    (fun u _ => A.covers u)) A.small

theorem fresh_demand_bound (A : Attachment R S C t m)
    {b : β} {n r : Nat} (p : Steps (glue R S C) (.inr b) n)
    (pos : 0 < r) (allowed : 2*r ≤ n) : 2*r ≤ m ∧ r < m := by
  have h := fresh_chain_bound A p
  omega

/-! ## The work list

A demand may contain any auxiliary data. A step replaces any single
demand by a finite list of new demands. The rest of the list is left
unchanged. There is no bound on the number of new demands.
-/

variable {D : Type} {size : D → Nat}

inductive Step (size : D → Nat) : List D → List D → Prop where
  | serve {d : D} {children tail : List D}
      (smaller : ∀ e ∈ children, 0 < size e ∧ 2 * size e ≤ size d) :
      Step size (children ++ tail) (d :: tail)
  | skip {d : D} {after before : List D} (h : Step size after before) :
      Step size (d :: after) (d :: before)

private theorem split_step {xs ys zs : List D} (h : Step size zs (xs ++ ys)) :
    (∃ xs', Step size xs' xs ∧ zs = xs' ++ ys) ∨
    (∃ ys', Step size ys' ys ∧ zs = xs ++ ys') := by
  induction xs generalizing zs with
  | nil => exact .inr ⟨zs, h, rfl⟩
  | cons x xs ih =>
    cases h with
    | serve smaller => exact .inl ⟨_, .serve smaller, by simp⟩
    | skip step =>
      rcases ih step with ⟨xs', h', rfl⟩ | ⟨ys', h', rfl⟩
      · exact .inl ⟨_, .skip h', rfl⟩
      · exact .inr ⟨_, h', rfl⟩

private theorem append_acc {xs ys : List D}
    (hx : Acc (Step size) xs) (hy : Acc (Step size) ys) :
    Acc (Step size) (xs ++ ys) := by
  induction hx generalizing ys with
  | intro xs _ ix =>
    induction hy with
    | intro ys sy iy =>
      constructor
      intro zs hz
      rcases split_step hz with ⟨xs', h', rfl⟩ | ⟨ys', h', rfl⟩
      · exact ix xs' h' (.intro ys sy)
      · exact iy ys' h'

private theorem list_acc (xs : List D)
    (one : ∀ d ∈ xs, Acc (Step size) [d]) : Acc (Step size) xs := by
  induction xs with
  | nil => exact .intro [] (by intro _ h; cases h)
  | cons x xs ih =>
    exact append_acc (one x (by simp)) (ih (fun d hd => one d (by simp [hd])))

private theorem singleton_acc (d : D) : Acc (Step size) [d] := by
  induction d using WellFounded.induction (measure size).wf with
  | h d ih =>
    constructor
    intro zs h
    cases h with
    | serve smaller =>
      rw [List.append_nil]
      apply list_acc
      intro e he
      apply ih e
      change size e < size d
      obtain ⟨hp, hm⟩ := smaller e he
      omega
    | skip impossible => cases impossible

/-- No infinite sequence of attachments is possible, even with an
arbitrary service order. Every nonempty queue admits a step, for
instance serving its head with no new demands. -/
theorem queue_terminates (size : D → Nat) : WellFounded (Step size) :=
  ⟨fun xs => list_acc xs (fun d _ => singleton_acc d)⟩

private theorem prepend_step (front : List D) {xs ys : List D}
    (h : Step size xs ys) : Step size (front ++ xs) (front ++ ys) := by
  induction front with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

/-- Each service may use a different pair of vertex types and a different
attachment. Each new demand has a fresh base with a chain witnessing
the numerical eligibility condition. No direct inequality between the
size of a new demand and the size just served is assumed here. -/
def Process (size : D → Nat) (after before : List D) : Prop :=
  ∃ (front back : List D) (d : D) (children : List D),
    before = front ++ (d :: back) ∧ after = front ++ (children ++ back) ∧
    ∃ (U V : Type) (O : U → U → Prop) (F : V → V → Prop)
      (cross : U → V → Prop) (base : U),
      Nonempty (Attachment O F cross base (size d)) ∧
      ∀ e ∈ children, ∃ (v : V) (k : Nat),
        Steps (glue O F cross) (.inr v) k ∧ 0 < size e ∧ 2 * size e ≤ k

theorem process_step {after before : List D} (h : Process size after before) :
    Step size after before := by
  obtain ⟨front, back, d, children, rfl, rfl, U, V, O, F, cross, base, ⟨A⟩, hc⟩ := h
  apply prepend_step
  apply Step.serve
  intro e he
  obtain ⟨v, k, p, pos, eligible⟩ := hc e he
  exact ⟨pos, (fresh_demand_bound A p pos eligible).1⟩

theorem no_infinite_attachments (size : D → Nat) (queues : Nat → List D)
    (run : ∀ i, Process size (queues (i+1)) (queues i)) : False := by
  have stop : ∀ xs, Acc (Step size) xs → ∀ i, xs = queues i → False := by
    intro xs acc
    induction acc with
    | intro xs _ ih =>
      intro i hi
      subst xs
      exact ih (queues (i+1)) (process_step (run i)) (i+1) rfl
  exact stop _ ((queue_terminates size).apply (queues 0)) 0 rfl

#print axioms joins_after_gluing
#print axioms old_distance_unchanged
#print axioms fresh_demand_bound
#print axioms queue_terminates
#print axioms no_infinite_attachments

end Audit.Attachments
