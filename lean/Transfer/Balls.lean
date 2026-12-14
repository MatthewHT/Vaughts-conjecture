/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
One-point moves in Section 6 of vaught_finitary_transfer.tex.

Identify the value orders and the downstairs spaces by the already chosen
isomorphisms. V includes the top value inf. A and B are the upstairs
spaces and D is the common downstairs space. A label is represented by
the predicate Good on B for the desired new label. Its density is needed
only in the fiber of the desired projection. The finite match is a list
of pairs. The proof allows repetitions.

The results below are finite extension theorems. They do not construct
the countable back-and-forth or prove the other sections of the paper.
-/

namespace Audit.Balls
open Std

variable {V A B D : Type} [LE V] [LT V] [IsLinearOrder V] [LawfulOrderLT V]

/-- Threshold form of the ultrametric inequality. -/
structure Ultra (X : Type) (inf : V) where
  v : X → X → V
  sym : ∀ a b, v a b = v b a
  diag : ∀ a, v a a = inf
  off : ∀ {a b}, a ≠ b → v a b < inf
  via : ∀ {a b c s}, s ≤ v a b → s ≤ v b c → s ≤ v a c

variable {inf : V} (U : Ultra A inf) (W : Ultra B inf) (R : Ultra D inf)

theorem Ultra.strictVia {a b c : A} {s : V}
    (h : s < U.v a b) (k : s < U.v b c) : s < U.v a c := by
  rcases le_total (a := U.v a b) (b := U.v b c) with h' | k'
  · exact lt_of_lt_of_le h (U.via (le_refl _) h')
  · exact lt_of_lt_of_le k (U.via k' (le_refl _))

/-- Projection of closed balls onto closed balls (the lifting direction)
and infinitely many open s-balls in each closed s-ball in a fiber.
The latter is phrased as avoidance of any finite list of centers in it. -/
structure Fibers (q : B → D) : Prop where
  lift : ∀ {s c d}, s < inf → s ≤ R.v d (q c) →
    ∃ b, q b = d ∧ s ≤ W.v b c
  split : ∀ {s}, s < inf → ∀ (c : B) (xs : List B),
    (∀ b ∈ xs, q b = q c ∧ s ≤ W.v b c) →
    ∃ b, q b = q c ∧ s ≤ W.v b c ∧ ∀ z ∈ xs, W.v b z ≤ s

def Dense (q : B → D) (d : D) (Good : B → Prop) : Prop :=
  ∀ {s}, s < inf → ∀ b, q b = d → ∃ y, q y = d ∧ s < W.v y b ∧ Good y

/-- An ambient forbidden open ball meeting H cuts out just one open ball
in H. Choose a center in H whenever the intersection is nonempty. -/
theorem internalCenters (H : B → Prop) (s : V) (xs : List B) :
    ∃ ys : List B, (∀ z ∈ ys, H z) ∧
      ∀ b, H b → (∀ z ∈ ys, W.v b z ≤ s) → ∀ x ∈ xs, W.v b x ≤ s := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, inside, safe⟩ := ih
    by_cases hit : ∃ z, H z ∧ s < W.v z x
    · obtain ⟨z, hz, near⟩ := hit
      refine ⟨z :: ys, List.forall_mem_cons.mpr ⟨hz, inside⟩, ?_⟩
      intro b hb avoid
      obtain ⟨h, rest⟩ := List.forall_mem_cons.mp avoid
      refine List.forall_mem_cons.mpr ⟨?_, safe b hb rest⟩
      apply not_lt.mp
      intro hx
      rw [W.sym z x] at near
      exact not_lt_of_ge h (W.strictVia hx near)
    · refine ⟨ys, inside, ?_⟩
      intro b hb avoid
      exact List.forall_mem_cons.mpr
        ⟨not_lt.mp (fun hx => hit ⟨b, hb, hx⟩), safe b hb avoid⟩

theorem choosePoint {q : B → D} (F : Fibers W R q)
    {s : V} {c : B} {d : D} {Good : B → Prop}
    (hs : s < inf) (proj : s ≤ R.v d (q c)) (label : Dense W q d Good)
    (xs : List B) :
    ∃ y, q y = d ∧ Good y ∧ s ≤ W.v y c ∧ ∀ z ∈ xs, W.v y z ≤ s := by
  obtain ⟨a, ha, hac⟩ := F.lift hs proj
  obtain ⟨ys, inside, safe⟩ :=
    internalCenters W (fun z => q z = q a ∧ s ≤ W.v z a) s xs
  obtain ⟨b, hb, hba, avoid⟩ := F.split hs a ys inside
  obtain ⟨y, hy, hyb, good⟩ := label hs b (hb.trans ha)
  refine ⟨y, hy, good, W.via (le_of_lt hyb) (W.via hba hac), ?_⟩
  intro z hz
  apply not_lt.mp
  intro hyz
  rw [W.sym y b] at hyb
  exact not_lt_of_ge (safe b ⟨hb, hba⟩ avoid z hz) (W.strictVia hyb hyz)

def Match (M : List (A × B)) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, U.v a.1 b.1 = W.v a.2 b.2

omit [LT V] [LawfulOrderLT V] in
theorem nearest {X : Type} (f : X → V) (xs : List X) (h : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, f b ≤ f a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    obtain ⟨y, hy, best⟩ := ih empty
    rcases le_total (a := f x) (b := f y) with hxy | hyx
    · exact ⟨y, List.mem_cons_of_mem x hy, List.forall_mem_cons.mpr ⟨hxy, best⟩⟩
    · exact ⟨x, by simp, List.forall_mem_cons.mpr
        ⟨le_refl _, fun b hb => le_trans (best b hb) hyx⟩⟩

/-- The projection hypothesis is an inequality. It also handles extra
test pairs whose projections are close without matching exactly. -/
theorem onePoint {q : B → D} (F : Fibers W R q)
    {x : A} {d : D} {Good : B → Prop} (label : Dense W q d Good)
    {M : List (A × B)} (ne : M ≠ []) (iso : Match U W M)
    (fresh : ∀ a ∈ M, x ≠ a.1)
    (proj : ∀ a ∈ M, U.v x a.1 ≤ R.v d (q a.2)) :
    ∃ y, q y = d ∧ Good y ∧ ∀ a ∈ M, U.v x a.1 = W.v y a.2 := by
  obtain ⟨b, hb, closest⟩ := nearest (fun a : A × B => U.v x a.1) M ne
  obtain ⟨y, hy, good, near, avoid⟩ :=
    choosePoint W R F (U.off (fresh b hb)) (proj b hb) label (M.map Prod.snd)
  refine ⟨y, hy, good, ?_⟩
  intro a ha
  have upper := avoid a.2 (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have low := closest a ha
  apply le_antisymm
  · apply W.via (le_trans low near)
    rw [← iso b hb a ha]
    exact U.via (by rw [U.sym b.1 x]; exact low) (le_refl _)
  · apply U.via upper
    rw [iso b hb a ha]
    exact W.via (by rw [W.sym b.2 y]; exact le_trans upper near) (le_refl _)

#print axioms onePoint

/-! Unrepresented sequences, reindexed to start at zero. No cofinality
assumption is made. In a nested sequence with empty intersection choose
for each point one missed ball. The function r records its similarity
to the center of that ball. Only this witness property is assumed. -/

structure Nest (t : Nat → V) where
  c : Nat → A
  r : A → V
  mono : ∀ {m n : Nat}, m ≤ n → t m ≤ t n
  nested : ∀ {m n : Nat}, m ≤ n → t m ≤ U.v (c m) (c n)
  missed : ∀ x, ∃ m, U.v x (c m) = r x ∧ r x < t m

variable {t : Nat → V}

theorem Ultra.fixed {x a b : A} (h : U.v x a < U.v a b) :
    U.v x b = U.v x a := by
  refine le_antisymm (not_lt.mp ?_) (U.via (le_refl _) (le_of_lt h))
  intro hx
  rw [U.sym a b] at h
  exact not_lt_of_ge (le_refl _) (U.strictVia hx h)

variable {U W}

theorem Nest.readHigh (C : Nest U t) {x : A} {n : Nat} (h : C.r x < t n) :
    U.v x (C.c n) = C.r x := by
  obtain ⟨m, hm, low⟩ := C.missed x
  refine Eq.trans (U.fixed ?_) hm
  rw [hm]
  rcases Nat.le_total m n with mn | nm
  · exact lt_of_lt_of_le low (C.nested mn)
  · rw [U.sym (C.c m) (C.c n)]
    exact lt_of_lt_of_le h (C.nested nm)

theorem Nest.readMiss (C : Nest U t) {x : A} {n : Nat}
    (h : U.v x (C.c n) < t n) : U.v x (C.c n) = C.r x := by
  obtain ⟨m, hm, low⟩ := C.missed x
  rcases Nat.le_total m n with mn | nm
  · exact C.readHigh (lt_of_lt_of_le low (C.mono mn))
  · exact (U.fixed (lt_of_lt_of_le h (C.nested nm))).symm.trans hm

theorem Nest.member (C : Nest U t) (x : A) (n : Nat) :
    t n ≤ U.v x (C.c n) ↔ t n ≤ C.r x := by
  constructor
  · intro h
    apply not_lt.mp
    intro low
    rw [C.readHigh low] at h
    exact not_lt_of_ge h low
  · intro h
    apply not_lt.mp
    intro low
    exact not_lt_of_ge h ((C.readMiss low) ▸ low)

theorem Nest.bound (C : Nest U t) (xs : List A) :
    ∃ m, ∀ a ∈ xs, C.r a < t m := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, _, hx⟩ := C.missed x
    obtain ⟨n, old⟩ := ih
    refine ⟨max m n, List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le hx (C.mono (Nat.le_max_left m n))
    · intro a ha
      exact lt_of_lt_of_le (old a ha) (C.mono (Nat.le_max_right m n))

/-- The downstairs isomorphism has already identified the two projected
balls at every precision. Consequently projected centers agree to t m.
They need not agree exactly, and no label condition is imposed on them.
Nondecrease under projection is the forward direction of the closed-ball
axiom. All usual matching requirements apply to the old list M. -/
theorem unrepresentedMove (C : Nest U t) (E : Nest W t)
    {p : A → D} {q : B → D} (F : Fibers W R q)
    (nondecrease : ∀ a b, U.v a b ≤ R.v (p a) (p b))
    (projected : ∀ m, t m ≤ R.v (p (C.c m)) (q (E.c m)))
    {x : A} {Good : B → Prop} (label : Dense W q (p x) Good)
    {M : List (A × B)} (iso : Match U W M)
    (fresh : ∀ a ∈ M, x ≠ a.1)
    (over : ∀ a ∈ M, p a.1 = q a.2)
    (preserve : ∀ a ∈ M, C.r a.1 = E.r a.2) :
    ∃ y, q y = p x ∧ Good y ∧
      (∀ a ∈ M, U.v x a.1 = W.v y a.2) ∧ C.r x = E.r y ∧
      ∀ n, t n ≤ U.v x (C.c n) ↔ t n ≤ W.v y (E.c n) := by
  obtain ⟨m, low⟩ := C.bound (x :: M.map Prod.fst)
  obtain ⟨hx, old⟩ := List.forall_mem_cons.mp low
  have centerEq : ∀ a ∈ M, U.v a.1 (C.c m) = W.v a.2 (E.c m) := by
    intro a ha
    have lowA := old a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have lowB : E.r a.2 < t m := by rw [← preserve a ha]; exact lowA
    rw [C.readHigh lowA, E.readHigh lowB, preserve a ha]
  let z := (C.c m, E.c m)
  have plus : Match U W (z :: M) := by
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha <;>
      rcases List.mem_cons.mp hb with rfl | hb
    · exact (U.diag _).trans (W.diag _).symm
    · rw [U.sym, W.sym]; exact centerEq b hb
    · exact centerEq a ha
    · exact iso a ha b hb
  have xmiss : U.v x (C.c m) < t m := by rw [C.readHigh hx]; exact hx
  have newFresh : ∀ a ∈ z :: M, x ≠ a.1 := by
    refine List.forall_mem_cons.mpr ⟨?_, fresh⟩
    change x ≠ C.c m
    intro eq
    rw [eq, U.diag] at xmiss
    have h := C.nested (Nat.le_refl m)
    rw [U.diag] at h
    exact not_lt_of_ge h xmiss
  have proj : ∀ a ∈ z :: M, U.v x a.1 ≤ R.v (p x) (q a.2) := by
    refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    · exact R.via (nondecrease x (C.c m)) (le_trans (le_of_lt xmiss) (projected m))
    · intro a ha
      rw [← over a ha]
      exact nondecrease _ _
  obtain ⟨y, hy, good, distances⟩ :=
    onePoint U W R F label (List.cons_ne_nil z M) plus newFresh proj
  obtain ⟨toCenter, rest⟩ := List.forall_mem_cons.mp distances
  change U.v x (C.c m) = W.v y (E.c m) at toCenter
  have ymiss : W.v y (E.c m) < t m := by rw [← toCenter]; exact xmiss
  have same : C.r x = E.r y :=
    (C.readMiss xmiss).symm.trans (toCenter.trans (E.readMiss ymiss))
  refine ⟨y, hy, good, rest, same, ?_⟩
  intro n
  rw [C.member, E.member, same]

#print axioms unrepresentedMove

end Audit.Balls
