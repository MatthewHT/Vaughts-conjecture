/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
# Stabilization along a cofinal path (Lemma 5.1)

The input is a single sequence of finite sets, numbered by `Fin (size n)`.
`start` can be any level, in particular the last level with a new selection.
Only the local consequences of the node and edge rules are assumed from
there on. The construction of the sequence by strong closure is external
to this lemma.

For a block, the edge is a partial injection whose defined values enumerate
the entire next set exactly once. Its restriction preserves the diagram.
One can use tuple codes that specify the decorated block in the indicated
order when the tuple enumerates a subblock, and a default code otherwise.
Codes are compared across levels using the same enumeration of diagrams.
The proof derives total transport and eventual constancy of cardinality.
-/

namespace Audit.Stabilization

universe u

structure Path (I : Type u) where
  level : Nat → I
  deadline : Nat → I   -- arbitrary on sets that are not pending
  size : Nat → Nat
  resolved : Nat → Prop
  block : Nat → Prop
  edge : (n : Nat) → Fin (size n) → Option (Fin (size (n + 1)))
  code : (n : Nat) → List (Fin (size n)) → Option Nat

variable {I : Type u}

def Path.Pending (p : Path I) (n : Nat) : Prop :=
  p.size n ≠ 0 ∧ ¬p.resolved n

def Path.Ready (p : Path I) (n : Nat) : Prop :=
  p.size n = 0 ∨ p.block n

/-- Removing undefined values leaves precisely the next set, without repeats. -/
def Path.Image (p : Path I) (n : Nat) : Prop :=
  ((List.finRange (p.size n)).filterMap (p.edge n)).Perm
    (List.finRange (p.size (n + 1)))

/-- The actual edge is total, bijective and preserves all tuple codes. -/
def Path.Iso (p : Path I) (n : Nat) : Prop :=
  ∃ f : Fin (p.size n) → Fin (p.size (n + 1)),
    (∀ x, p.edge n x = some (f x)) ∧
    ((List.finRange (p.size n)).map f).Perm (List.finRange (p.size (n + 1))) ∧
    ∀ xs, p.code n xs = p.code (n + 1) (xs.map f)

variable [LE I] [Std.IsPreorder I]

/-- A preorder suffices. The manuscript's strict deadline inequality
implies the weak one used here. Cofinality means that for any proposed
bound there is a level exceeding it, as in the manuscript's order. -/
structure Rules (p : Path I) (start : Nat) : Prop where
  increasing : ∀ i j, i ≤ j → p.level i ≤ p.level j
  cofinal : ∀ b : I, ∃ n, ¬p.level n ≤ b
  above : ∀ n, start ≤ n → p.Pending n → p.level n ≤ p.deadline n
  forward : ∀ n, start ≤ n → p.Pending n → p.Pending (n + 1) →
    p.deadline (n + 1) ≤ p.deadline n
  empty : ∀ n, start ≤ n → p.size n = 0 → p.size (n + 1) = 0
  resolve : ∀ n, start ≤ n → p.resolved n → p.Ready (n + 1)
  blockResolved : ∀ n, start ≤ n → p.block n → p.resolved n
  image : ∀ n, start ≤ n → p.block n → p.Image n
  preserve : ∀ n, start ≤ n → p.block n → ∀ xs ys,
    xs.map (p.edge n) = ys.map some → p.code n xs = p.code (n + 1) ys

private theorem tailBound (f : Nat → I) (i : Nat)
    (step : ∀ n, i ≤ n → f (n + 1) ≤ f n) :
    ∀ n, i ≤ n → f n ≤ f i := by
  intro n hn
  induction hn with
  | refl => exact Std.le_refl _
  | @step m hm ih => exact Std.le_trans (step m hm) ih

/-- Pending sets cannot persist, even when the first selection is very late. -/
theorem eventuallyReady {p : Path I} {start : Nat} (r : Rules p start) :
    ∃ k, start ≤ k ∧ ∀ n, k ≤ n → p.Ready n := by
  have exit : ∃ n, start ≤ n ∧ ¬p.Pending n := by
    apply Classical.byContradiction
    intro h
    have all : ∀ n, start ≤ n → p.Pending n := by
      intro n hn
      exact Classical.byContradiction (fun hp => h ⟨n, hn, hp⟩)
    obtain ⟨i, hi⟩ := r.cofinal (p.deadline start)
    let m := max start i
    have hm : start ≤ m := Nat.le_max_left _ _
    have bound := tailBound p.deadline start
      (fun n hn => r.forward n hn (all n hn) (all (n + 1) (Nat.le.step hn))) m hm
    exact hi (Std.le_trans (r.increasing i m (Nat.le_max_right _ _))
      (Std.le_trans (r.above m hm (all m hm)) bound))
  obtain ⟨k, hk, done⟩ := exit
  have first : p.Ready (k + 1) := by
    by_cases h : p.size k = 0
    · exact Or.inl (r.empty k hk h)
    · exact r.resolve k hk (Classical.byContradiction (fun hr => done ⟨h, hr⟩))
  refine ⟨k + 1, Nat.le.step hk, ?_⟩
  intro n hn
  induction hn with
  | refl => exact first
  | @step m hm ih =>
    have h := Nat.le_trans (Nat.le.step hk) hm
    rcases ih with hz | hb
    · exact Or.inl (r.empty m h hz)
    · exact r.resolve m h (r.blockResolved m h hb)

private theorem tailMinimum (a : Nat → Nat) (i : Nat) :
    ∃ k, i ≤ k ∧ ∀ m, i ≤ m → a k ≤ a m := by
  suffices aux : ∀ b, ∀ j, i ≤ j → a j = b →
      ∃ k, i ≤ k ∧ ∀ m, i ≤ m → a k ≤ a m from
    aux (a i) i (Nat.le_refl _) rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro j hj heq
    by_cases h : ∃ m, i ≤ m ∧ a m < b
    · obtain ⟨m, hm, hm'⟩ := h
      exact ih (a m) hm' m hm rfl
    · refine ⟨j, hj, ?_⟩
      intro m hm
      rw [heq]
      exact Nat.le_of_not_lt (fun hlt => h ⟨m, hm, hlt⟩)

private theorem totalOfLength {α β : Type} (f : α → Option β) (xs : List α)
    (h : (xs.filterMap f).length = xs.length) :
    ∀ x ∈ xs, (f x).isSome = true := by
  simpa using h

omit [Std.IsPreorder I] in
/-- Equal consecutive sizes force the entire source block to be transported. -/
theorem isoOfEqualSize {p : Path I} {start n : Nat} (r : Rules p start)
    (hn : start ≤ n) (hb : p.block n) (heq : p.size (n + 1) = p.size n) :
    p.Iso n := by
  have perm := r.image n hn hb
  unfold Path.Image at perm
  have len := perm.length_eq.trans
    (List.length_finRange.trans (heq.trans List.length_finRange.symm))
  have total (x : Fin (p.size n)) :=
    totalOfLength (p.edge n) (List.finRange (p.size n)) len x (List.mem_finRange x)
  let f := fun x => (p.edge n x).get (total x)
  have agrees : p.edge n = some ∘ f := funext (fun x => (Option.some_get (total x)).symm)
  refine ⟨f, fun x => congrFun agrees x, ?_, ?_⟩
  · rw [agrees, List.filterMap_eq_map] at perm
    exact perm
  · intro xs
    apply r.preserve n hn hb
    rw [agrees, List.map_map]

/-- After the last selection either every set is empty, or the same positive
size persists and every edge is an isomorphism of whole blocks. -/
theorem stabilization {p : Path I} {start : Nat} (r : Rules p start) :
    ∃ k, start ≤ k ∧
      ((∀ n, k ≤ n → p.size n = 0) ∨
       (0 < p.size k ∧ ∀ n, k ≤ n →
          p.block n ∧ p.size n = p.size k ∧ p.Iso n)) := by
  obtain ⟨i, hi, ready⟩ := eventuallyReady r
  have step (m : Nat) (hm : i ≤ m) : p.size (m + 1) ≤ p.size m := by
    have hm' := Nat.le_trans hi hm
    rcases ready m hm with hz | hb
    · rw [r.empty m hm' hz, hz]
      exact Nat.le_refl _
    · have perm := r.image m hm' hb
      unfold Path.Image at perm
      have h := List.length_filterMap_le (p.edge m) (List.finRange (p.size m))
      rw [perm.length_eq, List.length_finRange, List.length_finRange] at h
      exact h
  obtain ⟨k, hk, hmin⟩ := tailMinimum p.size i
  have same (m : Nat) (hm : k ≤ m) : p.size m = p.size k :=
    Nat.le_antisymm (tailBound p.size k (fun n hn => step n (Nat.le_trans hk hn)) m hm)
      (hmin m (Nat.le_trans hk hm))
  refine ⟨k, Nat.le_trans hi hk, ?_⟩
  by_cases hz : p.size k = 0
  · exact Or.inl (fun n hn => (same n hn).trans hz)
  · refine Or.inr ⟨Nat.pos_of_ne_zero hz, ?_⟩
    intro n hn
    have hin := Nat.le_trans hk hn
    have hb := (ready n hin).resolve_left (fun h => hz ((same n hn).symm.trans h))
    exact ⟨hb, same n hn, isoOfEqualSize r (Nat.le_trans hi hin) hb
      ((same (n + 1) (Nat.le.step hn)).trans (same n hn).symm)⟩

#print axioms eventuallyReady
#print axioms isoOfEqualSize
#print axioms stabilization

end Audit.Stabilization
