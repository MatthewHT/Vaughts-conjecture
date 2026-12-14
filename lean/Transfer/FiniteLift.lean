/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Recovery

/-!
# Matching the finite reducts of the marked row

The value orders have already been identified. Only the named thresholds
through the last retained level must agree. A matching of the label trees is
required only through that level, and only one pair of labels is prescribed.
-/
namespace Transfer.Recovery.Row
open Audit.Balls
variable {V : Type} [LE V] [LT V] [Std.IsLinearOrder V] [Std.LawfulOrderLT V]
  {inf : V} {X Y A B : ℕ → Type}
  {π : ∀ n, X (n+1) → X n} {ρ : ∀ n, Y (n+1) → Y n}
  {S : Tower π A inf} {T : Tower ρ B inf}
  {t u : ℕ → V} (D : Row S t) (E : Row T u)

/-- A match through level n. The last field with two level indices
only links stages that are both in the retained part. -/
structure FiniteMatch (n : ℕ) (g : ∀ i, i ≤ n → X i ≃ Y i) where
  map : ∀ i, i ≤ n → A i ≃ B i
  metric : ∀ i hi x y, (S.U i).v x y = (T.U i).v (map i hi x) (map i hi y)
  labels : ∀ i hi x, g i hi (S.lab i x) = T.lab i (map i hi x)
  balls : ∀ i hi x, D.C i 0 x ↔ E.C i 0 (map i hi x)
  links : ∀ i (hi : i+1 ≤ n) x,
    map i (Nat.le_of_succ_le hi) (S.p i x) = T.p i (map (i+1) hi x)

variable [∀ i, Countable (A i)] [∀ i, Countable (B i)]

/-- Match an arbitrary pair of centers of the last marked balls, using
the projections of those centers as the earlier centers. -/
theorem finite_lift (n : ℕ) (g : ∀ i, i ≤ n → X i ≃ Y i)
    (parents : ∀ i (hi : i+1 ≤ n) z,
      g i (Nat.le_of_succ_le hi) (π i z) = ρ i (g (i+1) hi z))
    (prec : ∀ i, i ≤ n → t i = u i)
    (a : A n) (b : B n) (ha : D.C n 0 a) (hb : E.C n 0 b)
    (lab : g n le_rfl (S.lab n a) = T.lab n b) :
    ∃ f : D.FiniteMatch E n g, f.map n le_rfl a = b := by
  induction n with
  | zero =>
    let e : A 0 ≃ B 0 := ⟨fun _ => b, fun _ => a, fun x => (S.trivial a).trans
      (S.trivial x).symm, fun y => (T.trivial b).trans (T.trivial y).symm⟩
    let d (i : ℕ) (h : i ≤ 0) : A i ≃ B i := by
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact e
    refine ⟨⟨d,?_,?_,?_,?_⟩,rfl⟩
    · intro i hi x y
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [S.trivial x,S.trivial y,(S.U 0).diag,(T.U 0).diag]
    · intro i hi x
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [(S.trivial x).trans (S.trivial a).symm]
      exact lab
    · intro i hi x
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [(S.trivial x).trans (S.trivial a).symm]
      exact ⟨fun _ => hb,fun _ => ha⟩
    · intro i hi
      omega
  | succ n ih =>
    let g' := fun i (hi : i ≤ n) => g i (Nat.le_succ_of_le hi)
    have prev : g' n le_rfl (S.lab n (S.p n a)) = T.lab n (T.p n b) := by
      rw [← S.commute, ← T.commute]
      exact (parents n le_rfl _).trans (congrArg (ρ n) lab)
    obtain ⟨f,hf⟩ := ih g' (fun i hi => parents i (Nat.le_succ_of_le hi))
      (fun i hi => prec i (Nat.le_succ_of_le hi)) (S.p n a) (T.p n b)
      (D.next_subset n 0 (D.step.mpr ⟨a,rfl,ha⟩))
      (E.next_subset n 0 (E.step.mpr ⟨b,rfl,hb⟩)) prev
    have F := (level S n).transport (allowed' := fun b z => ρ n z = T.lab n b)
      (f.map n le_rfl) (g (n+1) le_rfl) (f.metric n le_rfl) (fun x z => by
        rw [← parents n le_rfl, ← f.labels]
        exact (g' n le_rfl).injective.eq_iff.symm)
    have : Nonempty (A (n+1)) := ⟨a⟩
    have : Nonempty (B (n+1)) := ⟨b⟩
    obtain ⟨e,he,hb'⟩ := represented F (level T n) ⟨t 0,D.finite 0⟩
      (x := a) (y := b) ⟨hf,lab⟩
    let d (i : ℕ) (hi : i ≤ n+1) : A i ≃ B i :=
      if h : i ≤ n then f.map i h else by
        obtain rfl : i = n+1 := by omega
        exact e
    have old (i) (hi : i ≤ n) : d i (Nat.le_succ_of_le hi) = f.map i hi :=
      dite_eq_left hi
    have last : d (n+1) le_rfl = e := by simp [d]
    refine ⟨⟨d,?_,?_,?_,?_⟩,?_⟩
    · intro i hi x y
      by_cases h : i ≤ n
      · rw [old i h]; exact f.metric _ h _ _
      obtain rfl : i = n+1 := by omega
      rw [last]; exact he.isometry _ _
    · intro i hi x
      by_cases h : i ≤ n
      · rw [old i h]; exact f.labels _ h _
      obtain rfl : i = n+1 := by omega
      rw [last]; exact (he.over x).2
    · intro i hi x
      by_cases h : i ≤ n
      · rw [old i h]; exact f.balls _ h _
      obtain rfl : i = n+1 := by omega
      rw [last,D.centered ha,E.centered hb,he.isometry,hb',prec (n+1) le_rfl]
    · intro i hi x
      rw [old i (Nat.le_of_succ_le_succ hi)]
      by_cases h : i+1 ≤ n
      · rw [old _ h]; exact f.links _ h _
      obtain rfl : i = n := by omega
      rw [last]; exact (he.over x).1
    · exact (congrArg (fun p : A (n+1) ≃ B (n+1) => p a) last).trans hb'

end Transfer.Recovery.Row
