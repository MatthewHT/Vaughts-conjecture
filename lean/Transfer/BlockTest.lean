/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeTest
import Transfer.Menu

/-!
# The finite lists of diagrams in the first-order presentation

For each level a menu gives pairs (arity, number). The restriction
test compares a *numbered* smaller block with its placement in the
larger block. Numerical codes of the same diagram persist at later
levels. A tuple may carry several numbers if they describe the same
structure on that tuple.

The sets of indices on the right of a quantifier in a formula below
are finite. In particular resolution has a finite disjunction for
each level, even for a tuple larger than all the listed blocks.
-/

namespace Transfer.Concrete
open FO Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n k m : ℕ} {α : Type}

def block (M : Model) (n : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ → Prop
  | 0, _, _ => False
  | k+1, x, b => atom M (.block n k b) x

theorem block_def (n : ℕ) (x : Fin k → α) (b : ℕ) :
    Def (fun (M : Model) v => block M n (v ∘ x) b) := by
  cases k with
  | zero => exact Def.const False
  | succ k => exact atom_def (.block n k b) x

def deadline (M : Model) (n : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ → Prop
  | 0, _, _ => False
  | k+1, x, t => atom M (.deadline n k) (Fin.snoc x t)

theorem deadline_def (n : ℕ) (x : Fin k → α) (t : α) :
    Def (fun (M : Model) v => deadline M n (v ∘ x) (v t)) := by
  cases k with
  | zero => exact Def.const False
  | succ k =>
    apply (atom_def (.deadline n k) (Fin.snoc x t)).congr
    intro M v
    apply Iff.of_eq
    apply congrArg (atom M (.deadline n k))
    funext i
    change Fin (k+2) at i
    change v ((Fin.snoc x t : Fin (k+2) → α) i) = (Fin.snoc (v ∘ x) (v t) : Fin (k+2) → ℕ) i
    cases i using Fin.lastCases <;> simp

def Located (M : Model) (n : ℕ) (x : Fin k → ℕ) := ∃ u, Items M n u x

theorem located_def (n : ℕ) (x : Fin k → α) :
    Def (fun (M : Model) v => Located M n (v ∘ x)) := by
  apply Def.ex
  exact items_def n (Sum.inr ()) (Sum.inl ∘ x)

namespace Menu
variable (K : Menu)

def HasBlock (M : Model) (n : ℕ) (x : Fin k → ℕ) : Prop :=
  ∃ b : ↥(K.list n), k = b.val.1 ∧ block M n x b.val.2

def Resolved (M : Model) (n : ℕ) (x : Fin k → ℕ) : Prop :=
  ∃ b : ↥(K.list n), ∃ y : Fin b.val.1 → ℕ, block M n y b.val.2 ∧ inside x y

def Pending (M : Model) (n : ℕ) (x : Fin k → ℕ) : Prop :=
  0 < k ∧ Located M n x ∧ ¬K.Resolved M n x

theorem hasBlock_def (n : ℕ) (x : Fin k → α) :
    Def (fun (M : Model) v => K.HasBlock M n (v ∘ x)) := by
  apply Def.exFin
  intro b
  exact (Def.const _).and (block_def n x b.val.2)

theorem resolved_def (n : ℕ) (x : Fin k → α) :
    Def (fun (M : Model) v => K.Resolved M n (v ∘ x)) := by
  apply Def.exFin
  intro b
  apply Def.exTuple
  let y : Fin b.val.1 → α ⊕ Fin b.val.1 := Sum.inr
  exact (block_def n y b.val.2).and (inside_def (Sum.inl ∘ x) y)

theorem pending_def (n : ℕ) (x : Fin k → α) :
    Def (fun (M : Model) v => K.Pending M n (v ∘ x)) :=
  (Def.const (0 < k)).and ((located_def n x).and (K.resolved_def n x).neg)

/-- On an indicated subset of a block the d-value is fixed. We ask
also for its prescribed span to be its strong closure and, when
nonempty, to be a block. -/
def SpanTest (M : Model) (n u : ℕ) (x : Fin k → ℕ) (b : ℕ)
    (A : Finset (Fin k)) : Prop :=
  let C := K.span b A
  let y := x ∘ Numerical.coord A
  let z := x ∘ Numerical.coord C
  val M n y (K.F n C.card) ∧ Closure M n (K.N n) u y z ∧ (0 < A.card → K.HasBlock M n z)

theorem spanTest_def (n : ℕ) (u : α) (x : Fin k → α) (b : ℕ) (A : Finset (Fin k)) :
    Def (fun (M : Model) v => K.SpanTest M n (v u) (v ∘ x) b A) := by
  let C := K.span b A
  let y := x ∘ Numerical.coord A
  let z := x ∘ Numerical.coord C
  exact (val_def n y (K.F n C.card)).and ((closure_def n (K.N n) u y z).and
    ((Def.const (0 < A.card)).imp (K.hasBlock_def n z)))

def Admitted (M : Model) (n k b : ℕ) : Prop :=
  ∀ x : Fin k → ℕ, block M n x b →
    (k,b) ∈ K.list n ∧ ∃ u, Strong M n (K.N n) u x ∧ ∀ A, K.SpanTest M n u x b A

theorem admitted_elementary (n k b : ℕ) : Elementary (fun M => K.Admitted M n k b) := by
  unfold Admitted
  apply Def.sentence
  apply Def.allTuple
  let x : Fin k → Empty ⊕ Fin k := Sum.inr
  apply Def.imp (block_def n x b)
  apply Def.and (Def.const _)
  apply Def.ex
  let x' : Fin k → (Empty ⊕ Fin k) ⊕ Unit := Sum.inl ∘ x
  apply Def.and (strong_def n (K.N n) (Sum.inr ()) x')
  apply Def.allFin
  exact fun A => K.spanTest_def n (Sum.inr ()) x' b A

def Parts (M : Model) (n k b m c : ℕ) : Prop :=
  ∀ x : Fin k → ℕ, block M n x b → ∀ f : Fin m → Fin k,
    (block M n (x ∘ f) c ↔ K.part b c f)

theorem parts_elementary (n k b m c : ℕ) :
    Elementary (fun M => K.Parts M n k b m c) := by
  unfold Parts
  apply Def.sentence
  apply Def.allTuple
  let x : Fin k → Empty ⊕ Fin k := Sum.inr
  apply Def.imp (block_def n x b)
  apply Def.allFin
  intro f
  exact (block_def n (x ∘ f) c).iff (Def.const _)

def Domain (M : Model) (n k d : ℕ) : Prop :=
  ∀ x : Fin (k+1) → ℕ, val M n x d → Located M n x

theorem domain_elementary (n k d : ℕ) : Elementary (fun M => Domain M n k d) := by
  unfold Domain
  apply Def.sentence
  apply Def.allTuple
  let x : Fin (k+1) → Empty ⊕ Fin (k+1) := Sum.inr
  exact (val_def n x d).imp (located_def n x)

def Blocks (M : Model) (n : ℕ) : Prop :=
  (∀ u, Numerical.Laws M n (K.N n) u) ∧
  (∀ k d, Domain M n k d) ∧
  (∀ k b, K.Admitted M n k b) ∧
  ∀ k b m c, K.Parts M n k b m c

theorem blocks_elementary (n) : Elementary (fun M => K.Blocks M n) := by
  unfold Blocks
  apply Elementary.and (Numerical.elementary n (K.N n))
  apply Elementary.and
  · apply Elementary.scheme
    intro k
    exact Elementary.scheme (P := fun M d => Domain M n k d) (domain_elementary n k)
  apply Elementary.and
  · apply Elementary.scheme
    intro k
    apply Elementary.scheme
    exact K.admitted_elementary n k
  apply Elementary.scheme
  intro k
  apply Elementary.scheme
  intro b
  apply Elementary.scheme
  intro m
  apply Elementary.scheme
  exact K.parts_elementary n k b m

def Times (M : Model) (n k : ℕ) : Prop :=
  ∀ x : Fin k → ℕ,
    (K.Pending M n x ↔ ∃ t, deadline M n x t) ∧
    ∀ s t, threshold M n s → deadline M n x t → lt M s t

theorem times_elementary (n k : ℕ) : Elementary (fun M => K.Times M n k) := by
  unfold Times
  apply Def.sentence
  apply Def.allTuple
  let x : Fin k → Empty ⊕ Fin k := Sum.inr
  apply Def.and
  · apply Def.iff (K.pending_def n x)
    apply Def.ex
    exact deadline_def n (Sum.inl ∘ x) (Sum.inr ())
  apply Def.all
  apply Def.all
  let x' : Fin k → ((Empty ⊕ Fin k) ⊕ Unit) ⊕ Unit := Sum.inl ∘ Sum.inl ∘ x
  let s : ((Empty ⊕ Fin k) ⊕ Unit) ⊕ Unit := .inl (.inr ())
  exact (threshold_def n s).imp ((deadline_def n x' (.inr ())).imp (lt_def s (.inr ())))

/-- This also gives uniqueness and invariance under permutations. -/
def Increasing (M : Model) (n k m : ℕ) : Prop :=
  ∀ (x : Fin k → ℕ) (y : Fin m → ℕ) s t, inside x y →
    deadline M n x s → deadline M n y t → ¬lt M t s

theorem increasing_elementary (n k m : ℕ) :
    Elementary (fun M => Increasing M n k m) := by
  unfold Increasing
  apply Def.sentence
  apply Def.allTuple
  apply Def.allTuple
  apply Def.all
  apply Def.all
  let β := (((Empty ⊕ Fin k) ⊕ Fin m) ⊕ Unit) ⊕ Unit
  let x : Fin k → β := fun i => .inl (.inl (.inl (.inr i)))
  let y : Fin m → β := fun i => .inl (.inl (.inr i))
  let s : β := .inl (.inr ())
  let t : β := .inr ()
  exact (inside_def x y).imp ((deadline_def n x s).imp
    ((deadline_def n y t).imp (lt_def t s).neg))

def Deadlines (M : Model) (n : ℕ) : Prop :=
  (∀ k, K.Times M n k) ∧ ∀ k m, Increasing M n k m

theorem deadlines_elementary (n : ℕ) : Elementary (fun M => K.Deadlines M n) := by
  unfold Deadlines
  apply Elementary.and
  · apply Elementary.scheme
    exact K.times_elementary n
  apply Elementary.scheme
  intro k
  apply Elementary.scheme
  exact increasing_elementary n k

def Live (M : Model) (n u : ℕ) (x : Fin k → ℕ) (y : Fin m → ℕ) : Prop :=
  inside y x ∧ ∀ i, (∃ t, edge M n u (x i) t) ↔ ∃ j, x i = y j

theorem live_def (n : ℕ) (u : α) (x : Fin k → α) (y : Fin m → α) :
    Def (fun (M : Model) v => Live M n (v u) (v ∘ x) (v ∘ y)) := by
  unfold Live
  apply Def.and (inside_def y x)
  apply Def.allFin
  intro i
  apply Def.iff
  · apply Def.ex
    exact edge_def n (Sum.inl u) (Sum.inl (x i)) (Sum.inr ())
  apply Def.exFin
  exact fun j => Def.var (x i) (y j)

def Cut (M : Model) (n k m : ℕ) : Prop :=
  ∀ u (x : Fin k → ℕ) (y : Fin m → ℕ),
    K.HasBlock M n x → Located M n y → Live M n u x y → 0 < m → K.HasBlock M n y

theorem cut_elementary (n k m) : Elementary (fun M => K.Cut M n k m) := by
  unfold Cut
  apply Def.sentence
  apply Def.all
  apply Def.allTuple
  apply Def.allTuple
  let β := ((Empty ⊕ Unit) ⊕ Fin k) ⊕ Fin m
  let u : β := .inl (.inl (.inr ()))
  let x : Fin k → β := fun i => .inl (.inr i)
  let y : Fin m → β := Sum.inr
  exact (K.hasBlock_def n x).imp ((located_def n y).imp
    ((live_def n u x y).imp ((Def.const _).imp (K.hasBlock_def n y))))

def Carries (M : Model) (n k b : ℕ) : Prop :=
  ∀ u (x y : Fin k → ℕ), block M n x b → (∀ i, edge M n u (x i) (y i)) →
    block M (n+1) y b

theorem carries_elementary (n k b) : Elementary (fun M => Carries M n k b) := by
  unfold Carries
  apply Def.sentence
  apply Def.all
  apply Def.allTuple
  apply Def.allTuple
  let β := ((Empty ⊕ Unit) ⊕ Fin k) ⊕ Fin k
  let u : β := .inl (.inl (.inr ()))
  let x : Fin k → β := fun i => .inl (.inr i)
  let y : Fin k → β := Sum.inr
  apply Def.imp (block_def n x b)
  apply Def.imp
  · apply Def.allFin
    exact fun i => edge_def n u (x i) (y i)
  exact block_def (n+1) y b

/-- Image as a set, allowing two unrelated representatives to merge. -/
def Image (M : Model) (n u : ℕ) (x : Fin k → ℕ) (y : Fin m → ℕ) : Prop :=
  (∀ i t, edge M n u (x i) t → ∃ j, t = y j) ∧ ∀ j, ∃ i, edge M n u (x i) (y j)

theorem image_def (n : ℕ) (u : α) (x : Fin k → α) (y : Fin m → α) :
    Def (fun (M : Model) v => Image M n (v u) (v ∘ x) (v ∘ y)) := by
  unfold Image
  apply Def.and
  · apply Def.allFin
    intro i
    apply Def.all
    apply Def.imp (edge_def n (Sum.inl u) (Sum.inl (x i)) (Sum.inr ()))
    apply Def.exFin
    intro j
    exact Def.var (Sum.inr ()) (Sum.inl (y j))
  apply Def.allFin
  intro j
  apply Def.exFin
  exact fun i => edge_def n u (x i) (y j)

def Forward (M : Model) (n k m r : ℕ) : Prop :=
  ∀ u (x : Fin k → ℕ) (y : Fin m → ℕ) (z : Fin r → ℕ) s t,
    Image M n u x y → Closure M (n+1) (K.N (n+1)) u y z →
    deadline M n x s → deadline M (n+1) z t → ¬lt M s t

theorem forward_elementary (n k m r) : Elementary (fun M => K.Forward M n k m r) := by
  unfold Forward
  apply Def.sentence
  apply Def.all
  apply Def.allTuple
  apply Def.allTuple
  apply Def.allTuple
  apply Def.all
  apply Def.all
  let β := (((((Empty ⊕ Unit) ⊕ Fin k) ⊕ Fin m) ⊕ Fin r) ⊕ Unit) ⊕ Unit
  let u : β := .inl (.inl (.inl (.inl (.inl (.inr ())))))
  let x : Fin k → β := fun i => .inl (.inl (.inl (.inl (.inr i))))
  let y : Fin m → β := fun i => .inl (.inl (.inl (.inr i)))
  let z : Fin r → β := fun i => .inl (.inl (.inr i))
  let s : β := .inl (.inr ())
  let t : β := .inr ()
  exact (image_def n u x y).imp ((closure_def (n+1) (K.N (n+1)) u y z).imp
    ((deadline_def n x s).imp ((deadline_def (n+1) z t).imp (lt_def s t).neg)))

def Transport (M : Model) (n : ℕ) : Prop :=
  (∀ k m, K.Cut M n k m) ∧ (∀ k b, Carries M n k b) ∧ ∀ k m r, K.Forward M n k m r

theorem transport_elementary (n) : Elementary (fun M => K.Transport M n) := by
  unfold Transport
  apply Elementary.and
  · apply Elementary.scheme
    intro k
    apply Elementary.scheme
    exact K.cut_elementary n k
  apply Elementary.and
  · apply Elementary.scheme
    intro k
    apply Elementary.scheme
    exact carries_elementary n k
  apply Elementary.scheme
  intro k
  apply Elementary.scheme
  intro m
  apply Elementary.scheme
  exact K.forward_elementary n k m

def LocalTheory (M : Model) : Prop :=
  Skeleton M ∧ RowTheory M ∧ ∀ n, K.Blocks M n ∧ K.Deadlines M n ∧ K.Transport M n

theorem localTheory_elementary : Elementary K.LocalTheory := by
  unfold LocalTheory
  apply Elementary.and skeleton_elementary
  apply Elementary.and rowTheory_elementary
  apply Elementary.scheme
  intro n
  exact (K.blocks_elementary n).and ((K.deadlines_elementary n).and (K.transport_elementary n))

end Menu
end
end Transfer.Concrete
#print axioms Transfer.Concrete.Menu.localTheory_elementary

