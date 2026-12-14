/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Normal
import Transfer.Attachments
import Mathlib.Data.List.OfFn

/-!
# The finite copy test and the two directions of the label argument

All labels are actual elements of one structure. When comparing two diagrams
the label structures are identified in advance. A finite diagram is presented
by the predecessor set of a distinguished vertex, allowing the vertex names
of a larger diagram to remain in use. Only the relations and lists inside
that predecessor set matter.

`Admissible` is recursive on the number of vertices. `copies` deduces the
extension test used by the countable back-and-forth, and `recovers` reads
the input sentence from the local tests. `construct` applies the countable
construction to this specific predicate under a finite extension hypothesis.
-/

namespace Transfer.Normal.Admission

open Lift

universe u
variable {A V W : Type} {R : ℕ → Type u} {σ : Formula R 0}

/-- Only the vertices below `top` are part of the diagram. -/
structure Diagram (A : Type) where
  U : Type
  r : U → U → Prop
  l : U → List A
  top : U
  finite : {x | r x top}.Finite

namespace Diagram

variable (D : Diagram A)

noncomputable def size := D.finite.toFinset.card

/-- The local order and list conditions. The `trans` field also says
that no vertex outside the diagram can lie below one inside it. -/
structure Laws : Prop where
  root : D.r D.top D.top
  refl : ∀ x, D.r x D.top → D.r x x
  trans : ∀ {x y z}, D.r z D.top → D.r x y → D.r y z → D.r x z
  antisymm : ∀ {x y}, D.r y D.top → D.r x y → D.r y x → x = y
  joins : ∀ x y, D.r x D.top → D.r y D.top →
    ∃ j, D.r j D.top ∧ D.r x j ∧ D.r y j ∧
      ∀ z, D.r z D.top → D.r x z → D.r y z → D.r j z
  lists : ∀ x, D.r x D.top → D.l x ≠ [] ∧ (D.l x).Nodup
  mono : ∀ {x y}, D.r y D.top → D.r x y → ∀ a ∈ D.l x, a ∈ D.l y

theorem size_pos (h : D.Laws) : 0 < D.size :=
  Finset.card_pos.mpr ⟨D.top, D.finite.mem_toFinset.mpr h.root⟩

def lower (s : D.U) : Set A := {a | ∃ t, D.r t s ∧ t ≠ s ∧ a ∈ D.l t}

def part (P : D.U → Prop) := (∀ x, ¬P x) ∨ ∃ v, P v ∧ ∀ x, P x ↔ D.r x v

end Diagram

/-- A chain of length n from an upper bound of the identified part.
Starting at the greatest vertex in the part is permitted. -/
inductive Span (r : V → V → Prop) (P : V → Prop) : V → ℕ → Prop
  | zero (x : V) (h : ∀ y, P y → r y x) : Span r P x 0
  | step {x y : V} {n : ℕ} (h : Span r P x n) (hxy : r x y) (hne : x ≠ y) :
      Span r P y (n+1)

/-- Starting from the formal bottom gives one more step when the
identified part is empty. -/
def Distance (r : V → V → Prop) (P : V → Prop) (s : V) (m : ℕ) : Prop :=
  ∃ n, Span r P s n ∧ (2*m ≤ n ∨ ((∀ x, ¬P x) ∧ 2*m ≤ n+1))

/-- A partial identification of closed parts respecting all list positions. -/
structure Identify (B D : Diagram A) (p : B.U → D.U → Prop) : Prop where
  dom : B.part (fun x => ∃ y, p x y)
  cod : D.part (fun y => ∃ x, p x y)
  order : ∀ {x x' y y'}, p x y → p x' y' → (B.r x x' ↔ D.r y y')
  labels : ∀ {x y}, p x y → B.l x = D.l y

/-- Extend the identification to all of B with image a principal ideal
strictly below s. -/
def Copy (B D : Diagram A) (s : D.U) (p : B.U → D.U → Prop) : Prop :=
  ∃ q, Identify B D q ∧ (∀ x y, p x y → q x y) ∧
    (∀ x, (∃ y, q x y) ↔ B.r x B.top) ∧
    ∀ x y, q x y → D.r y s ∧ y ≠ s

variable (E : Table (Name σ) A) (c : Codes σ)

/-- The two tests at a vertex of D. The extra size inequality is
automatic from the distance condition, as proved below. -/
def AtVertex (D : Diagram A) (s : D.U)
    (smaller : ∀ B : Diagram A, B.size < D.size → Prop) : Prop :=
  (∀ n, Span D.r (fun _ => False) s n →
    Supplies σ E c (D.lower s) {a | a ∈ D.l s} n) ∧
  ∀ (B : Diagram A) (h : B.size < D.size), smaller B h →
    ∀ p, Identify B D p →
      (∀ x y, p x y → B.r x B.top ∧ D.r y s ∧ y ≠ s) →
      Distance D.r (fun y => ∃ x, p x y) s B.size →
      (∀ a ∈ B.l B.top, a ∈ D.lower s) → Copy B D s p

/-- Definition 2.1 with actual labels from the structure interpreting E. -/
def Admissible (D : Diagram A) : Prop :=
  D.Laws ∧ ∀ s, D.r s D.top → AtVertex E c D s (fun B _ => Admissible B)
termination_by D.size
decreasing_by assumption

namespace Diagram

variable {D : Diagram A}

/-- A strict chain of n steps uses at least n+1 distinct vertices. -/
theorem chain_bound (h : D.Laws) {P : D.U → Prop} {s : D.U} {n : ℕ}
    (hs : D.r s D.top) (f : Span D.r P s n) :
    ∃ F : Finset D.U, (∀ x ∈ F, D.r x s) ∧ n < F.card := by
  classical
  induction f with
  | zero x _ =>
    exact ⟨{x}, by simpa using h.refl x hs, by simp⟩
  | @step x y n _ hxy ne ih =>
    have hx := h.trans h.root hxy hs
    obtain ⟨F, hF, hn⟩ := ih hx
    have hy : y ∉ F := fun hy => ne (h.antisymm hs hxy (hF y hy))
    refine ⟨insert y F, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h.refl _ hs
      · exact h.trans hs (hF _ hz) hxy
    · rw [Finset.card_insert_of_notMem hy]
      exact Nat.succ_lt_succ hn

theorem span_lt (h : D.Laws) {P : D.U → Prop} {s : D.U} {n : ℕ}
    (hs : D.r s D.top) (f : Span D.r P s n) : n < D.size := by
  obtain ⟨F, hF, hn⟩ := chain_bound h hs f
  apply lt_of_lt_of_le hn
  apply Finset.card_le_card
  intro x hx
  exact D.finite.mem_toFinset.mpr (h.trans h.root (hF _ hx) hs)

theorem distance_lt (h : D.Laws) {P : D.U → Prop} {s : D.U} {m : ℕ}
    (hs : D.r s D.top) (f : Distance D.r P s m) : m < D.size := by
  obtain ⟨n, hn, hd⟩ := f
  have bound := span_lt h hs hn
  omega

end Diagram

/-- The copy implication with its redundant recursive size inequality removed. -/
theorem copy_of_admissible {B D : Diagram A} (hB : Admissible E c B)
    (hD : Admissible E c D) {s : D.U} (hs : D.r s D.top)
    {p : B.U → D.U → Prop} (hp : Identify B D p)
    (inside : ∀ x y, p x y → B.r x B.top ∧ D.r y s ∧ y ≠ s)
    (far : Distance D.r (fun y => ∃ x, p x y) s B.size)
    (labels : ∀ a ∈ B.l B.top, a ∈ D.lower s) : Copy B D s p := by
  rw [Admissible] at hD
  exact (hD.2 s hs).2 B (Diagram.distance_lt hD.1 hs far) hB p hp inside far labels

section Charts

variable [SemilatticeSup V] [SemilatticeSup W]

def view (X : Chart V A) (v : V) : Diagram A where
  U := V
  r := (· ≤ ·)
  l := X.labels
  top := v
  finite := X.finite v

def Valid (X : Chart V A) : Prop := ∀ v, Admissible E c (view X v)

theorem span_of_far {P : V → Prop} {s : V} {n : ℕ} (h : Far P s n) :
    Span (· ≤ ·) P s n := by
  induction h with
  | zero x h => exact .zero x h
  | step _ hxy ih => exact .step ih hxy.le hxy.ne

theorem under_of_far {P : V → Prop} {s : V} {n : ℕ} (h : Far P s n) :
    ∀ y, P y → y ≤ s := by
  induction h with
  | zero _ h => exact h
  | step _ hxy ih => exact fun y hy => (ih y hy).trans hxy.le

theorem below_of_far {P : V → Prop} {s : V} {n : ℕ} (h : Far P s (n+1)) :
    ∀ y, P y → y < s := by
  cases h with
  | step h hxy => exact fun y hy => lt_of_le_of_lt (under_of_far h y hy) hxy

/-- Every admissible ideal in the first chart can be requested inside
the second. The hypotheses concern the two charts separately. -/
theorem copies {X : Chart V A} {Y : Chart W A}
    (hx : Valid E c X) (hy : Valid E c Y) :
    Copies X Y (fun x => (X.finite x).toFinset.card) := by
  intro p hp v hdom s hfar hl
  have h : Identify (view X v) (view Y s) p := by
    refine ⟨?_, ?_, hp.order, hp.labels⟩
    · rcases hp.dom with h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, (hu u).mpr le_rfl, hu⟩
    · rcases hp.cod with h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, (hu u).mpr le_rfl, hu⟩
  have inside (x y) (hxy : p x y) : x ≤ v ∧ y ≤ s ∧ y ≠ s :=
    ⟨hdom x y hxy, (below_of_far hfar y ⟨x, hxy⟩).le, (below_of_far hfar y ⟨x, hxy⟩).ne⟩
  have far : Distance (· ≤ ·) (fun y => ∃ x, p x y) s (view X v).size :=
    ⟨_, span_of_far hfar, Or.inl (Nat.le_succ _)⟩
  have labels (a) (ha : a ∈ X.labels v) : a ∈ (view Y s).lower s := by
    obtain ⟨t, ht, hat⟩ := hl a ha
    exact ⟨t, ht.le, ht.ne, hat⟩
  obtain ⟨q, hq, he, hd, hb⟩ :=
    copy_of_admissible E c (hx v) (hy s) (s := s) le_rfl h inside far labels
  refine ⟨q, ⟨?_, ?_, hq.order, hq.labels⟩, he, hd, fun x y hxy =>
    lt_of_le_of_ne (hb x y hxy).1 (hb x y hxy).2⟩
  · exact Or.inr ⟨v, hd⟩
  · rcases hq.cod with h | ⟨u, _, hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, hu⟩

theorem isomorphic [Infinite V] [Infinite W] [Countable V] [Countable W]
    {X : Chart V A} {Y : Chart W A} (hx : Valid E c X) (hy : Valid E c Y) :
    ∃ e : V ≃ W, (∀ u v, u ≤ v ↔ e u ≤ e v) ∧ ∀ u, X.labels u = Y.labels (e u) :=
  Lift.isomorphic (copies E c hx hy) (copies E c hy hx)

/-- Every input tuple is eventually in a proper earlier list and the
height of an upper vertex can be made larger than its request index. -/
theorem requests [Infinite V] {X : Chart V A} (hx : Valid E c X) : Requests σ E := by
  intro n P x
  obtain ⟨t, ht⟩ := cover_finite (D := fun w => {a | a ∈ X.labels w})
    (fun _ _ h _ ha => X.mono h _ ha) X.cover (Set.finite_range x)
  obtain ⟨s, hs, hfar⟩ := Lift.far X (P := fun _ => False)
    (Or.inl (fun _ => id)) t (c ⟨n, P⟩)
  have had := hx s
  rw [Admissible] at had
  have inputs (j) : x j ∈ (view X s).lower s :=
    ⟨t, hs.le, hs.ne, ht (Set.mem_range_self j)⟩
  obtain ⟨a, _, ha⟩ := (had.2 s le_rfl).1 _ (span_of_far (V := V) hfar) n P (Nat.le_succ _) x inputs
  exact ⟨a, ha⟩

/-- The labels already interpreted on the limit satisfy the original
sentence as soon as every finite top list is an allowed induced diagram. -/
theorem recovers [Infinite V] [Nonempty A] {X : Chart V A} (hx : Valid E c X)
    (M : Table R A) (allow : ∀ t, Allowed σ M E {a | a ∈ X.labels t}) :
    σ.eval M Fin.elim0 ∧ E = expand σ M := by
  apply (normal_form σ M E).mpr
  refine ⟨⟨?_, ?_⟩, requests E c hx⟩
  · intro n P x a
    obtain ⟨t, ht⟩ := cover_finite (D := fun w => {b | b ∈ X.labels w})
      (fun _ _ h _ hb => X.mono h _ hb) X.cover ((Set.finite_range x).insert a)
    let B := {b | b ∈ X.labels t}
    let y : Fin n → B := fun i => ⟨x i, ht (Or.inr (Set.mem_range_self i))⟩
    let b : B := ⟨a, ht (Set.mem_insert _ _)⟩
    let f : B ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
    exact ((rule σ P).universal_pull M E P y b f).mp ((allowed_universal σ (allow t)).1 n P y b)
  · obtain ⟨t⟩ := (inferInstance : Nonempty V)
    have h := (allowed_universal σ (allow t)).2
    unfold pull at h
    rw [show (Subtype.val ∘ (Fin.elim0 : Fin 0 → {b | b ∈ X.labels t})) =
      (Fin.elim0 : Fin 0 → A) from Subsingleton.elim _ _] at h
    exact h

end Charts

open Construction

/-- A test on the finite code of an ideal. Quantifying over presentations
avoids any choice of values outside the ideal. -/
def test (t : ℕ) (I : IdealCode A) : Prop :=
  ∀ (r : ℕ → ℕ → Prop) (l : ℕ → List A), ideal r l t = I →
    ∀ h : {x | r x t}.Finite, Admissible E c ⟨ℕ, r, l, t, h⟩

theorem construct [Nonempty A] [Countable A] (h : TopStep (test E c)) :
    ∃ (s : SemilatticeSup ℕ) (X : @Chart ℕ A s), @Valid A ℕ R σ E c s X := by
  obtain ⟨s, X, hX⟩ := Construction.construct h
  refine ⟨s, X, ?_⟩
  intro t
  exact hX t _ _ rfl (@Chart.finite ℕ A s X t)

/-! ## Completing the top label list

A shape is a finite poset on 0 through n, with n as its greatest element.
The list at n is ignored. A prepared shape has admissible proper ideals
and already contains the required copies below n. The finite demand
construction needed to produce such a shape is isolated in `CanPrepare`.
-/

structure Shape (A : Type) where
  n : ℕ
  r : ℕ → ℕ → Prop
  l : ℕ → List A
  mem : ∀ {x y}, r x y → x ≤ n ∧ y ≤ n
  top : ∀ {x}, x ≤ n → r x n
  refl : ∀ {x}, x ≤ n → r x x
  antisymm : ∀ {x y}, r x y → r y x → x = y
  trans : ∀ {x y z}, r x y → r y z → r x z
  join : ∀ {x y}, x ≤ n → y ≤ n → ∃ j, Join r x y j
  mono : ∀ {x y}, y ≠ n → r x y → ∀ a ∈ l x, a ∈ l y

namespace Shape

variable (S : Shape A)

theorem finite : {x | S.r x S.n}.Finite := by
  apply (Set.finite_range (fun i : Fin (S.n+1) => i.val)).subset
  exact fun x h => ⟨⟨x, Nat.lt_succ_of_le (S.mem h).1⟩, rfl⟩

abbrev frame : Diagram A := ⟨ℕ, S.r, S.l, S.n, S.finite⟩

theorem lower_finite : (S.frame.lower S.n).Finite := by
  have h : (⋃ i : Fin (S.n+1), {a | a ∈ S.l i.val}).Finite :=
    Set.finite_iUnion (fun _ => by simp)
  apply h.subset
  rintro a ⟨x, hx, _, ha⟩
  exact Set.mem_iUnion.mpr ⟨⟨x, Nat.lt_succ_of_le (S.mem hx).1⟩, ha⟩

/-- These conditions do not use the value of `l n`. The copy requirement
only uses lists at vertices strictly below the top. -/
structure Prepared : Prop where
  old : ∀ x, x < S.n → test E c x (ideal S.r S.l x)
  copies : ∀ (B : Diagram A), Admissible E c B →
    ∀ p, Identify B S.frame p →
      (∀ x y, p x y → B.r x B.top ∧ S.r y S.n ∧ y ≠ S.n) →
      Distance S.r (fun y => ∃ x, p x y) S.n B.size →
      (∀ a ∈ B.l B.top, a ∈ S.frame.lower S.n) → Copy B S.frame S.n p

/-- This agreement is all that survives if the list of the new top
is changed and the finite ideal is recoded in a larger diagram. -/
structure Agrees (r : ℕ → ℕ → Prop) (l : ℕ → List A) : Prop where
  support : ∀ x, r x S.n ↔ x ≤ S.n
  below : ∀ y, y ≤ S.n → ∀ x, r x y ↔ S.r x y
  lists : ∀ y, y < S.n → l y = S.l y

variable {S} {r : ℕ → ℕ → Prop} {l : ℕ → List A}

theorem Agrees.subcode (h : S.Agrees r l) {x} (hx : x < S.n) :
    ideal r l x = ideal S.r S.l x := by
  ext z
  change (r z.1 x ∧ z.2.1 = l z.1 ∧ z.2.2 = fun w => r w z.1) ↔
    (S.r z.1 x ∧ z.2.1 = S.l z.1 ∧ z.2.2 = fun w => S.r w z.1)
  rw [h.below x hx.le]
  apply and_congr_right
  intro hz
  have hy := lt_of_le_of_ne (S.mem hz).1 (fun e =>
    hx.ne (S.antisymm (S.top hx.le) (e ▸ hz : S.r S.n x)))
  rw [h.lists z.1 hy, show (fun w => r w z.1) = (fun w => S.r w z.1)
    from funext fun w => propext (h.below _ hy.le w)]

theorem Agrees.lower (h : S.Agrees r l) {f : {x | r x S.n}.Finite} :
    (Diagram.mk ℕ r l S.n f).lower S.n = S.frame.lower S.n := by
  ext a
  constructor
  · rintro ⟨y, hy, hn, ha⟩
    have ht := lt_of_le_of_ne ((h.support y).mp hy) hn
    exact ⟨y, S.top ht.le, hn, by change a ∈ S.l y; rw [← h.lists y ht]; exact ha⟩
  · rintro ⟨y, hy, hn, ha⟩
    have ht := lt_of_le_of_ne (S.mem hy).1 hn
    exact ⟨y, (h.support y).mpr ht.le, hn, by change a ∈ l y; rw [h.lists y ht]; exact ha⟩

theorem Agrees.span (h : S.Agrees r l) {P : ℕ → Prop} {x m} (hx : x ≤ S.n)
    (p : Span r P x m) : Span S.r P x m := by
  induction p with
  | zero x hu => exact .zero x (fun y hy => (h.below x hx y).mp (hu y hy))
  | @step x y n _ hxy ne ih =>
    have h' := (h.below y hx x).mp hxy
    exact .step (ih (S.mem h').1) h' ne

theorem Agrees.distance (h : S.Agrees r l) {P : ℕ → Prop} {m}
    (p : Distance r P S.n m) : Distance S.r P S.n m := by
  obtain ⟨n, hn, hbound⟩ := p
  exact ⟨n, h.span le_rfl hn, hbound⟩

theorem Agrees.identify (h : S.Agrees r l) {f : {x | r x S.n}.Finite}
    {B : Diagram A} {p : B.U → ℕ → Prop} (below : ∀ x y, p x y → y < S.n) :
    Identify B ⟨ℕ,r,l,S.n,f⟩ p ↔ Identify B S.frame p := by
  constructor
  · intro hp
    refine ⟨hp.dom, ?_, ?_, ?_⟩
    · rcases hp.cod with he | ⟨v, ⟨x,hx⟩, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨v, ⟨x,hx⟩, fun y => (hv y).trans (h.below v (below x v hx).le y)⟩
    · intro x x' y y' hxy hx'y'
      exact (hp.order hxy hx'y').trans (h.below y' (below x' y' hx'y').le y)
    · intro x y hxy
      exact (hp.labels hxy).trans (h.lists y (below x y hxy))
  · intro hp
    refine ⟨hp.dom, ?_, ?_, ?_⟩
    · rcases hp.cod with he | ⟨v, ⟨x,hx⟩, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨v, ⟨x,hx⟩, fun y => (hv y).trans (h.below v (below x v hx).le y).symm⟩
    · intro x x' y y' hxy hx'y'
      exact (hp.order hxy hx'y').trans (h.below y' (below x' y' hx'y').le y).symm
    · intro x y hxy
      exact (hp.labels hxy).trans (h.lists y (below x y hxy)).symm

theorem Prepared.old_admissible (h : Prepared E c S) {x} (hx : x < S.n)
    (agree : S.Agrees r l) :
    ∃ f : {y | r y x}.Finite, Admissible E c ⟨ℕ,r,l,x,f⟩ := by
  have fin : {y | r y x}.Finite := by
    apply S.finite.subset
    exact fun y hy => S.trans ((agree.below x hx.le y).mp hy) (S.top hx.le)
  exact ⟨fin, h.old x hx r l (agree.subcode hx) fin⟩

theorem Prepared.top_copy (h : Prepared E c S) (agree : S.Agrees r l)
    {f : {x | r x S.n}.Finite} {B : Diagram A} (hB : Admissible E c B)
    {p : B.U → ℕ → Prop} (hp : Identify B ⟨ℕ,r,l,S.n,f⟩ p)
    (inside : ∀ x y, p x y → B.r x B.top ∧ r y S.n ∧ y ≠ S.n)
    (far : Distance r (fun y => ∃ x, p x y) S.n B.size)
    (labels : ∀ a ∈ B.l B.top, a ∈ (Diagram.mk ℕ r l S.n f).lower S.n) :
    Copy B ⟨ℕ,r,l,S.n,f⟩ S.n p := by
  have small (x y) (hxy : p x y) : y < S.n :=
    lt_of_le_of_ne ((agree.support y).mp (inside x y hxy).2.1) (inside x y hxy).2.2
  have hi (x y) (hxy : p x y) := And.intro (inside x y hxy).1
    (And.intro (S.top (small x y hxy).le) (small x y hxy).ne)
  rw [agree.lower] at labels
  obtain ⟨q, hq, he, hd, hq'⟩ := h.copies B hB p ((agree.identify small).mp hp)
    hi (agree.distance far) labels
  have sm (x) (y : ℕ) (hxy : q x y) : y < S.n :=
    lt_of_le_of_ne (S.mem (hq' x y hxy).1).1 (hq' x y hxy).2
  exact ⟨q, (agree.identify sm).mpr hq, he, hd, fun x y hxy =>
    ⟨(agree.support y).mpr (sm x y hxy).le, (sm x y hxy).ne⟩⟩

/-- Conditions imposed on the final list after all proper ideals have
been supplied. It suffices to look up requests of index at most the
number of vertices, even when some of the labels are new. -/
structure TopList (S : Shape A) (L : List A) : Prop where
  nonempty : L ≠ []
  nodup : L.Nodup
  contains : ∀ a ∈ S.frame.lower S.n, a ∈ L
  supplies : Supplies σ E c (S.frame.lower S.n) {a | a ∈ L} S.frame.size

theorem choose_top [Nonempty A] (S : Shape A) (requests : Requests σ E) (a : A) :
    ∃ L : List A, TopList E c S L ∧ a ∈ L := by
  classical
  obtain ⟨D, hD, _, hL, hF, hs⟩ := finite_supply σ requests c S.frame.size
    S.lower_finite (Set.finite_singleton a)
  let L := hD.toFinset.toList
  have mem (b : A) : b ∈ L ↔ b ∈ D :=
    Finset.mem_toList.trans hD.mem_toFinset
  have ha := (mem a).mpr (hF (Set.mem_singleton a))
  refine ⟨L, ⟨?_, Finset.nodup_toList _, fun b hb => (mem b).mpr (hL hb), ?_⟩, ha⟩
  · intro e
    rw [e] at ha
    exact List.not_mem_nil ha
  · intro n P hc x hx
    obtain ⟨b, hb, h⟩ := hs n P hc x hx
    exact ⟨b, (mem b).mpr hb, h⟩

theorem Agrees.size_le (h : S.Agrees r l) (f : {x | r x S.n}.Finite) :
    (Diagram.mk ℕ r l S.n f).size ≤ S.frame.size := by
  apply Finset.card_le_card
  intro x hx
  exact S.finite.mem_toFinset.mpr (S.top ((h.support x).mp (f.mem_toFinset.mp hx)))

theorem Prepared.laws (h : Prepared E c S) (g : S.Agrees r l)
    (L : TopList E c S (l S.n)) (f : {x | r x S.n}.Finite) :
    (Diagram.mk ℕ r l S.n f).Laws := by
  refine ⟨(g.support _).mpr le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxn := (g.support x).mp hx
    exact (g.below x hxn x).mpr (S.refl hxn)
  · intro x y z hz hxy hyz
    have hzn := (g.support z).mp hz
    have yz := (g.below z hzn y).mp hyz
    exact (g.below z hzn x).mpr (S.trans ((g.below y (S.mem yz).1 x).mp hxy) yz)
  · intro x y hy hxy hyx
    have xy := (g.below y ((g.support y).mp hy) x).mp hxy
    exact S.antisymm xy ((g.below x (S.mem xy).1 y).mp hyx)
  · intro x y hx hy
    obtain ⟨j, h1, h2, least⟩ := S.join ((g.support x).mp hx) ((g.support y).mp hy)
    have hj := (S.mem h1).2
    refine ⟨j, (g.support j).mpr hj, (g.below j hj x).mpr h1, (g.below j hj y).mpr h2, ?_⟩
    intro z hz xz yz
    have hr := g.below z ((g.support z).mp hz)
    exact (hr j).mpr (least z ((hr x).mp xz) ((hr y).mp yz))
  · intro x hx
    have hx' := (g.support x).mp hx
    rcases hx'.eq_or_lt with eq | lt
    · subst x
      exact ⟨L.nonempty, L.nodup⟩
    · obtain ⟨f', had⟩ := h.old_admissible E c lt g
      rw [Admissible] at had
      exact had.1.lists x had.1.root
  · intro x y hy hxy a ha
    have hy' := (g.support y).mp hy
    have xy := (g.below y hy' x).mp hxy
    have hx' := (S.mem xy).1
    change a ∈ l x at ha
    change a ∈ l y
    rcases hy'.eq_or_lt with eq | lt
    · subst y
      rcases hx'.eq_or_lt with eq | lt
      · exact eq ▸ ha
      · rw [g.lists x lt] at ha
        exact L.contains a ⟨x, xy, lt.ne, ha⟩
    · have lt' := lt_of_le_of_ne hx' (fun e =>
        lt.ne (S.antisymm (S.top lt.le) (e ▸ xy : S.r S.n y)))
      rw [g.lists x lt'] at ha
      rw [g.lists y lt]
      exact S.mono lt.ne xy a ha

/-- Every test at a proper predecessor is inherited, including the
recursive part. The chain bound is what lets us invoke that smaller
ideal's recursive implication. -/
theorem Prepared.admissible (h : Prepared E c S) (g : S.Agrees r l)
    (L : TopList E c S (l S.n)) (f : {x | r x S.n}.Finite) :
    Admissible E c ⟨ℕ,r,l,S.n,f⟩ := by
  have law := h.laws E c g L f
  rw [Admissible]
  refine ⟨law, ?_⟩
  intro s hs
  rcases ((g.support s).mp hs).eq_or_lt with eq | lt
  · subst s
    constructor
    · intro m hm n P hc x hx
      have bound := (Diagram.span_lt law law.root hm).le.trans (g.size_le f)
      rw [g.lower] at hx
      exact L.supplies n P (hc.trans bound) x hx
    · intro B _ hB p hp inside far labels
      exact h.top_copy E c g hB hp inside far labels
  · obtain ⟨f', had⟩ := h.old_admissible E c lt g
    have hsub := had
    rw [Admissible] at hsub
    refine ⟨(hsub.2 s hsub.1.root).1, ?_⟩
    intro B _ hB p hp inside far labels
    have hp' : Identify B ⟨ℕ,r,l,s,f'⟩ p := ⟨hp.dom,hp.cod,hp.order,hp.labels⟩
    obtain ⟨q,hq,he,hd,hbelow⟩ :=
      copy_of_admissible E c hB had (s := s) hsub.1.root hp' inside far labels
    exact ⟨q, ⟨hq.dom,hq.cod,hq.order,hq.labels⟩, he, hd, hbelow⟩

def fill (S : Shape A) (L : List A) (x : ℕ) := if x = S.n then L else S.l x

theorem fill_agrees {L : List A}
    (e : ideal r l S.n = ideal S.r (S.fill L) S.n) : S.Agrees r l ∧ l S.n = L := by
  have forward (x) (hx : r x S.n) :
      S.r x S.n ∧ l x = S.fill L x ∧ (fun y => r y x) = fun y => S.r y x := by
    have h : (x, l x, fun y => r y x) ∈ ideal r l S.n := ⟨hx,rfl,rfl⟩
    rw [e] at h
    exact h
  have backward (x) (hx : x ≤ S.n) : r x S.n := by
    have h : (x, S.fill L x, fun y => S.r y x) ∈ ideal S.r (S.fill L) S.n :=
      ⟨S.top hx,rfl,rfl⟩
    rw [← e] at h
    exact h.1
  refine ⟨⟨fun x => ⟨fun hx => (S.mem (forward x hx).1).1, backward x⟩,
    fun y hy x => Iff.of_eq (congrFun (forward y (backward y hy)).2.2 x), ?_⟩, ?_⟩
  · intro x hx
    simpa [fill, hx.ne] using (forward x (backward x hx.le)).2.1
  · simpa [fill] using (forward S.n (backward S.n le_rfl)).2.1

/-- Finish a prepared top by adding any one prescribed element and
the finitely many needed answers. This leaves all old ideals unchanged. -/
theorem Prepared.finish [Nonempty A] (h : Prepared E c S)
    (req : Requests σ E) (a : A) :
    ∃ Q : Piece (test E c), Q.size = S.n+1 ∧ Q.r = S.r ∧
      (∀ x, x < S.n → Q.l x = S.l x) ∧ a ∈ Q.l Q.top := by
  obtain ⟨L, hL, ha⟩ := choose_top E c S req a
  have g : S.Agrees S.r (S.fill L) :=
    (fill_agrees (S := S) (L := L) (r := S.r) (l := S.fill L) rfl).1
  have htop : S.fill L S.n = L := by simp [fill]
  have hl : TopList E c S (S.fill L S.n) := htop.symm ▸ hL
  have laws := h.laws E c g hl S.finite
  have good {x} (hx : x < S.n + 1) : test E c x (ideal S.r (S.fill L) x) := by
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with rfl | lt
    · intro r l he f
      obtain ⟨g', hl'⟩ := fill_agrees (S := S) (L := L) he
      exact h.admissible E c g' (hl'.symm ▸ hL) f
    · rw [g.subcode lt]
      exact h.old x lt
  let Q : Piece (test E c) :=
    { size := S.n+1
      r := S.r
      l := S.fill L
      mem := fun hx => ⟨Nat.lt_succ_of_le (S.mem hx).1, Nat.lt_succ_of_le (S.mem hx).2⟩
      refl := fun hx => S.refl (Nat.le_of_lt_succ hx)
      trans := S.trans
      antisymm := S.antisymm
      join := fun hx hy => S.join (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)
      mono := fun hxy => laws.mono (S.top (S.mem hxy).2) hxy
      good := good
      top := S.n
      top_mem := Nat.lt_succ_self _
      greatest := fun hx => S.top (Nat.le_of_lt_succ hx) }
  exact ⟨Q, rfl, rfl, g.lists, show a ∈ S.fill L S.n from htop.symm ▸ ha⟩

/-- The first stage has no proper predecessor. -/
def initial (A : Type) : Shape A where
  n := 0
  r x y := x = 0 ∧ y = 0
  l _ := []
  mem h := ⟨h.1.le, h.2.le⟩
  top h := ⟨Nat.eq_zero_of_le_zero h, rfl⟩
  refl h := ⟨Nat.eq_zero_of_le_zero h, Nat.eq_zero_of_le_zero h⟩
  antisymm h _ := h.1.trans h.2.symm
  trans h g := ⟨h.1, g.2⟩
  join hx hy := ⟨0, ⟨Nat.eq_zero_of_le_zero hx,rfl⟩, ⟨Nat.eq_zero_of_le_zero hy,rfl⟩,
    fun _ h _ => ⟨rfl,h.2⟩⟩
  mono ne h := (ne h.2).elim

theorem initial_prepared : Prepared E c (initial A) := by
  constructor
  · intro x hx
    exact (Nat.not_lt_zero x hx).elim
  · intro B had p _ _ dist _
    obtain ⟨m, hm, hb⟩ := dist
    have hm0 : m = 0 := by
      cases hm with
      | zero => rfl
      | step _ h ne => exact (ne (h.1.trans h.2.symm)).elim
    rw [Admissible] at had
    have pos := B.size_pos had.1
    omega

end Shape

/-- The remaining finite extension assertion. Prepare the existing
piece for the addition of a new top. No witness selection or label
list at that top is required here. -/
def CanPrepare : Prop :=
  ∀ P : Piece (test E c), ∃ S : Shape A, Shape.Prepared E c S ∧ P.size ≤ S.n ∧
    (∀ x, x < P.size → ∀ y, S.r y x ↔ P.r y x) ∧ (∀ x, x < P.size → S.l x = P.l x)

theorem top_step [Nonempty A] (req : Requests σ E) (prep : CanPrepare E c) :
    TopStep (test E c) := by
  constructor
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨Q, _⟩ := (Shape.initial_prepared E c).finish E c req a
    exact ⟨Q⟩
  · intro P a
    obtain ⟨S, h, hn, hr, hl⟩ := prep P
    obtain ⟨Q, he, he', hq, ha⟩ := h.finish E c req a
    have lt : P.size < Q.size := he.symm ▸ Nat.lt_succ_of_le hn
    refine ⟨Q, ⟨lt.le, ?_, ?_⟩, lt, ha⟩
    · intro x hx y
      rw [he']
      exact hr x hx y
    · intro x hx
      exact (hq x (lt_of_lt_of_le hx hn)).trans (hl x hx)

theorem present [Nonempty A] [Countable A] (M : Table R A)
    (model : σ.eval M Fin.elim0) (prep : CanPrepare (expand σ M) c) :
    ∃ (s : SemilatticeSup ℕ) (X : @Chart ℕ A s),
      @Valid A ℕ R σ (expand σ M) c s X :=
  construct (expand σ M) c (top_step (expand σ M) c
    (((normal_form σ M _).mp ⟨model, rfl⟩).2) prep)

/-! ## Finitely many demands and termination

Represent a request by its order, its lists, and the graph of the prescribed
identification. These codes retain the actual old vertex names. The finite
set of codes for unsatisfied requests can therefore be compared before and
after an attachment. -/

namespace Schedule

/-- Rows index the vertices of the requested copy. The last coordinates
specify the old vertices, if any, to which the rows are already matched. -/
abbrev Code (A : Type) := Σ m : ℕ,
  (Fin m → Fin m → Prop) × (Fin m → List A) × (Fin m → ℕ → Prop)

def Rows (B : Diagram A) (f : Fin B.size → B.U) :=
  ∀ x, B.r x B.top ↔ ∃ i, f i = x

theorem rows_exist (B : Diagram A) : ∃ f, Rows B f := by
  let xs := B.finite.toFinset.toList
  have len : xs.length = B.size := Finset.length_toList _
  let f (i : Fin B.size) := xs.get (Fin.cast len.symm i)
  refine ⟨f, fun x => ?_⟩
  have mem : x ∈ xs ↔ B.r x B.top := Finset.mem_toList.trans B.finite.mem_toFinset
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem.mpr hx)
    exact ⟨Fin.cast len i, by simpa [f] using hi⟩
  · rintro ⟨i,rfl⟩
    exact mem.mp (List.get_mem _ _)

noncomputable def record (B : Diagram A) (p : B.U → ℕ → Prop) (f : Fin B.size → B.U) : Code A :=
  ⟨B.size, fun i j => B.r (f i) (f j), B.l ∘ f, fun i => p (f i)⟩

def missing (S : Shape A) : Set (Code A) :=
  {d | ∃ (B : Diagram A) (p : B.U → ℕ → Prop) (f : Fin B.size → B.U),
    Rows B f ∧ Admissible E c B ∧ Identify B S.frame p ∧
    (∀ x y, p x y → B.r x B.top ∧ S.r y S.n ∧ y ≠ S.n) ∧
    Distance S.r (fun y => ∃ x, p x y) S.n B.size ∧
    (∀ a ∈ B.l B.top, a ∈ S.frame.lower S.n) ∧
    ¬ Copy B S.frame S.n p ∧ d = record B p f}

private def ListsOn (L : Set A) : Set (List A) :=
  {xs | xs.Nodup ∧ ∀ x ∈ xs, x ∈ L}

private theorem lists_finite {L : Set A} (h : L.Finite) : (ListsOn L).Finite := by
  classical
  have := h.to_subtype
  let pairs := Σ m : Fin (h.toFinset.card+1), Fin m.val → L
  let make (p : pairs) : List A := List.ofFn (fun i => (p.2 i).val)
  apply (Set.finite_range make).subset
  rintro xs ⟨hn, hm⟩
  have hlen : xs.length ≤ h.toFinset.card := by
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card fun x hx => h.mem_toFinset.mpr (hm x (List.mem_toFinset.mp hx))
  let m : Fin (h.toFinset.card+1) := ⟨xs.length, Nat.lt_succ_of_le hlen⟩
  exact ⟨⟨m, fun i => ⟨xs.get i, hm _ (List.get_mem _ _)⟩⟩, List.ofFn_get _⟩

private abbrev Tables (S : Shape A) (m : ℕ) :=
  (Fin m → Fin m → Prop) × (Fin m → ListsOn (S.frame.lower S.n)) × (Fin m → Fin S.n → Prop)

private def unpack (S : Shape A) (m : ℕ) (T : Tables S m) : Code A :=
  ⟨m, T.1, fun i => (T.2.1 i).val, fun i y => ∃ j : Fin S.n, j.val = y ∧ T.2.2 i j⟩

/-- The bound uses only the order. Constant singleton lists allow us
to apply the chain lemma before the actual new list is chosen. -/
private theorem small [Nonempty A] (S : Shape A) {m : ℕ} {P : ℕ → Prop}
    (h : Distance S.r P S.n m) : m < S.frame.size := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let D : Diagram A := ⟨ℕ,S.r,fun _ => [a],S.n,S.finite⟩
  have law : D.Laws := by
    refine ⟨S.top le_rfl, fun _ hx => S.refl (S.mem hx).1,
      fun _ hxy hyz => S.trans hxy hyz, fun _ hxy hyx => S.antisymm hxy hyx, ?_,
      fun _ _ => ⟨by simp [D], by simp [D]⟩, fun _ _ _ ha => ha⟩
    intro x y hx hy
    obtain ⟨j,hxj,hyj,hj⟩ := S.join (S.mem hx).1 (S.mem hy).1
    exact ⟨j,S.top (S.mem hxj).2,hxj,hyj,fun z _ => hj z⟩
  exact Diagram.distance_lt law law.root h

theorem missing_finite [Nonempty A] (S : Shape A) : (missing E c S).Finite := by
  have fin := (lists_finite S.lower_finite).to_subtype
  have hf : (⋃ m : Fin S.frame.size, Set.range (unpack S m.val)).Finite :=
    Set.finite_iUnion fun m => Set.finite_range _
  apply hf.subset
  rintro _ ⟨B,p,f,rows,had,_,inside,dist,labels,_,rfl⟩
  rw [Admissible] at had
  have active (i) := (rows (f i)).mpr ⟨i,rfl⟩
  have lists (i) : B.l (f i) ∈ ListsOn (S.frame.lower S.n) :=
    ⟨(had.1.lists _ (active i)).2, fun a ha => labels a (had.1.mono had.1.root (active i) a ha)⟩
  let T : Tables S B.size :=
    (fun i j => B.r (f i) (f j), fun i => ⟨B.l (f i), lists i⟩, fun i y => p (f i) y.val)
  refine Set.mem_iUnion.mpr ⟨⟨B.size,small S dist⟩, T, ?_⟩
  have he : (fun (i : Fin B.size) y => ∃ j : Fin S.n, j.val = y ∧ p (f i) j.val) =
      (fun i => p (f i)) := by
    funext i y
    apply propext
    constructor
    · rintro ⟨j,rfl,h⟩
      exact h
    · intro h
      have hy := (inside _ _ h).2
      exact ⟨⟨y,lt_of_le_of_ne (S.mem hy.1).1 hy.2⟩,rfl,h⟩
  exact congrArg (fun R' => (⟨B.size, T.1, B.l ∘ f, R'⟩ : Code A)) he

/-- A finite stage of the attachment procedure. `P` is the part with
which the construction began. Its ideals must never change. -/
structure Stage (P : Piece (test E c)) where
  S : Shape A
  old : ∀ x, x < S.n → test E c x (ideal S.r S.l x)
  bound : P.size ≤ S.n
  rel : ∀ x, x < P.size → ∀ y, S.r y x ↔ P.r y x
  marks : ∀ x, x < P.size → S.l x = P.l x

/-- Put one new greatest element above the given piece. -/
def startShape (P : Piece (test E c)) : Shape A where
  n := P.size
  r x y := P.r x y ∨ (x ≤ P.size ∧ y = P.size)
  l := P.l
  mem := by
    rintro x y (h | ⟨hx,hy⟩)
    · exact ⟨(P.mem h).1.le, (P.mem h).2.le⟩
    · exact ⟨hx,hy.le⟩
  top := fun hx => Or.inr ⟨hx,rfl⟩
  refl := by
    intro x hx
    rcases hx.eq_or_lt with e | lt
    · exact Or.inr ⟨hx,e⟩
    · exact Or.inl (P.refl lt)
  antisymm := by
    rintro x y (h | ⟨_,hy⟩) (g | ⟨_,hx⟩)
    · exact P.antisymm h g
    · exact ((P.mem h).1.ne hx).elim
    · exact ((P.mem g).1.ne hy).elim
    · exact hx.trans hy.symm
  trans := by
    rintro x y z (h | ⟨hx,hy⟩) (g | ⟨_,hz⟩)
    · exact Or.inl (P.trans h g)
    · exact Or.inr ⟨(P.mem h).1.le,hz⟩
    · exact ((P.mem g).1.ne hy).elim
    · exact Or.inr ⟨hx,hz⟩
  join := by
    intro x y hx hy
    by_cases h : x < P.size ∧ y < P.size
    · obtain ⟨j,xj,yj,hj⟩ := P.join h.1 h.2
      refine ⟨j,Or.inl xj,Or.inl yj,?_⟩
      rintro z (xz|⟨_,e⟩) (yz|⟨_,f⟩)
      · exact Or.inl (hj z xz yz)
      · exact Or.inr ⟨(P.mem xj).2.le,f⟩
      · exact Or.inr ⟨(P.mem xj).2.le,e⟩
      · exact Or.inr ⟨(P.mem xj).2.le,e⟩
    · refine ⟨P.size,Or.inr ⟨hx,rfl⟩,Or.inr ⟨hy,rfl⟩,?_⟩
      rintro z (xz|⟨_,e⟩) (yz|⟨_,f⟩)
      · exact (h ⟨(P.mem xz).1,(P.mem yz).1⟩).elim
      · exact Or.inr ⟨le_rfl,f⟩
      · exact Or.inr ⟨le_rfl,e⟩
      · exact Or.inr ⟨le_rfl,e⟩
  mono := by
    rintro x y ne (h | h)
    · exact P.mono h
    · exact (ne h.2).elim

def start (P : Piece (test E c)) : Stage E c P := by
  have rel (x : ℕ) (hx : x < P.size) (y : ℕ) : (startShape E c P).r y x ↔ P.r y x :=
    ⟨fun h => h.elim id (fun e => (hx.ne e.2).elim), Or.inl⟩
  refine ⟨startShape E c P, ?_, le_rfl, rel, fun _ _ => rfl⟩
  intro x hx
  have eq : ideal (startShape E c P).r P.l x = ideal P.r P.l x := by
    ext z
    change ((startShape E c P).r z.1 x ∧ z.2.1 = P.l z.1 ∧
      z.2.2 = fun w => (startShape E c P).r w z.1) ↔
      (P.r z.1 x ∧ z.2.1 = P.l z.1 ∧ z.2.2 = fun w => P.r w z.1)
    rw [rel x hx]
    apply and_congr_right
    intro hz
    rw [show (fun w => (startShape E c P).r w z.1) = (fun w => P.r w z.1)
      from funext fun w => propext (rel _ (P.mem hz).1 w)]
  exact eq.symm ▸ P.good hx

/-- The one-attachment assertion. A service removes the chosen demand.
Every remaining demand is either still pending or has at most half
as many vertices. The comparison uses codes on the same old names. -/
def CanAttach : Prop :=
  ∀ (P : Piece (test E c)) (U : Stage E c P) (d : Code A), d ∈ missing E c U.S →
    ∃ T : Stage E c P, ∀ e ∈ missing E c T.S,
      (e ≠ d ∧ e ∈ missing E c U.S) ∨ (0 < e.1 ∧ 2*e.1 ≤ d.1)

theorem prepare [Nonempty A] (attach : CanAttach E c) : CanPrepare E c := by
  classical
  intro P
  let size := fun d : Code A => d.1
  have run (q : List (Code A)) : ∀ U : Stage E c P,
      (∀ d ∈ missing E c U.S, d ∈ q) → ∃ T : Stage E c P, Shape.Prepared E c T.S := by
    induction q using WellFounded.induction (Audit.Attachments.queue_terminates size) with
    | h q ih =>
      intro U hq
      cases q with
      | nil =>
        refine ⟨U, U.old, ?_⟩
        intro B hB p hp inside dist labels
        by_contra h
        obtain ⟨f, hf⟩ := rows_exist B
        have mem : record B p f ∈ missing E c U.S :=
          ⟨B,p,f,hf,hB,hp,inside,dist,labels,h,rfl⟩
        exact List.not_mem_nil (hq _ mem)
      | cons d tail =>
        by_cases hd : d ∈ missing E c U.S
        · obtain ⟨T, ht⟩ := attach P U d hd
          let fresh := {e ∈ missing E c T.S | 0 < e.1 ∧ 2*e.1 ≤ d.1}
          have hf : fresh.Finite := (missing_finite E c T.S).subset (fun _ h => h.1)
          let children := hf.toFinset.toList
          have mem (e) : e ∈ children ↔ e ∈ fresh := Finset.mem_toList.trans hf.mem_toFinset
          refine ih (children ++ tail) (.serve fun e he => ((mem e).mp he).2) T ?_
          intro e he
          rcases ht e he with ho | hn
          · exact List.mem_append_right _ ((List.mem_cons.mp (hq _ ho.2)).resolve_left ho.1)
          · exact List.mem_append_left _ ((mem e).mpr ⟨he,hn⟩)
        · have step : Audit.Attachments.Step size ([] ++ tail) (d :: tail) :=
            .serve (by simp)
          refine ih tail step U ?_
          intro e he
          exact (List.mem_cons.mp (hq _ he)).resolve_left (fun eq => hd (eq ▸ he))
  let U := start E c P
  have hf := missing_finite E c U.S
  obtain ⟨T,hT⟩ := run hf.toFinset.toList U
    (fun d hd => Finset.mem_toList.mpr (hf.mem_toFinset.mpr hd))
  exact ⟨T.S,hT,T.bound,T.rel,T.marks⟩

theorem top_step_of_attach [Nonempty A] (req : Requests σ E) (attach : CanAttach E c) :
    TopStep (test E c) := top_step E c req (prepare E c attach)

/-! ## The single-copy attachment sufficient for the finite extension lemma -/

/-- Two presentations of the same finite demand have the same row
data, including the already identified vertices. -/
structure Index (B : Diagram A) (p : B.U → ℕ → Prop) (d : Code A) where
  f : Fin d.1 → B.U
  rows : ∀ x, B.r x B.top ↔ ∃ i, f i = x
  order : ∀ i j, B.r (f i) (f j) ↔ d.2.1 i j
  labels : ∀ i, B.l (f i) = d.2.2.1 i
  old : ∀ i y, p (f i) y ↔ d.2.2.2 i y

def indexing {B : Diagram A} (p : B.U → ℕ → Prop) {f : Fin B.size → B.U}
    (h : Rows B f) : Index B p (record B p f) :=
  ⟨f,h,fun _ _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

/-- Serving one representative discharges every request with its code. -/
theorem transfer_copy {S : Shape A} {B C : Diagram A} {d : Code A}
    {p : B.U → ℕ → Prop} {q : C.U → ℕ → Prop}
    (X : Index B p d) (Y : Index C q d) (root : C.r C.top C.top)
    (hq : ∀ x y, q x y → C.r x C.top)
    (h : Copy B S.frame S.n p) : Copy C S.frame S.n q := by
  obtain ⟨u,hu,he,hd,hb⟩ := h
  let v (x : C.U) (y : ℕ) := ∃ i, Y.f i = x ∧ u (X.f i) y
  have dom (x) : (∃ y, v x y) ↔ C.r x C.top := by
    constructor
    · rintro ⟨_,i,hi,_⟩
      exact (Y.rows x).mpr ⟨i,hi⟩
    · intro hx
      obtain ⟨i,rfl⟩ := (Y.rows x).mp hx
      obtain ⟨y,hy⟩ := (hd _).mpr ((X.rows _).mpr ⟨i,rfl⟩)
      exact ⟨y,i,rfl,hy⟩
  have cod : (fun y => ∃ x, v x y) = (fun y => ∃ x, u x y) := by
    funext y
    apply propext
    constructor
    · rintro ⟨_,i,_,hi⟩
      exact ⟨_,hi⟩
    · rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := (X.rows x).mp ((hd x).mp ⟨y,hx⟩)
      exact ⟨Y.f i,i,rfl,hx⟩
  refine ⟨v, ⟨Or.inr ⟨C.top,(dom _).mpr root,dom⟩, ?_, ?_, ?_⟩, ?_, dom, ?_⟩
  · exact cod.symm ▸ hu.cod
  · rintro _ _ y y' ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    exact (Y.order i j).trans ((X.order i j).symm.trans (hu.order hi hj))
  · rintro _ y ⟨i,rfl,hi⟩
    exact (Y.labels i).trans ((X.labels i).symm.trans (hu.labels hi))
  · intro x y hxy
    obtain ⟨i,rfl⟩ := (Y.rows x).mp (hq x y hxy)
    exact ⟨i,rfl,he _ _ ((X.old i y).mpr ((Y.old i y).mp hxy))⟩
  · rintro _ y ⟨i,_,hi⟩
    exact hb _ _ hi

/-- Local order and list facts after adding a copy with m vertices.
Old vertices keep all predecessors. No labels have been added strictly
below the top. Distance bounds over old parts cannot increase. A chain
from a fresh vertex to the top has at most m steps. -/
structure Attachment (S T : Shape A) (m : ℕ) : Prop where
  grows : S.n ≤ T.n
  old : ∀ y, y < S.n → ∀ x, T.r x y ↔ S.r x y
  marks : ∀ y, y < S.n → T.l y = S.l y
  labels : T.frame.lower T.n ⊆ S.frame.lower S.n
  distance : ∀ P k, (∀ y, P y → y < S.n) →
    Distance T.r P T.n k → Distance S.r P S.n k
  short : ∀ y, S.n ≤ y → y < T.n → ∀ k, Span T.r (fun x => x = y) T.n k → k ≤ m

namespace Attachment

variable {S T : Shape A} {m : ℕ} {B : Diagram A}

theorem identify (h : Attachment S T m) {p : B.U → ℕ → Prop}
    (old : ∀ x y, p x y → y < S.n) :
    Identify B T.frame p ↔ Identify B S.frame p := by
  constructor
  · intro hp
    refine ⟨hp.dom, ?_, ?_, ?_⟩
    · rcases hp.cod with he | ⟨v, ⟨x,hx⟩, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨v, ⟨x,hx⟩, fun y => (hv y).trans (h.old v (old x v hx) y)⟩
    · intro x x' y y' hxy hx'y'
      exact (hp.order hxy hx'y').trans (h.old y' (old x' y' hx'y') y)
    · intro x y hxy
      exact (hp.labels hxy).trans (h.marks y (old x y hxy))
  · intro hp
    refine ⟨hp.dom, ?_, ?_, ?_⟩
    · rcases hp.cod with he | ⟨v, ⟨x,hx⟩, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨v, ⟨x,hx⟩, fun y => (hv y).trans (h.old v (old x v hx) y).symm⟩
    · intro x x' y y' hxy hx'y'
      exact (hp.order hxy hx'y').trans (h.old y' (old x' y' hx'y') y).symm
    · intro x y hxy
      exact (hp.labels hxy).trans (h.marks y (old x y hxy)).symm

theorem copy (h : Attachment S T m) {p : B.U → ℕ → Prop}
    (hcopy : Copy B S.frame S.n p) : Copy B T.frame T.n p := by
  obtain ⟨q,hq,he,hd,hb⟩ := hcopy
  have old (x) (y : ℕ) (hxy : q x y) : y < S.n :=
    lt_of_le_of_ne (S.mem (hb x y hxy).1).1 (hb x y hxy).2
  refine ⟨q,(h.identify old).mpr hq,he,hd,?_⟩
  intro x y hxy
  have hy := lt_of_lt_of_le (old _ _ hxy) h.grows
  exact ⟨T.top hy.le,hy.ne⟩

private theorem singleton {r : ℕ → ℕ → Prop} {P : ℕ → Prop} {s k y : ℕ}
    (hy : P y) (h : Span r P s k) : Span r (fun x => x = y) s k := by
  induction h with
  | zero x hu => exact .zero x (by rintro _ rfl; exact hu _ hy)
  | step _ hxy ne ih => exact .step ih hxy ne

/-- A newly possible request not based entirely on old vertices has
at most half the size of the last copy. -/
theorem dichotomy (h : Attachment S T m) {p : B.U → ℕ → Prop}
    (inside : ∀ x y, p x y → B.r x B.top ∧ T.r y T.n ∧ y ≠ T.n)
    (dist : Distance T.r (fun y => ∃ x, p x y) T.n B.size) :
    (∀ x y, p x y → y < S.n) ∨ 2*B.size ≤ m := by
  by_cases small : 2*B.size ≤ m
  · exact Or.inr small
  left
  intro x y hxy
  by_contra hy
  have h' := (inside x y hxy).2
  have lt := lt_of_le_of_ne (T.mem h'.1).1 h'.2
  obtain ⟨k,hk,hbound⟩ := dist
  have km := h.short y (le_of_not_gt hy) lt k (singleton (y := y) ⟨x,hxy⟩ hk)
  exact small ((hbound.resolve_right (fun he => he.1 y ⟨x,hxy⟩)).trans km)

end Attachment

/-- The geometric step still required. Glue one specified finite
diagram below the top, retaining admissibility of the proper ideals
and the indicated order and distance conditions. -/
def CanGlue : Prop :=
  ∀ (P : Piece (test E c)) (U : Stage E c P) (B : Diagram A), Admissible E c B →
    ∀ p, Identify B U.S.frame p →
      (∀ x y, p x y → B.r x B.top ∧ U.S.r y U.S.n ∧ y ≠ U.S.n) →
      Distance U.S.r (fun y => ∃ x, p x y) U.S.n B.size →
      (∀ a ∈ B.l B.top, a ∈ U.S.frame.lower U.S.n) →
      ¬ Copy B U.S.frame U.S.n p →
      ∃ T : Stage E c P, Attachment U.S T.S B.size ∧ Copy B T.S.frame T.S.n p

theorem attach_of_glue (glue : CanGlue E c) : CanAttach E c := by
  intro P U d hd
  obtain ⟨B,p,f,rows,had,hp,inside,dist,labels,miss,rfl⟩ := hd
  obtain ⟨T,ht,hcopy⟩ := glue P U B had p hp inside dist labels miss
  refine ⟨T,?_⟩
  intro e he
  obtain ⟨C,q,g,rows',had',hq,inside',dist',labels',miss',rfl⟩ := he
  have law := had'
  rw [Admissible] at law
  rcases ht.dichotomy inside' dist' with old | small
  · left
    constructor
    · intro eq
      have Y : Index C q (record B p f) := eq ▸ indexing q rows'
      exact miss' (transfer_copy (S := T.S) (indexing p rows) Y law.1.root
        (fun x y hxy => (inside' x y hxy).1) hcopy)
    · refine ⟨C,q,g,rows',had',(ht.identify old).mp hq,?_,?_,?_,?_,rfl⟩
      · exact fun x y hxy => ⟨(inside' x y hxy).1,U.S.top (old x y hxy).le,(old x y hxy).ne⟩
      · exact ht.distance _ _ (fun y ⟨x,hxy⟩ => old x y hxy) dist'
      · exact fun a ha => ht.labels (labels' a ha)
      · exact fun hc => miss' (ht.copy hc)
  · exact Or.inr ⟨C.size_pos law.1,small⟩

theorem top_step_of_glue [Nonempty A] (req : Requests σ E) (glue : CanGlue E c) :
    TopStep (test E c) := top_step_of_attach E c req (attach_of_glue E c glue)

theorem present_of_glue [Nonempty A] [Countable A] (M : Table R A)
    (model : σ.eval M Fin.elim0) (glue : CanGlue (expand σ M) c) :
    ∃ (s : SemilatticeSup ℕ) (X : @Chart ℕ A s),
      @Valid A ℕ R σ (expand σ M) c s X :=
  present c M model (prepare _ c (attach_of_glue _ c glue))

end Schedule
end Transfer.Normal.Admission
