/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Strength
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Auxiliary symbols and strong closure

Section 3 of *From an infinitary sentence to a complete first-order theory*.
The node may be infinite. We assume only a representation on each finite
subset, with no consistency condition between representations.
-/

namespace Transfer.Predimension
open Finset Audit.Strength

variable {V : Type} {N : ℕ}

private theorem sum_bound {A : Type} (s : Finset A) (f : A → ℕ)
    (hf : ∀ a ∈ s, f a ≤ N) : ∑ a ∈ s, f a ≤ N * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.mul_succ, Nat.add_comm (_ * _) N]
    exact Nat.add_le_add (hf a (mem_insert_self _ _))
      (ih (fun b hb => hf b (mem_insert_of_mem hb)))

/-- The first two node conditions, using the equivalent exponential inequality
for the ceiling logarithm. -/
structure Node (V : Type) (N : ℕ) where
  d : Finset V → ℕ
  symbols (E : Finset V) :
    ∃ (T : Type) (_ : DecidableEq T) (S : V → Finset T),
      (∀ x ∈ E, (S x).card ≤ N) ∧
      ∀ X ⊆ E, d X = (X.biUnion S).card
  growth (X : Finset V) : X.card ≤ d X ∧ X.card + 1 ≤ 2 ^ (d X - X.card)

namespace Node
variable (D : Node V N)

def δ (X : Finset V) := D.d X - X.card

theorem δ_add (X : Finset V) : D.δ X + X.card = D.d X := by
  have := D.growth X
  unfold δ
  omega

theorem bound (X : Finset V) : X.card ≤ 2 ^ D.δ X - 1 := by
  have : X.card + 1 ≤ 2 ^ D.δ X := (D.growth X).2
  omega

theorem d_upper (X : Finset V) : D.d X ≤ N * X.card := by
  obtain ⟨T, _, S, hs, hd⟩ := D.symbols X
  rw [hd X Subset.rfl]
  calc
    _ ≤ ∑ x ∈ X, (S x).card := Finset.card_biUnion_le
    _ ≤ N * X.card := sum_bound X (fun x => (S x).card) hs

theorem δ_upper (X : Finset V) : D.δ X ≤ N * X.card :=
  (Nat.sub_le _ _).trans (D.d_upper X)

variable [DecidableEq V]

theorem d_submod (X Y : Finset V) :
    D.d (X ∩ Y) + D.d (X ∪ Y) ≤ D.d X + D.d Y := by
  obtain ⟨T, _, S, _, hd⟩ := D.symbols (X ∪ Y)
  have hx : X ⊆ X ∪ Y := subset_union_left
  have hy : Y ⊆ X ∪ Y := subset_union_right
  have hi : X ∩ Y ⊆ X ∪ Y := Subset.trans inter_subset_left hx
  rw [hd _ hi, hd _ Subset.rfl, hd _ hx, hd _ hy, union_biUnion,
    ← card_inter_add_card_union (X.biUnion S) (Y.biUnion S)]
  exact Nat.add_le_add_right (card_le_card (subset_inter
    (biUnion_subset_biUnion_of_subset_left S inter_subset_left)
    (biUnion_subset_biUnion_of_subset_left S inter_subset_right))) _

theorem δ_submod (X Y : Finset V) :
    D.δ (X ∩ Y) + D.δ (X ∪ Y) ≤ D.δ X + D.δ Y := by
  have hd := D.d_submod X Y
  rw [← D.δ_add, ← D.δ_add, ← D.δ_add, ← D.δ_add] at hd
  have := card_inter_add_card_union X Y
  omega

/-- Instantiate the abstract strong-closure proof with actual finite subsets. -/
def data : Data (Finset V) where
  sub := (· ⊆ ·)
  refl _ := Subset.rfl
  trans := Subset.trans
  antisymm := Subset.antisymm
  meet := (· ∩ ·)
  join := (· ∪ ·)
  meetLeft _ _ := inter_subset_left
  meetRight _ _ := inter_subset_right
  lower := subset_inter
  joinLeft _ _ := subset_union_left
  joinRight _ _ := subset_union_right
  size := Finset.card
  larger := fun h he => card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩)
  δ := D.δ
  submod := D.δ_submod
  bound n := 2 ^ n - 1
  bounded := D.bound

theorem closure_bound (X : Finset V) :
    ∃ Z, D.data.IsClosure X Z ∧ Z.card ≤ 2 ^ (N * X.card) - 1 :=
  D.data.closure_bound X N D.bound (D.δ_upper X)

theorem strength_test (X : Finset V) :
    D.data.Strong X ↔ ∀ Y, X ⊆ Y → X ≠ Y →
      Y.card ≤ 2 ^ (N * X.card) - 1 → D.δ X < D.δ Y :=
  D.data.strength_test X N D.bound (D.δ_upper X)

theorem empty_strong : D.data.Strong ∅ := by
  intro Y _ hy
  have h : 0 < Y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (Ne.symm hy))
  have he := D.δ_upper ∅
  simp only [card_empty, Nat.mul_zero] at he
  have hb := D.bound Y
  change D.δ ∅ < D.δ Y
  by_contra hs
  have hz : D.δ Y = 0 := by omega
  rw [hz, pow_zero, Nat.sub_self] at hb
  omega

/-- A block together with its principal-ideal closure. Only the three
closure axioms and the two local node rules are needed here. -/
structure Block where
  pts : Finset V
  cl : Finset V → Finset V
  F : ℕ → ℕ
  inside : ∀ {X}, X ⊆ pts → cl X ⊆ pts
  extends_set : ∀ {X}, X ⊆ pts → X ⊆ cl X
  monotone : ∀ {X Y}, X ⊆ Y → Y ⊆ pts → cl X ⊆ cl Y
  idem : ∀ {X}, X ⊆ pts → cl (cl X) = cl X
  canonical : ∀ {X}, X ⊆ pts → D.d X = F (cl X).card
  strong : ∀ {X}, X ⊆ pts → X.Nonempty → D.data.Strong (cl X)
  empty : cl ∅ = ∅

namespace Block
variable {D} (B : D.Block)

theorem closure {X : Finset V} (hx : X ⊆ B.pts) : D.data.IsClosure X (B.cl X) := by
  have hc := B.inside hx
  have hs : D.data.Strong (B.cl X) := by
    rcases X.eq_empty_or_nonempty with h | h
    · rw [h, B.empty]
      exact D.empty_strong
    exact B.strong hx h
  apply D.data.canonical_closure (B.extends_set hx) hs
  intro Y hxy hyc
  have hy : Y ⊆ B.pts := Subset.trans hyc hc
  have he : B.cl Y = B.cl (B.cl X) := by
    apply Subset.antisymm (B.monotone hyc hc)
    rw [B.idem hx]
    exact B.monotone hxy hy
  change D.δ Y + Y.card = D.δ (B.cl X) + (B.cl X).card
  rw [D.δ_add, D.δ_add, B.canonical hy, B.canonical hc, he]

theorem inter_closed (A : Space D.data) (ha : A.StrongIn D.data.whole) :
    B.cl (A.cut B.pts) = A.cut B.pts := by
  have hx : A.cut B.pts ⊆ B.pts := A.inside B.pts
  have hf := (B.closure hx).2.2 A ha (A.idem B.pts)
  exact Subset.antisymm ((A.fixed (B.inside hx)).mp hf) (B.extends_set hx)

end Block

end Node

namespace Canonical

variable [DecidableEq V] {b q : ℕ}

/-- Choose N = 3 qᵇ. The number of symbols omitted at a closed set
of size k is exactly 3 q^(b-k), with no rounding. -/
def cap (b q k : ℕ) := 3 * q ^ (b - k)
def F (b q k : ℕ) := 3 * q ^ b - cap b q k

private def strict (b : ℕ) (T : Finset (Finset V)) (C : Finset V) :=
  T.filter (fun D => C ⊂ D ∧ D.card ≤ b)

private theorem drop (T : Finset (Finset V)) (C : Finset V)
    (D : ↥(strict b T C)) : b - D.val.card < b - C.card := by
  obtain ⟨h, hb⟩ := (mem_filter.mp D.property).2
  have := card_lt_card h
  omega

private def weight (b q : ℕ) (T : Finset (Finset V)) (C : Finset V) : ℕ :=
  cap b q C.card - ∑ D ∈ (strict b T C).attach, weight b q T D.val
termination_by b - C.card
decreasing_by exact drop T C D

private theorem weight_eq (T : Finset (Finset V)) (C : Finset V) :
    weight b q T C =
    cap b q C.card - ∑ D ∈ strict b T C, weight b q T D := by
  rw [weight]
  exact congrArg (cap b q C.card - ·) (Finset.sum_attach _ _)

private theorem residual_lt (T : Finset (Finset V)) (hT : T.card < q)
    (C : Finset V) :
    ∑ D ∈ strict b T C, weight b q T D < cap b q C.card := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hT
  by_cases hc : C.card < b
  · have hsum : ∑ D ∈ strict b T C, weight b q T D ≤
        cap b q (C.card + 1) * (strict b T C).card := by
      apply sum_bound
      intro D hd
      have h := card_lt_card (mem_filter.mp hd).2.1
      rw [weight_eq]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 3
        (Nat.pow_le_pow_right hq (Nat.sub_le_sub_left (show C.card + 1 ≤ D.card from h) b)))
    have ht : (strict b T C).card < q :=
      Nat.lt_of_le_of_lt (card_le_card (filter_subset _ _)) hT
    have hpos : 0 < cap b q (C.card + 1) := Nat.mul_pos (by decide) (Nat.pow_pos hq)
    have hm := Nat.mul_lt_mul_of_pos_left ht hpos
    have hh : cap b q (C.card + 1) * q = cap b q C.card := by
      unfold cap
      rw [Nat.mul_assoc, ← pow_succ, show b - (C.card + 1) + 1 = b - C.card by omega]
    rw [hh] at hm
    exact Nat.lt_of_le_of_lt hsum hm
  · have hem : strict b T C = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro D hd
      obtain ⟨h, hb⟩ := (mem_filter.mp hd).2
      have := card_lt_card h
      omega
    rw [hem, sum_empty]
    exact Nat.mul_pos (by decide) (Nat.pow_pos hq)

/-- Positive multiplicities solving the triangular system on closed parts. -/
theorem multiplicities (T : Finset (Finset V)) (ht : T.card < q)
    (hb : ∀ D ∈ T, D.card ≤ b) :
    ∃ m : Finset V → ℕ, ∀ C ∈ T, 0 < m C ∧
      ∑ D ∈ T.filter (fun D => C ⊆ D), m D = cap b q C.card := by
  refine ⟨weight b q T, ?_⟩
  intro C hc
  have h := residual_lt (b := b) T ht C
  have he : T.filter (fun D => C ⊆ D) = insert C (strict b T C) := by
    ext D
    simp only [mem_filter, mem_insert, strict, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨hd, hcd⟩
      by_cases eq : D = C
      · exact Or.inl eq
      exact Or.inr ⟨hd, ⟨hcd, Ne.symm eq⟩, hb D hd⟩
    · rintro (rfl | ⟨hd, ⟨hcd, -⟩, -⟩)
      · exact ⟨hc, Subset.rfl⟩
      exact ⟨hd, hcd⟩
  have hn : C ∉ strict b T C := fun hC => (mem_filter.mp hC).2.1.2 Subset.rfl
  rw [he, sum_insert hn, weight_eq]
  exact ⟨Nat.sub_pos_of_lt h, Nat.sub_add_cancel h.le⟩

private def tokens (T : Finset (Finset V)) (m : Finset V → ℕ) :
    Finset (Σ _ : Finset V, ℕ) :=
  T.sigma (fun C => range (m C))

omit [DecidableEq V] in
private theorem count_tokens (T : Finset (Finset V)) (m : Finset V → ℕ) :
    (tokens T m).card = ∑ C ∈ T, m C := by
  simp [tokens, card_sigma]

private def symbols (T : Finset (Finset V)) (m : Finset V → ℕ) (x : V) :=
  (tokens T m).filter (fun a => x ∉ a.1)

/-- The symbols not used by X are precisely those indexed by parts
containing X. -/
private theorem missing (T : Finset (Finset V)) (m : Finset V → ℕ) (X : Finset V) :
    tokens T m \ X.biUnion (symbols T m) = tokens (T.filter (fun C => X ⊆ C)) m := by
  ext a
  simp only [mem_sdiff, mem_biUnion, symbols, mem_filter, tokens, mem_sigma]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    refine ⟨⟨ha, ?_⟩, hb⟩
    intro x hx
    exact Classical.byContradiction (fun hn => h ⟨x, hx, ⟨ha, hb⟩, hn⟩)
  · rintro ⟨⟨ha, hsub⟩, hb⟩
    exact ⟨⟨ha, hb⟩, fun ⟨x, hx, _, hn⟩ => hn (hsub hx)⟩

/-- The closure operation of a block. It can in particular be the
principal ideal of the finite join, extended by the empty set. -/
structure ClosedParts (V : Type) where
  cl : Finset V → Finset V
  empty : cl ∅ = ∅
  ext : ∀ X, X ⊆ cl X
  mono : ∀ {X Y}, X ⊆ Y → cl X ⊆ cl Y
  idem : ∀ X, cl (cl X) = cl X

namespace ClosedParts
variable [Fintype V] (B : ClosedParts V)

private def parts := (univ : Finset V).powerset.filter (fun C => B.cl C = C)

private theorem mem_parts (X : Finset V) : X ∈ B.parts ↔ B.cl X = X := by
  simp [parts]

private theorem above (X : Finset V) :
    B.parts.filter (fun C => X ⊆ C) = B.parts.filter (fun C => B.cl X ⊆ C) := by
  ext C
  simp only [mem_filter, B.mem_parts]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, h ▸ B.mono hx⟩
  · exact fun ⟨h, hx⟩ => ⟨h, Subset.trans (B.ext X) hx⟩

/-- Realize all canonical union sizes simultaneously, using N symbols. -/
theorem representation (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q) :
    ∃ (T : Type) (_ : DecidableEq T) (S : V → Finset T),
      (∀ x, (S x).card ≤ 3 * q ^ b) ∧
      ∀ X, F b q (B.cl X).card = (X.biUnion S).card := by
  have hsize : B.parts.card < q := by
    have ht : B.parts.card ≤ (univ : Finset V).powerset.card :=
      card_le_card (filter_subset _ _)
    rw [card_powerset, card_univ] at ht
    exact (ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)).trans_lt hq
  obtain ⟨m, hm⟩ := multiplicities B.parts hsize
    (fun D _ => (Finset.card_le_univ D).trans hb)
  have htotal : (tokens B.parts m).card = 3 * q ^ b := by
    have h := (hm ∅ ((B.mem_parts ∅).mpr B.empty)).2
    rw [count_tokens]
    simpa [cap] using h
  refine ⟨(Σ _ : Finset V, ℕ), inferInstance, symbols B.parts m, ?_, ?_⟩
  · intro x
    rw [← htotal]
    exact card_le_card (filter_subset _ _)
  intro X
  have hu : X.biUnion (symbols B.parts m) ⊆ tokens B.parts m :=
    biUnion_subset.mpr (fun _ _ => filter_subset _ _)
  have h := card_sdiff_of_subset hu
  rw [missing, B.above, count_tokens, (hm _ ((B.mem_parts _).mpr (B.idem X))).2, htotal] at h
  have hle := card_le_card hu
  rw [htotal] at hle
  unfold F
  omega

private theorem gap (hq : 2 ^ b < q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b) :
    F b q i + 3 * (j - i) ≤ F b q j := by
  have hl : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
  have hq2 : 2 ≤ q := by omega
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ih' := ih (by omega)
    have hq1 : 0 < q := by omega
    have hpos : 3 ≤ cap b q (j + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1)
    have he : cap b q (j + 1) * q = cap b q j := by
      unfold cap
      rw [Nat.mul_assoc, ← pow_succ, show b - (j + 1) + 1 = b - j by omega]
    have hdouble := Nat.mul_le_mul_left (cap b q (j + 1)) hq2
    rw [he] at hdouble
    have hle : cap b q j ≤ 3 * q ^ b :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hq1 (Nat.sub_le _ _))
    unfold F at ih' ⊢
    omega

omit [DecidableEq V] in
theorem growth (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q) (X : Finset V) :
    3 * X.card ≤ F b q (B.cl X).card := by
  have h := gap hq (Nat.zero_le _) ((Finset.card_le_univ (B.cl X)).trans hb)
  have he := card_le_card (B.ext X)
  omega

/-- The canonical block yields a node on the whole finite vertex type. -/
def node (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q) : Node V (3 * q ^ b) where
  d X := F b q (B.cl X).card
  symbols E := by
    obtain ⟨T, inst, S, h, he⟩ := B.representation hb hq
    exact ⟨T, inst, S, fun x _ => h x, fun X _ => he X⟩
  growth X := by
    have h := B.growth hb hq X
    refine ⟨by omega, ?_⟩
    exact (show X.card + 1 ≤ 2 ^ X.card from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem strong (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q)
    {C : Finset V} (hc : B.cl C = C) : (B.node hb hq).data.Strong C := by
  intro Y hcy hne
  change C ⊆ Y at hcy
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcy, hne⟩)
  have hle := card_le_card (B.ext Y)
  have h := gap hq (show C.card ≤ (B.cl Y).card by omega)
    ((Finset.card_le_univ (B.cl Y)).trans hb)
  have hg := B.growth hb hq C
  change F b q (B.cl C).card - C.card < F b q (B.cl Y).card - Y.card
  rw [hc] at hg ⊢
  omega

/-- Each closed part, including the whole block, has the same canonical
values and every principal closure is strong in the ambient node. -/
def block (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q)
    (C : Finset V) (hc : B.cl C = C) : (B.node hb hq).Block where
  pts := C
  cl := B.cl
  F := F b q
  inside h := hc ▸ B.mono h
  extends_set _ := B.ext _
  monotone h _ := B.mono h
  idem _ := B.idem _
  canonical _ := rfl
  strong _ _ := B.strong hb hq (B.idem _)
  empty := B.empty

theorem closure (hb : Fintype.card V ≤ b) (hq : 2 ^ b < q)
    (X : Finset V) : (B.node hb hq).data.IsClosure X (B.cl X) :=
  (B.block hb hq (B.cl X) (B.idem X)).closure (B.ext X)

end ClosedParts

end Canonical

namespace Amalgam
variable {T : Type} [DecidableEq V] [DecidableEq T]
  {S : V → Finset T} {A : Finset V} {B C : V → Prop}
  [DecidablePred B] [DecidablePred C]

/-- The size condition on one side and the strict growth of predimension
above A, written without subtraction. -/
structure Side (S : V → Finset T) (A : Finset V) (B : V → Prop) : Prop where
  growth : ∀ X : Finset V, (∀ x ∈ X, B x) →
    X.card ≤ (X.biUnion S).card ∧
    X.card + 1 ≤ 2 ^ ((X.biUnion S).card - X.card)
  strong : ∀ Y : Finset V, (∀ y ∈ Y, B y) → A ⊆ Y → A ≠ Y →
    (A.biUnion S).card + Y.card < (Y.biUnion S).card + A.card

/-- Two representations are aligned when the only symbols used on both
sides occur over the common A. -/
structure Aligned (S : V → Finset T) (A : Finset V) (B C : V → Prop) : Prop where
  covers : ∀ x, B x ∨ C x
  common : ∀ x, x ∈ A ↔ B x ∧ C x
  shared : ∀ x y t, B x → C y → t ∈ S x → t ∈ S y → t ∈ A.biUnion S
  left : Side S A B
  right : Side S A C

namespace Aligned
variable (H : Aligned S A B C)

omit [DecidableEq V] [DecidablePred B] [DecidablePred C] in
include H in
theorem swap : Aligned S A C B where
  covers x := (H.covers x).symm
  common x := (H.common x).trans and_comm
  shared x y t hx hy hx' hy' := H.shared y x t hy hx hy' hx'
  left := H.right
  right := H.left

include H in
theorem increment (X : Finset V) (hne : X.filter B ≠ X) :
    ((X.filter B).biUnion S).card + X.card <
    (X.biUnion S).card + (X.filter B).card := by
  let Y := A ∪ X.filter C
  have hy : ∀ y ∈ Y, C y := by
    intro y h
    rcases mem_union.mp h with h | h
    · exact ((H.common y).mp h).2
    · exact (mem_filter.mp h).2
  have hay : A ⊆ Y := subset_union_left
  have hne' : A ≠ Y := by
    intro he
    apply hne
    apply filter_eq_self.mpr
    intro x hx
    rcases H.covers x with h | h
    · exact h
    have hm : x ∈ Y := mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    rw [← he] at hm
    exact ((H.common x).mp hm).1
  have hstrong := H.right.strong Y hy hay hne'
  have he : Y \ A = X \ X.filter B := by
    ext x
    simp only [Y, mem_sdiff, mem_union, mem_filter, H.common]
    rcases H.covers x with h | h <;> simp [h] <;> tauto
  have hu : Y.biUnion S \ A.biUnion S ⊆ X.biUnion S \ (X.filter B).biUnion S := by
    intro t ht
    obtain ⟨hty, hta⟩ := mem_sdiff.mp ht
    obtain ⟨y, hym, hty⟩ := mem_biUnion.mp hty
    have hnc : y ∈ X.filter C :=
      (mem_union.mp hym).resolve_left (fun h => hta (mem_biUnion.mpr ⟨y, h, hty⟩))
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y, (mem_filter.mp hnc).1, hty⟩, ?_⟩
    intro ht'
    obtain ⟨x, hxm, htx⟩ := mem_biUnion.mp ht'
    exact hta (H.shared x y t (mem_filter.mp hxm).2 (hy y hym) htx hty)
  have hs := card_sdiff_add_card_eq_card hay
  rw [he] at hs
  have hsub : X.filter B ⊆ X := filter_subset _ _
  have h₁ := card_sdiff_add_card_eq_card hsub
  have h₂ := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left S hay)
  have h₃ := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left S hsub)
  have h₄ := card_le_card hu
  omega

include H in
theorem growth_of_larger (X : Finset V) (hle : (X.filter C).card ≤ (X.filter B).card) :
    X.card ≤ (X.biUnion S).card ∧ X.card + 1 ≤ 2 ^ ((X.biUnion S).card - X.card) := by
  obtain ⟨h₁, h₂⟩ := H.left.growth (X.filter B) (fun _ h => (mem_filter.mp h).2)
  by_cases he : X.filter B = X
  · rw [he] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hu : X ⊆ X.filter B ∪ X.filter C := by
    intro x hx
    rcases H.covers x with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
  have hsize := (card_le_card hu).trans (card_union_le _ _)
  have hi := H.increment X he
  refine ⟨by omega, ?_⟩
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show ((X.filter B).biUnion S).card - (X.filter B).card + 1 ≤
      (X.biUnion S).card - X.card by omega)
  rw [pow_succ] at hpow
  omega

/-- Growth for mixed sets and the local representations together give
a node on the union. -/
def node (H : Aligned S A B C) (hs : ∀ x, (S x).card ≤ N) : Node V N where
  d X := (X.biUnion S).card
  symbols _ := ⟨T, inferInstance, S, fun x _ => hs x, fun _ _ => rfl⟩
  growth X := by
    rcases le_total (X.filter C).card (X.filter B).card with h | h
    · exact H.growth_of_larger X h
    exact H.swap.growth_of_larger X h

/-- A possibly infinite subset acts on finite sets by intersection. -/
def asSpace (D : Node V N) (P : V → Prop) [DecidablePred P] : Space D.data where
  cut X := X.filter P
  inside _ := filter_subset _ _
  fixed := by
    intro X Y h
    change X.filter P = X ↔ X ⊆ Y.filter P
    rw [filter_eq_self]
    exact ⟨fun hp x hx => mem_filter.mpr ⟨h hx, hp x hx⟩,
      fun h' _ hx => (mem_filter.mp (h' hx)).2⟩

theorem strong (hs : ∀ x, (S x).card ≤ N) :
    (asSpace (H.node hs) B).StrongIn (H.node hs).data.whole := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro X _ hne
  have hi := H.increment X hne
  have hle := (H.left.growth (X.filter B) (fun _ h => (mem_filter.mp h).2)).1
  change ((X.filter B).biUnion S).card - (X.filter B).card < (X.biUnion S).card - X.card
  omega

theorem both_strong (hs : ∀ x, (S x).card ≤ N) :
    (asSpace (H.node hs) B).StrongIn (H.node hs).data.whole ∧
    (asSpace (H.node hs) C).StrongIn (H.node hs).data.whole :=
  ⟨H.strong hs, H.swap.strong hs⟩

end Aligned

end Amalgam

namespace Patterns

variable {T U : Type} [DecidableEq V] [DecidableEq T] [DecidableEq U]
  {S : V → Finset T} {R : V → Finset U}

/-- Symbols used on E, present at every point in X, absent at all points in Z. -/
private def cell (S : V → Finset T) (E X Z : Finset V) :=
  (E.biUnion S \ Z.biUnion S).filter (fun t => ∀ x ∈ X, t ∈ S x)

private theorem cell_insert (S : V → Finset T) (E X Z : Finset V) (x : V) :
    (cell S E (insert x X) Z).card =
      (cell S E X Z).card - (cell S E X (insert x Z)).card := by
  have h : cell S E X (insert x Z) ⊆ cell S E X Z := by
    intro t ht
    simp only [cell, mem_filter, mem_sdiff, biUnion_insert, mem_union] at ht ⊢
    exact ⟨⟨ht.1.1, fun hh => ht.1.2 (Or.inr hh)⟩, ht.2⟩
  rw [← card_sdiff_of_subset h]
  congr 1
  ext t
  simp only [cell, mem_filter, mem_sdiff, biUnion_insert, mem_union, forall_mem_insert]
  tauto

/-- Invert union cardinalities by first excluding all of Z, then requiring
membership at the points of X one at a time. -/
private theorem cell_card_eq {E : Finset V}
    (h : ∀ X ⊆ E, (X.biUnion S).card = (X.biUnion R).card)
    {X Z : Finset V} (hx : X ⊆ E) (hz : Z ⊆ E) :
    (cell S E X Z).card = (cell R E X Z).card := by
  induction X using Finset.induction_on generalizing Z with
  | empty =>
    simp [cell]
    rw [card_sdiff_of_subset (biUnion_subset_biUnion_of_subset_left S hz),
      card_sdiff_of_subset (biUnion_subset_biUnion_of_subset_left R hz),
      h E Subset.rfl, h Z hz]
  | @insert x X _ ih =>
    rw [cell_insert, cell_insert]
    obtain ⟨hxe, hX⟩ := insert_subset_iff.mp hx
    rw [ih hX hz, ih hX (insert_subset_iff.mpr ⟨hxe, hz⟩)]

private def pattern (S : V → Finset T) (E : Finset V) (t : T) :=
  E.filter (fun x => t ∈ S x)

private theorem in_cell {E P : Finset V} (hp : P ⊆ E) (t : T) :
    t ∈ cell S E P (E \ P) ↔ t ∈ E.biUnion S ∧ pattern S E t = P := by
  simp only [cell, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hu, hn⟩, h⟩
    refine ⟨hu, Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨he, ht⟩ := mem_filter.mp hx
      exact Classical.byContradiction fun h' =>
        hn (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨he, h'⟩, ht⟩)
    · exact fun x hx => mem_filter.mpr ⟨hp hx, h x hx⟩
  · rintro ⟨hu, rfl⟩
    refine ⟨⟨hu, ?_⟩, fun _ h => (mem_filter.mp h).2⟩
    intro ht
    obtain ⟨x, hx, ht⟩ := mem_biUnion.mp ht
    obtain ⟨he, hp'⟩ := mem_sdiff.mp hx
    exact hp' (mem_filter.mpr ⟨he, ht⟩)

/-- Any two representations of the same finite table differ only by a
renaming of used symbols. In particular this applies on the common part A. -/
theorem rename {E : Finset V}
    (h : ∀ X ⊆ E, (X.biUnion S).card = (X.biUnion R).card) :
    ∃ e : ↥(E.biUnion S) ≃ ↥(E.biUnion R),
      ∀ t x, x ∈ E → (t.val ∈ S x ↔ (e t).val ∈ R x) := by
  let e := fun P : ↥(E.powerset) => Finset.equivOfCardEq
    (cell_card_eq h (mem_powerset.mp P.property) (sdiff_subset (s := E) (t := P.val)))
  let p (t : ↥(E.biUnion S)) : ↥(E.powerset) :=
    ⟨pattern S E t.val, mem_powerset.mpr (filter_subset _ _)⟩
  let u (t : ↥(E.biUnion S)) : ↥(cell S E (p t).val (E \ (p t).val)) :=
    ⟨t.val, (in_cell (mem_powerset.mp (p t).property) _).mpr ⟨t.property, rfl⟩⟩
  have ht (t : ↥(E.biUnion S)) :=
    (in_cell (mem_powerset.mp (p t).property) _).mp (e (p t) (u t)).property
  let f (t : ↥(E.biUnion S)) : ↥(E.biUnion R) := ⟨_, (ht t).1⟩
  have hp (t : ↥(E.biUnion S)) : pattern R E (f t).val = (p t).val := (ht t).2
  have hinj : Function.Injective f := by
    intro s t he
    have heq : p s = p t := Subtype.ext (by rw [← hp, ← hp, he])
    have hx : (e (p s) (u s)).val = (e (p t) (u t)).val := congrArg Subtype.val he
    generalize hu : u s = a at hx
    generalize hv : u t = b at hx
    have ha : a.val = s.val := by rw [← hu]
    have hb : b.val = t.val := by rw [← hv]
    clear hu hv
    generalize p s = i at a hx ha heq
    subst i
    have hab := (e (p t)).injective (show e (p t) a = e (p t) b from Subtype.ext hx)
    exact Subtype.ext (ha.symm.trans ((congrArg Subtype.val hab).trans hb))
  have hcard : Fintype.card ↥(E.biUnion S) = Fintype.card ↥(E.biUnion R) := by
    rw [Fintype.card_coe, Fintype.card_coe, h E Subset.rfl]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), ?_⟩
  intro t x hx
  have he : x ∈ pattern R E (f t).val ↔ x ∈ pattern S E t.val := by rw [hp]
  simpa [pattern, hx] using he.symm

/-- Extend a fixed renaming of the old symbols using a supply of fresh
names on any prescribed support I. -/
theorem extend {W : Type} [DecidableEq W] {E : Finset V}
    (h : ∀ X ⊆ E, (X.biUnion S).card = (X.biUnion R).card)
    (f : T → W) (hf : Function.Injective f) (g : U → W) (I : Set U) (hg : Set.InjOn g I)
    (fresh : ∀ u ∈ I, ∀ t ∈ E.biUnion S, g u ≠ f t) :
    ∃ m : U → W, Set.InjOn m I ∧
      (∀ x ∈ E, (R x).image m = (S x).image f) ∧
      (∀ u, u ∉ E.biUnion R → m u = g u) := by
  obtain ⟨e, he⟩ := rename h
  let m (u : U) := if hu : u ∈ E.biUnion R then f (e.symm ⟨u, hu⟩).val else g u
  refine ⟨m, ?_, ?_, fun u hn => dite_eq_right hn⟩
  · intro u hu v hv heq
    unfold m at heq
    split at heq
    next hu' =>
      split at heq
      next hv' =>
        have hsub : e.symm ⟨u, hu'⟩ = e.symm ⟨v, hv'⟩ := Subtype.ext (hf heq)
        exact congrArg Subtype.val (e.symm.injective hsub)
      next => exact False.elim (fresh v hv _ (e.symm ⟨u, hu'⟩).property heq.symm)
    next =>
      split at heq
      next hv' => exact False.elim (fresh u hu _ (e.symm ⟨v, hv'⟩).property heq)
      next => exact hg hu hv heq
  · intro x hx
    ext w
    constructor
    · intro hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      have h' := mem_biUnion.mpr (show ∃ y ∈ E, u ∈ R y from ⟨x, hx, hu⟩)
      refine mem_image.mpr ⟨(e.symm ⟨u, h'⟩).val, ?_, by unfold m; rw [dite_eq_left h']⟩
      exact (he _ x hx).mpr (by rw [e.apply_symm_apply]; exact hu)
    · intro hw
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      let a : ↥(E.biUnion S) := ⟨t, mem_biUnion.mpr ⟨x, hx, ht⟩⟩
      refine mem_image.mpr ⟨(e a).val, (he a x hx).mp ht, ?_⟩
      unfold m
      rw [dite_eq_left (e a).property, e.symm_apply_apply]

/-- Align the two representations over E while keeping all symbols
outside E's support disjoint between the two sides. -/
theorem align {E : Finset V}
    (h : ∀ X ⊆ E, (X.biUnion S).card = (X.biUnion R).card) :
    ∃ (f : T → T ⊕ U) (g : U → T ⊕ U), Function.Injective f ∧ Function.Injective g ∧
      (∀ x ∈ E, (R x).image g = (S x).image f) ∧
      ∀ t u, f t = g u → u ∈ E.biUnion R := by
  obtain ⟨m, hm, he, hf⟩ := extend h (Sum.inl : T → T ⊕ U) (fun _ _ h => Sum.inl.inj h)
    Sum.inr Set.univ (fun _ _ _ _ h => Sum.inr.inj h) (fun _ _ _ _ h => by cases h)
  refine ⟨Sum.inl, m, (fun _ _ h => Sum.inl.inj h), fun _ _ h => hm (Set.mem_univ _) (Set.mem_univ _) h, he, ?_⟩
  intro t u ht
  by_contra hn
  rw [hf u hn] at ht
  cases ht

end Patterns

end Transfer.Predimension
