/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Predimension
import Transfer.Ideals
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Countable.Basic

/-!
# Initial path for Lemma 5.2

The levels here are the positive levels of the path, numbered starting
at zero. All levels have the same set of representatives and all edge
maps are identities. Only a finite closed part at each level carries
the canonical values of Section 3. Each point outside this part gets
its own set of auxiliary symbols.

The construction below concerns the initial configuration. Extending it
to meet all extension axioms is a separate step.
-/

namespace Transfer.Realization
open Finset Predimension Predimension.Canonical

variable {V : Type} {P : ClosedParts V}

/-- Data at a single level. The empty set is allowed for the initial part. -/
structure Stage (P : ClosedParts V) where
  B : Finset V
  closed : P.cl B = B
  b : ℕ
  q : ℕ
  size : B.card ≤ b
  large : 2 ^ b < q

namespace Stage

variable [DecidableEq V] (s : Stage P)

def N := 3 * s.q ^ s.b

omit [DecidableEq V] in
theorem three : 3 ≤ s.N := by
  exact Nat.le_mul_of_pos_right 3 (Nat.pow_pos ((Nat.zero_le _).trans_lt s.large))

/-- A subset of the ambient space viewed on the finite part. -/
def inside (X : Finset V) : Finset ↥s.B := X.subtype (· ∈ s.B)

def forget (Y : Finset ↥s.B) : Finset V :=
  Y.map (Function.Embedding.subtype _)

theorem inside_mono {X Y : Finset V} (h : X ⊆ Y) : s.inside X ⊆ s.inside Y :=
  fun _ hx => mem_subtype.mpr (h (mem_subtype.mp hx))

omit [DecidableEq V] in
theorem forget_mono {X Y : Finset ↥s.B} (h : X ⊆ Y) : s.forget X ⊆ s.forget Y :=
  map_subset_map.mpr h

omit [DecidableEq V] in
theorem forget_sub (Y : Finset ↥s.B) : s.forget Y ⊆ s.B := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := mem_map.mp ha
  exact x.property

theorem restrict_inside (X : Finset V) : s.forget (s.inside X) = X ∩ s.B := by
  unfold forget inside
  rw [subtype_map]
  ext x
  exact mem_filter.trans mem_inter.symm

theorem restrict_closed {X : Finset V} (h : X ⊆ s.B) : s.forget (s.inside X) = X :=
  subtype_map_of_mem (fun _ hx => h hx)

theorem inside_forget (Y : Finset ↥s.B) : s.inside (s.forget Y) = Y := by
  ext y
  rw [inside, mem_subtype, forget]
  exact mem_map' (Function.Embedding.subtype _)

omit [DecidableEq V] in
theorem cl_sub {X : Finset V} (h : X ⊆ s.B) : P.cl X ⊆ s.B := by
  have := P.mono h
  rwa [s.closed] at this

/-- Restriction of the given closure to the finite part. -/
def core : ClosedParts ↥s.B where
  cl X := s.inside (P.cl (s.forget X))
  empty := by ext x; simp [inside, forget, P.empty]
  ext X := by
    have h := s.inside_mono (P.ext (s.forget X))
    rwa [s.inside_forget] at h
  mono h := s.inside_mono (P.mono (s.forget_mono h))
  idem X := by rw [s.restrict_closed (s.cl_sub (s.forget_sub X)), P.idem]

omit [DecidableEq V] in
theorem core_size : Fintype.card ↥s.B ≤ s.b := by
  rw [Fintype.card_coe]
  exact s.size

theorem core_eq (X : Finset V) :
    s.forget (s.core.cl (s.inside X)) = P.cl (X ∩ s.B) := by
  change s.forget (s.inside (P.cl (s.forget (s.inside X)))) = _
  rw [s.restrict_inside X, s.restrict_closed (s.cl_sub inter_subset_right)]

theorem core_card (X : Finset V) :
    (s.core.cl (s.inside X)).card = (P.cl (X ∩ s.B)).card := by
  rw [← s.core_eq X, forget, card_map]

theorem split_card (X : Finset V) :
    (X \ s.B).card + (s.inside X).card = X.card := by
  have h := card_sdiff_add_card_inter X s.B
  rw [← s.restrict_inside, forget, card_map] at h
  exact h

/-- The contribution of a point off B to the raw value is N. -/
def raw (X : Finset V) := F s.b s.q (P.cl (X ∩ s.B)).card + s.N * (X \ s.B).card

variable {T : Type} [DecidableEq T]

private def tokens (S : ↥s.B → Finset T) (x : V) : Finset (T ⊕ (V × ℕ)) :=
  if h : x ∈ s.B then (S ⟨x, h⟩).image Sum.inl
  else (range s.N).image (fun i => Sum.inr (x, i))

private theorem total (S : ↥s.B → Finset T) (X : Finset V) :
    X.biUnion (s.tokens S) =
      (((s.inside X).biUnion S).image Sum.inl ∪
      (((X \ s.B) ×ˢ range s.N).image Sum.inr)) := by
  ext t
  constructor
  · intro ht
    obtain ⟨x, hx, h⟩ := mem_biUnion.mp ht
    unfold tokens at h
    split at h
    next hb =>
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr
        ⟨u, mem_biUnion.mpr ⟨⟨x,hb⟩,mem_subtype.mpr hx,hu⟩, rfl⟩)
    next hb =>
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr
        ⟨(x,i), mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hb⟩,hi⟩, rfl⟩)
  · intro ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨x, hx, hu⟩ := mem_biUnion.mp hu
      refine mem_biUnion.mpr ⟨x.val, mem_subtype.mp hx, ?_⟩
      rw [tokens, dite_eq_left x.property]
      exact mem_image_of_mem _ hu
    · obtain ⟨⟨x,i⟩, hi, rfl⟩ := mem_image.mp h
      obtain ⟨hx, hi⟩ := mem_product.mp hi
      obtain ⟨hx, hb⟩ := mem_sdiff.mp hx
      refine mem_biUnion.mpr ⟨x,hx,?_⟩
      rw [tokens, dite_eq_right hb]
      exact mem_image_of_mem _ hi

theorem representation :
    ∃ (U : Type) (_ : DecidableEq U) (R : V → Finset U),
      (∀ x, (R x).card ≤ s.N) ∧ ∀ X, s.raw X = (X.biUnion R).card := by
  obtain ⟨A, _, S, hs, hd⟩ := s.core.representation s.core_size s.large
  refine ⟨A ⊕ (V × ℕ), inferInstance, s.tokens S, ?_, ?_⟩
  · intro x
    unfold tokens
    split
    next h => exact card_image_le.trans (hs ⟨x,h⟩)
    next => exact card_image_le.trans (card_range _).le
  intro X
  have hdis : Disjoint (((s.inside X).biUnion S).image (Sum.inl : A → A ⊕ (V × ℕ)))
      (((X \ s.B) ×ˢ range s.N).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    obtain ⟨i, _, h⟩ := mem_image.mp ht'
    cases h
  have il : Function.Injective (Sum.inl : A → A ⊕ (V × ℕ)) := fun _ _ h => Sum.inl.inj h
  have ir : Function.Injective (Sum.inr : V × ℕ → A ⊕ (V × ℕ)) := fun _ _ h => Sum.inr.inj h
  rw [s.total, card_union_of_disjoint hdis, card_image_of_injective _ il,
    card_image_of_injective _ ir, card_product, card_range, ← hd, s.core_card X,
    Nat.mul_comm _ s.N]
  rfl

theorem growth (X : Finset V) : 3 * X.card ≤ s.raw X := by
  have h := s.core.growth s.core_size s.large (s.inside X)
  rw [s.core_card] at h
  have ho := Nat.mul_le_mul_right (X \ s.B).card s.three
  have hc := s.split_card X
  unfold raw
  omega

def node : Node V s.N where
  d := s.raw
  symbols _ := by
    obtain ⟨A, i, S, hs, hd⟩ := s.representation
    exact ⟨A, i, S, fun x _ => hs x, fun X _ => hd X⟩
  growth X := by
    have h := s.growth X
    refine ⟨by omega, ?_⟩
    exact (show X.card + 1 ≤ 2 ^ X.card from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

def inner := s.core.node s.core_size s.large

/-- The contribution of each private point to predimension is N−1. -/
theorem split_delta (X : Finset V) :
    s.node.δ X = s.inner.δ (s.inside X) + (s.N - 1) * (X \ s.B).card := by
  have hx := s.node.δ_add X
  have hi := s.inner.δ_add (s.inside X)
  change s.node.δ X + X.card = s.raw X at hx
  change _ = F s.b s.q (s.core.cl (s.inside X)).card at hi
  rw [s.core_card] at hi
  have hc := s.split_card X
  have hn := s.three
  have hm : (s.N - 1) * (X \ s.B).card + (X \ s.B).card =
      s.N * (X \ s.B).card := by
    rw [← Nat.succ_mul, show (s.N - 1).succ = s.N by omega]
  unfold raw at hx
  omega

theorem strong_of_inside {X : Finset V} (h : s.inner.data.Strong (s.inside X)) :
    s.node.data.Strong X := by
  intro Y hxy hne
  change X ⊆ Y at hxy
  have hi := s.inside_mono hxy
  have ho : X \ s.B ⊆ Y \ s.B := sdiff_subset_sdiff hxy Subset.rfl
  change s.node.δ X < s.node.δ Y
  rw [s.split_delta, s.split_delta]
  by_cases he : s.inside X = s.inside Y
  · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hxy, hne⟩)
    have hx := s.split_card X
    have hy := s.split_card Y
    rw [he] at hx ⊢
    have hn := s.three
    exact Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0 < s.N - 1)) _
  · exact Nat.add_lt_add_of_lt_of_le (h _ hi he) (Nat.mul_le_mul_left _ (card_le_card ho))

/-- Take strong closure inside B and leave all other points unchanged. -/
def close (X : Finset V) := X \ s.B ∪ P.cl (X ∩ s.B)

theorem sub_close (X : Finset V) : X ⊆ s.close X := by
  have h := union_subset_union (Subset.rfl : X \ s.B ⊆ X \ s.B) (P.ext (X ∩ s.B))
  rwa [sdiff_union_inter] at h

theorem close_inside (X : Finset V) : s.close X ∩ s.B = P.cl (X ∩ s.B) := by
  have hi : P.cl (X ∩ s.B) ⊆ s.B := s.cl_sub inter_subset_right
  ext a
  simp only [close, mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact (h.2 ha).elim
    exact h
  exact fun h => ⟨Or.inr h, hi h⟩

theorem close_outside (X : Finset V) : s.close X \ s.B = X \ s.B := by
  have hi : P.cl (X ∩ s.B) ⊆ s.B := s.cl_sub inter_subset_right
  ext a
  simp only [close, mem_union, mem_sdiff]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact h
    exact (ha (hi h)).elim
  exact fun h => ⟨Or.inl h, h.2⟩

theorem close_strong (X : Finset V) : s.node.data.Strong (s.close X) := by
  apply s.strong_of_inside
  have he : s.inside (s.close X) = s.core.cl (s.inside X) := by
    have h := s.core_eq X
    rw [← s.close_inside, ← s.restrict_inside] at h
    have hh := congrArg s.inside h
    rw [s.inside_forget, s.inside_forget] at hh
    exact hh.symm
  rw [he]
  exact s.core.strong s.core_size s.large (s.core.idem _)

theorem isClosure (X : Finset V) : s.node.data.IsClosure X (s.close X) := by
  apply s.node.data.canonical_closure (s.sub_close X) (s.close_strong X)
  intro Y hxy hyz
  change X ⊆ Y at hxy
  change Y ⊆ s.close X at hyz
  have he : P.cl (Y ∩ s.B) = P.cl (s.close X ∩ s.B) := by
    apply Subset.antisymm (P.mono (inter_subset_inter hyz Subset.rfl))
    rw [s.close_inside, P.idem]
    exact P.mono (inter_subset_inter hxy Subset.rfl)
  have ho : Y \ s.B = s.close X \ s.B := by
    apply Subset.antisymm (sdiff_subset_sdiff hyz Subset.rfl)
    rw [s.close_outside]
    exact sdiff_subset_sdiff hxy Subset.rfl
  change s.node.δ Y + Y.card = s.node.δ (s.close X) + (s.close X).card
  rw [s.node.δ_add, s.node.δ_add]
  change s.raw Y = s.raw (s.close X)
  unfold raw
  rw [he, ho]

theorem close_on {X : Finset V} (hx : X ⊆ s.B) : s.close X = P.cl X := by
  rw [close, inter_eq_left.mpr hx, sdiff_eq_empty_iff_subset.mpr hx, empty_union]

/-- Every nonempty closed part has the inherited block structure. -/
def block (C : Finset V) (hsub : C ⊆ s.B) (hc : P.cl C = C) : s.node.Block where
  pts := C
  cl := P.cl
  F := F s.b s.q
  inside h := by
    have h' := P.mono h
    rwa [hc] at h'
  extends_set _ := P.ext _
  monotone h _ := P.mono h
  idem _ := P.idem _
  canonical := by
    intro X hx
    have h := hx.trans hsub
    change s.raw X = _
    rw [raw, inter_eq_left.mpr h, sdiff_eq_empty_iff_subset.mpr h, card_empty, Nat.mul_zero,
      Nat.add_zero]
  strong := by
    intro X hx _
    have hs := s.close_strong X
    rwa [s.close_on (hx.trans hsub)] at hs
  empty := P.empty

end Stage

/-- The eligibility of a finite ideal refers to its full diagram in P.
We allow the empty diagram at every level. These are the only properties
of the lists needed to choose the initial path. -/
structure Lists (P : ClosedParts V) where
  eligible : ℕ → Finset V → Prop
  empty : ∀ n, eligible n ∅
  later : ∀ {n m C}, n ≤ m → eligible n C → eligible m C
  eventual : ∀ C, P.cl C = C → ∃ n, eligible n C
  restrict : ∀ {n C D}, eligible n C → D ⊆ C → P.cl D = D → eligible n D
  b : ℕ → ℕ
  q : ℕ → ℕ
  size : ∀ {n C}, eligible n C → C.card ≤ b n
  large : ∀ n, 2 ^ b n < q n

/-- An increasing exhaustion by closed finite sets admitted at their level. -/
structure Path (L : Lists P) where
  B : ℕ → Finset V
  closed : ∀ n, P.cl (B n) = B n
  ok : ∀ n, L.eligible n (B n)
  inc : ∀ {n m}, n ≤ m → B n ⊆ B m
  covers : ∀ X, ∃ n, X ⊆ B n

namespace Lists

/-- Slow down an enumeration. At level n use the longest of the first n
prefixes whose closure already has an eligible diagram. -/
theorem exists_path [Countable V] [Nonempty V] (L : Lists P) : Nonempty (Path L) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat V
  choose k hk using hf
  let A (i : ℕ) := P.cl ((range i).image f)
  have closed (i : ℕ) : P.cl (A i) = A i := P.idem _
  have inc {i j : ℕ} (h : i ≤ j) : A i ⊆ A j :=
    P.mono (image_subset_image (range_mono h))
  let R (n : ℕ) := (range (n + 1)).filter fun i => L.eligible n (A i)
  have hne (n : ℕ) : (R n).Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    simpa [A,P.empty] using L.empty n
  let r (n : ℕ) := (R n).max' (hne n)
  have hr (n : ℕ) : r n ∈ R n := max'_mem _ _
  have hmono {m n : ℕ} (h : m ≤ n) : r m ≤ r n := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hr m)
    exact (R n).le_max' _ (mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp hi).trans_le (Nat.succ_le_succ h)), L.later h he⟩)
  refine ⟨⟨fun n => A (r n), fun _ => closed _, fun n => (mem_filter.mp (hr n)).2,
    fun {_ _} h => inc (hmono h), ?_⟩⟩
  intro X
  let i := X.sup (fun x => k x + 1)
  have hsub : X ⊆ A i := by
    intro x hx
    have hi : k x + 1 ≤ i := Finset.le_sup (f := fun x => k x + 1) hx
    exact P.ext _ (mem_image.mpr ⟨k x, mem_range.mpr hi, hk x⟩)
  obtain ⟨j,hj⟩ := L.eventual (A i) (closed i)
  have him : i ∈ R (max i j) := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)), L.later (le_max_right _ _) hj⟩
  exact ⟨max i j, hsub.trans (inc ((R _).le_max' _ him))⟩

end Lists

namespace Path

variable {L : Lists P} (p : Path L)

def level (n : ℕ) : Stage P :=
  ⟨p.B n, p.closed n, L.b n, L.q n, L.size (p.ok n), L.large n⟩

def IsBlock (n : ℕ) (X : Finset V) : Prop :=
  X.Nonempty ∧ X ⊆ p.B n ∧ P.cl X = X

def Pending (n : ℕ) (X : Finset V) : Prop :=
  X.Nonempty ∧ ¬∃ C, p.IsBlock n C ∧ X ⊆ C

theorem pending_iff (n : ℕ) (X : Finset V) : p.Pending n X ↔ ¬X ⊆ p.B n := by
  constructor
  · rintro ⟨hx,hn⟩ h
    exact hn ⟨p.B n, ⟨hx.mono h, Subset.rfl, p.closed n⟩, h⟩
  · intro hn
    refine ⟨nonempty_iff_ne_empty.mpr (fun e => hn (e.symm ▸ empty_subset _)), ?_⟩
    rintro ⟨C, ⟨_,hC,_⟩, hx⟩
    exact hn (hx.trans hC)

theorem block_eligible {n : ℕ} {C : Finset V} (h : p.IsBlock n C) : L.eligible n C :=
  L.restrict (p.ok n) h.2.1 h.2.2

/-- On identity edges each block persists with its original vertices and
its diagram in the common structure P. -/
theorem block_later {n m : ℕ} {C : Finset V} (h : p.IsBlock n C)
    (hnm : n ≤ m) : p.IsBlock m C :=
  ⟨h.1,h.2.1.trans (p.inc hnm),h.2.2⟩

theorem block_eventually {X : Finset V} (hx : X.Nonempty) :
    ∃ n, ∀ m ≥ n, p.IsBlock m (P.cl X) := by
  obtain ⟨n,hn⟩ := p.covers (P.cl X)
  exact ⟨n, fun _ h => ⟨hx.mono (P.ext X), hn.trans (p.inc h), P.idem X⟩⟩

variable [DecidableEq V]

def asBlock {n : ℕ} {C : Finset V} (h : p.IsBlock n C) : (p.level n).node.Block :=
  (p.level n).block C h.2.1 h.2.2

theorem inter_block {n : ℕ} {C D : Finset V}
    (hC : p.IsBlock n C) (hD : p.IsBlock n D) (h : (C ∩ D).Nonempty) :
    p.IsBlock n (C ∩ D) := by
  refine ⟨h, Subset.trans inter_subset_left hC.2.1, Subset.antisymm ?_ (P.ext _)⟩
  have hc := P.mono (show C ∩ D ⊆ C from inter_subset_left)
  have hd := P.mono (show C ∩ D ⊆ D from inter_subset_right)
  rw [hC.2.2] at hc
  rw [hD.2.2] at hd
  exact subset_inter hc hd

/-- The identity map followed by strong closure at the next node. -/
def plus (n : ℕ) (X : Finset V) := (p.level (n + 1)).close X

theorem plus_closure (n : ℕ) (X : Finset V) :
    (p.level (n+1)).node.data.IsClosure X (p.plus n X) :=
  (p.level _).isClosure X

theorem plus_block {n : ℕ} {C : Finset V} (h : p.IsBlock n C) :
    p.plus n C = C := by
  have h' := p.block_later h (Nat.le_succ n)
  exact ((p.level (n+1)).close_on h'.2.1).trans h'.2.2

theorem plus_resolved {n : ℕ} {X : Finset V} (h : X ⊆ p.B n) (hne : X.Nonempty) :
    p.IsBlock (n+1) (p.plus n X) := by
  have h' : X ⊆ (p.level (n+1)).B := h.trans (p.inc (Nat.le_succ n))
  rw [plus, (p.level (n+1)).close_on h']
  exact ⟨hne.mono (P.ext _), (p.level (n+1)).cl_sub h', P.idem _⟩

/-- The least index with X contained in the chosen ideal. -/
noncomputable def first (X : Finset V) := Nat.find (p.covers X)

theorem first_le {X : Finset V} {n : ℕ} : p.first X ≤ n ↔ X ⊆ p.B n :=
  ⟨fun h => (Nat.find_spec (p.covers X)).trans (p.inc h), Nat.find_min' (p.covers X)⟩

theorem first_mono {X Y : Finset V} (h : X ⊆ Y) : p.first X ≤ p.first Y :=
  p.first_le.mpr (h.trans (p.first_le.mp le_rfl))

theorem pending_lt {X : Finset V} {n : ℕ} (h : p.Pending n X) : n < p.first X :=
  lt_of_not_ge fun h' => (p.pending_iff _ _).mp h (p.first_le.mp h')

/-- For an identity edge, closing a pending source at the next level
preserves its first inclusion index even if it becomes resolved there. -/
theorem first_plus {X : Finset V} {n : ℕ} (h : p.Pending n X) :
    p.first (p.plus n X) = p.first X := by
  apply Nat.le_antisymm _ (p.first_mono ((p.level (n+1)).sub_close X))
  apply p.first_le.mpr
  have hi : (p.level (n+1)).B ⊆ p.B (p.first X) := p.inc (p.pending_lt h)
  exact union_subset (sdiff_subset.trans (p.first_le.mp le_rfl))
    (((p.level (n+1)).cl_sub inter_subset_right).trans hi)

variable {I : Type} [LinearOrder I] (t : ℕ → I)

noncomputable def deadline (X : Finset V) := t (p.first X)

/-- All three deadline rules for the initial path. -/
theorem deadline_rules (ht : StrictMono t) :
    (∀ n X, p.Pending n X → t n < p.deadline t X) ∧
    (∀ X Y, X ⊆ Y → p.deadline t X ≤ p.deadline t Y) ∧
    (∀ n X, p.Pending n X → p.Pending (n+1) (p.plus n X) →
      p.deadline t (p.plus n X) ≤ p.deadline t X) := by
  refine ⟨fun _ _ h => ht (p.pending_lt h), fun _ _ h => ht.monotone (p.first_mono h), ?_⟩
  intro n X h _
  unfold deadline
  rw [p.first_plus h]

end Path

section Ideals

variable [SemilatticeSup V]

/-- Finite principal ideals in the given join-semilattice. -/
structure Ideals (V : Type) [SemilatticeSup V] where
  down : V → Finset V
  mem : ∀ {x y}, y ∈ down x ↔ y ≤ x

namespace Ideals

variable (D : Ideals V)

/-- The empty part is included even if V has a least element. -/
def span (X : Finset V) :=
  if h : X.Nonempty then D.down (X.sup' h id) else ∅

theorem extensive (X : Finset V) : X ⊆ D.span X := by
  intro x hx
  rw [span, dite_eq_left (show X.Nonempty from ⟨x,hx⟩)]
  exact D.mem.mpr (Finset.le_sup' id hx)

theorem monotone {X Y : Finset V} (h : X ⊆ Y) : D.span X ⊆ D.span Y := by
  by_cases hx : X.Nonempty
  · rw [span, span, dite_eq_left hx, dite_eq_left (hx.mono h)]
    intro a ha
    exact D.mem.mpr ((D.mem.mp ha).trans (Finset.sup'_mono id h hx))
  · rw [span, dite_eq_right hx]
    exact empty_subset _

theorem span_empty : D.span ∅ = ∅ := by simp [span]

theorem span_down (x : V) : D.span (D.down x) = D.down x := by
  apply Subset.antisymm _ (D.extensive _)
  have h : (D.down x).Nonempty := ⟨x,D.mem.mpr le_rfl⟩
  rw [span, dite_eq_left h]
  intro a ha
  exact D.mem.mpr ((D.mem.mp ha).trans (Finset.sup'_le h id (fun _ hx => D.mem.mp hx)))

def parts : ClosedParts V where
  cl := D.span
  empty := D.span_empty
  ext := D.extensive
  mono h := D.monotone h
  idem X := by
    by_cases hx : X.Nonempty
    · have he : D.span X = D.down (X.sup' hx id) := dite_eq_left hx
      rw [he, D.span_down]
    · have he : D.span X = ∅ := dite_eq_right hx
      rw [he, D.span_empty]

theorem principal_iff {X : Finset V} (hx : X.Nonempty) :
    D.parts.cl X = X ↔ ∃ a, X = D.down a := by
  constructor
  · intro h
    refine ⟨X.sup' hx id, ?_⟩
    change D.span X = X at h
    rw [span, dite_eq_left hx] at h
    exact h.symm
  · rintro ⟨x,rfl⟩
    exact D.span_down x

variable {L : Lists D.parts} (p : Path L)

theorem principal_block {n : ℕ} {C : Finset V} :
    p.IsBlock n C ↔ ∃ a ∈ p.B n, C = D.down a := by
  constructor
  · rintro ⟨hc,hsub,hcl⟩
    obtain ⟨a,rfl⟩ := (D.principal_iff hc).mp hcl
    exact ⟨a,hsub (D.mem.mpr le_rfl),rfl⟩
  · rintro ⟨a,ha,rfl⟩
    have hsub : D.down a ⊆ p.B n := by
      have h : (p.B n).Nonempty := ⟨a,ha⟩
      have he : D.span (p.B n) = p.B n := p.closed n
      rw [span, dite_eq_left h] at he
      intro x hx
      have hmem : x ∈ D.down ((p.B n).sup' h id) :=
        D.mem.mpr ((D.mem.mp hx).trans (Finset.le_sup' id ha))
      rwa [he] at hmem
    exact ⟨⟨a,D.mem.mpr le_rfl⟩,hsub,D.span_down a⟩

theorem eventually_down (a : V) :
    ∃ n, ∀ m ≥ n, p.IsBlock m (D.down a) := by
  obtain ⟨n,h⟩ := p.covers (D.down a)
  exact ⟨n, fun _ hm => ⟨⟨a,D.mem.mpr le_rfl⟩, h.trans (p.inc hm), D.span_down a⟩⟩

end Ideals

/-- The initial cofinal configuration before the extension construction.
All occurrences of a vertex are identified by the identity edges. Each
of its finite principal ideals eventually appears as a permanent block. -/
theorem exists_identity_path [Countable V] [Nonempty V] [DecidableEq V]
    (D : Ideals V) (L : Lists D.parts) {I : Type} [LinearOrder I]
    (t : ℕ → I) (ht : StrictMono t) :
    ∃ p : Path L,
      (∀ a, ∃ n, ∀ m ≥ n, p.IsBlock m (D.down a)) ∧
      (∀ n C, p.IsBlock n C → L.eligible n C ∧ p.IsBlock (n+1) C ∧ p.plus n C = C) ∧
      (∀ n X, (p.level (n+1)).node.data.IsClosure X (p.plus n X)) ∧
      (∀ n X, p.Pending n X → t n < p.deadline t X) ∧
      (∀ X Y, X ⊆ Y → p.deadline t X ≤ p.deadline t Y) ∧
      (∀ n X, p.Pending n X → p.Pending (n+1) (p.plus n X) →
        p.deadline t (p.plus n X) ≤ p.deadline t X) := by
  obtain ⟨p⟩ := L.exists_path
  exact ⟨p,D.eventually_down p,fun n _ h =>
    ⟨p.block_eligible h, p.block_later h (Nat.le_succ n), p.plus_block h⟩,
    p.plus_closure, p.deadline_rules t ht⟩

open Audit.Ideals

variable {D : Ideals V} {L : Lists D.parts} {R A : Type} {S : System R A}

/-- The local properties needed of the chain of amalgamations over the
initial path. R consists of surviving occurrences only. At each positive
birth stage only finitely many levels are in the common tree. At or
above its height the next edge can only take a survivor to an older
occurrence. No hypothesis on the quotient is imposed. -/
structure Extension (p : Path L) (S : System R A) where
  original : ℕ → V → R
  level : ∀ n x, S.level (original n x) = n
  injective : ∀ n, Function.Injective (original n)
  identity : ∀ n x, S.step (original n x) = original (n+1) x
  birth : R → ℕ
  height : ℕ → ℕ
  initial : ∀ x, birth x = 0 → ∃ a, original (S.level x) a = x
  earlier : ∀ x, birth (S.step x) ≤ birth x
  drop : ∀ x, 0 < birth x → height (birth x) ≤ S.level x →
    birth (S.step x) < birth x
  retained : ∀ n a, p.IsBlock n (D.down a) →
    ∃ b, S.top b = original n a ∧
      ∀ y, S.mem b y ↔ ∃ x ∈ D.down a, original n x = y

namespace Extension

variable {p : Path L} (E : Extension p S)

def encode (a : V) := S.cls (E.original 0 a)

theorem advance (a : V) (n : ℕ) :
    walk S.step n (E.original 0 a) = E.original n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, E.identity]

theorem same (a : V) (n : ℕ) : S.cls (E.original n a) = E.encode a := by
  rw [← E.advance]
  exact S.walk_cls _ _

theorem distinct : Function.Injective E.encode := by
  intro a b h
  obtain ⟨i,j,hij⟩ := S.merged h
  rw [E.advance,E.advance] at hij
  have ht := congrArg S.level hij
  rw [E.level,E.level] at ht
  subst j
  exact E.injective _ hij

/-- A survivor reaches an original point in finitely many steps. Either
its stage of birth falls or the remaining distance to the last level
of that stage decreases. -/
theorem reaches (x : R) :
    ∃ i a, walk S.step i x = E.original (S.level x + i) a := by
  suffices h : ∀ b y, E.birth y ≤ b →
      ∃ i a, walk S.step i y = E.original (S.level y + i) a from h _ x le_rfl
  intro b
  induction b with
  | zero =>
    intro y hy
    obtain ⟨a,ha⟩ := E.initial y (by omega)
    exact ⟨0,a,ha.symm⟩
  | succ b ih =>
    intro y hy
    let j := E.height (b+1)
    let z := walk S.step j y
    have hbound (i : ℕ) : E.birth (walk S.step i y) ≤ b+1 := by
      induction i with
      | zero => exact hy
      | succ i hi => exact (E.earlier _).trans hi
    have hz : E.birth z ≤ b+1 := hbound j
    have hl : S.level z = S.level y + j := S.walk_level j y
    have hstep : E.birth (S.step z) ≤ b := by
      by_cases he : E.birth z = b+1
      · have high : E.height (E.birth z) ≤ S.level z := by
          rw [he,hl]
          exact Nat.le_add_left _ _
        have hd := E.drop z (by omega) high
        omega
      have hd := E.earlier z
      omega
    obtain ⟨i,a,ha⟩ := ih (S.step z) hstep
    refine ⟨i+(j+1),a,?_⟩
    have hh : S.level (S.step z) + i = S.level y + (i+(j+1)) := by
      rw [S.nextLevel,hl]
      omega
    rw [hh] at ha
    rw [walk_add]
    exact ha

theorem onto : Function.Surjective E.encode := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨i,a,h⟩ := E.reaches x
  refine ⟨a,?_⟩
  rw [← E.same a (S.level x + i), ← h]
  exact S.walk_cls _ _

/-- The extension leaves the original semilattice unchanged on passing
to eventual equality. The order is the one read in continuing blocks. -/
theorem below_iff (a b : V) : S.below (E.encode a) (E.encode b) ↔ a ≤ b := by
  obtain ⟨n,hn⟩ := D.eventually_down p b
  obtain ⟨c,ht,hm⟩ := E.retained n b (hn n le_rfl)
  have hb : S.cls (S.top c) = E.encode b := by rw [ht, E.same]
  rw [← hb, ← S.whole_ideal]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨x,hx,rfl⟩ := (hm y).mp hy
    have eq : x = a := E.distinct ((E.same x n).symm.trans he)
    exact eq ▸ D.mem.mp hx
  · intro h
    exact ⟨E.original n a,(hm _).mpr ⟨a,D.mem.mpr h,rfl⟩,E.same a n⟩

theorem decoded :
    ∃ e : V ≃ S.Decoded, (∀ a b, S.below (e a) (e b) ↔ a ≤ b) ∧
      ∀ n x, S.cls (E.original n x) = e x :=
  ⟨Equiv.ofBijective E.encode ⟨E.distinct,E.onto⟩,E.below_iff,fun n x => E.same x n⟩

/-- Agreement of tuple labels on each retained ideal gives agreement
everywhere. The index type W may be the finite list of positions in
a tuple, including repetitions. -/
theorem labels {W K : Type} [Fintype W] (original : (W → V) → K)
    (read : (W → S.Decoded) → K)
    (agree : ∀ n a, p.IsBlock n (D.down a) → ∀ f : W → V, (∀ i, f i ∈ D.down a) →
      read (fun i => S.cls (E.original n (f i))) = original f)
    [Nonempty V] (f : W → V) :
    read (fun i => E.encode (f i)) = original f := by
  classical
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let X := insert v (univ.image f)
  obtain ⟨n,h⟩ := p.covers X
  have hv : v ∈ p.B n := h (mem_insert_self _ _)
  have hn : (p.B n).Nonempty := ⟨v,hv⟩
  obtain ⟨a,he⟩ := (D.principal_iff hn).mp (p.closed n)
  have block : p.IsBlock n (D.down a) := he ▸ (show p.IsBlock n (p.B n) from
    ⟨hn, Subset.rfl, p.closed n⟩)
  have hf : ∀ i, f i ∈ D.down a := fun i =>
    he ▸ h (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have eq := agree n a block f hf
  simpa only [E.same] using eq

end Extension

namespace Path
variable (p : Path L)

/-- The actual level-tagged occurrences and continuing blocks of the
initial configuration, before any extension. The tag of a block is
its level and its largest vertex. -/
def initial : System (ℕ × V) {u : ℕ × V // u.2 ∈ p.B u.1} where
  level x := x.1
  step x := (x.1 + 1, x.2)
  up b := ⟨(b.val.1+1,b.val.2), p.inc (Nat.le_succ _) b.property⟩
  mem b x := x.1 = b.val.1 ∧ x.2 ≤ b.val.2
  localLE _ x y := x.2 ≤ y.2
  top b := b.val
  nextLevel _ := rfl
  sameLevel _ _ _ hx hy := hx.1.trans hy.1.symm
  topMem _ := ⟨rfl,le_rfl⟩
  toTop _ _ h := h.2
  forward _ _ h := ⟨congrArg Nat.succ h.1,h.2⟩
  onto := by
    rintro b ⟨n,y⟩ ⟨h,hy⟩
    exact ⟨(b.val.1,y),⟨rfl,hy⟩,Prod.ext h.symm rfl⟩
  injective := by
    intro _ x y hx hy he
    have eq := congrArg Prod.snd he
    exact Prod.ext (hx.1.trans hy.1.symm) eq
  monotone _ _ _ _ _ h := h
  overlap _ _ _ _ hx hy hy' h := ⟨(hx.1.trans hy.1.symm).trans hy'.1,h.trans hy'.2⟩

/-- The survivor hypotheses already hold for the initial configuration. -/
def initialExtension : Extension p p.initial where
  original n a := (n,a)
  level _ _ := rfl
  injective _ _ _ h := congrArg Prod.snd h
  identity _ _ := rfl
  birth _ := 0
  height _ := 0
  initial x _ := ⟨x.2,rfl⟩
  earlier _ := le_rfl
  drop _ h _ := (Nat.lt_irrefl _ h).elim
  retained := by
    intro n a h
    have ha : a ∈ p.B n := h.2.1 (D.mem.mpr le_rfl)
    refine ⟨⟨(n,a),ha⟩,rfl,?_⟩
    rintro ⟨m,y⟩
    change (m = n ∧ y ≤ a) ↔ ∃ x ∈ D.down a, (n,x) = (m,y)
    simp [D.mem,eq_comm,and_comm]

end Path

end Ideals

end Transfer.Realization

#print axioms Transfer.Realization.Stage.representation
#print axioms Transfer.Realization.Stage.isClosure
#print axioms Transfer.Realization.exists_identity_path
#print axioms Transfer.Realization.Extension.decoded
#print axioms Transfer.Realization.Extension.labels
