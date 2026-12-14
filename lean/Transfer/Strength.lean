/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
Supplementary check of Lemma 3.1(1) in vaught_finitary_transfer.tex.

`F` represents the finite subsets of a possibly infinite node. The hypotheses
of `Data` are the inclusion order with binary intersection and union, strict
growth of cardinality under proper inclusion, submodularity of the nonnegative
integer predimension, and an upper bound on size at each predimension.
In the manuscript one can take bound n = 2^n - 1. The derivation of these
hypotheses from the auxiliary sets and logarithmic growth is outside this file.

A `Space` represents an arbitrary subset by its action on finite sets.
Its two laws say that cut Y is contained in Y and that for X contained in Y,
X lies in the subset exactly when X is contained in cut Y. In particular,
the subset itself need not be a member of F. There is no assumption that
closures, minimizers or strong supersets exist.
-/

namespace Audit.Strength

universe u v

structure Data (F : Type u) where
  sub : F → F → Prop
  refl : ∀ x, sub x x
  trans : ∀ {x y z}, sub x y → sub y z → sub x z
  antisymm : ∀ {x y}, sub x y → sub y x → x = y
  meet : F → F → F
  join : F → F → F
  meetLeft : ∀ x y, sub (meet x y) x
  meetRight : ∀ x y, sub (meet x y) y
  lower : ∀ {x y z}, sub x y → sub x z → sub x (meet y z)
  joinLeft : ∀ x y, sub x (join x y)
  joinRight : ∀ x y, sub y (join x y)
  size : F → Nat
  larger : ∀ {x y}, sub x y → x ≠ y → size x < size y
  δ : F → Nat
  submod : ∀ x y, δ (meet x y) + δ (join x y) ≤ δ x + δ y
  bound : Nat → Nat
  bounded : ∀ x, size x ≤ bound (δ x)

variable {F : Type u} (D : Data F)

def Data.Strong (A : F) : Prop :=
  ∀ Y, D.sub A Y → A ≠ Y → D.δ A < D.δ Y

theorem Data.meet_eq {x y : F} : D.meet x y = x ↔ D.sub x y := by
  constructor
  · intro e
    exact e ▸ D.meetRight x y
  · intro h
    exact D.antisymm (D.meetLeft x y) (D.lower (D.refl x) h)

structure Space (D : Data F) where
  cut : F → F
  inside : ∀ x, D.sub (cut x) x
  fixed : ∀ {x y}, D.sub x y → (cut x = x ↔ D.sub x (cut y))

def Data.principal (A : F) : Space D where
  cut x := D.meet x A
  inside x := D.meetLeft x A
  fixed := by
    intro x y h
    rw [D.meet_eq]
    exact ⟨fun hx => D.lower h hx, fun hx => D.trans hx (D.meetRight y A)⟩

def Data.whole : Space D where
  cut x := x
  inside := D.refl
  fixed h := ⟨fun _ => h, fun _ => rfl⟩

namespace Space

variable {D} (A B C : Space D)

def StrongIn : Prop :=
  (∀ x, A.cut x = x → B.cut x = x) ∧
  ∀ x, B.cut x = x → A.cut x ≠ x → D.δ (A.cut x) < D.δ x

theorem idem (x : F) : A.cut (A.cut x) = A.cut x :=
  (A.fixed (A.inside x)).mpr (D.refl _)

theorem fixed_both (x : F) :
    A.cut (B.cut x) = x ↔ A.cut x = x ∧ B.cut x = x := by
  constructor
  · intro h
    have hx := A.inside (B.cut x)
    rw [h] at hx
    have hb := D.antisymm (B.inside x) hx
    rw [hb] at h
    exact ⟨h, hb⟩
  · rintro ⟨ha, hb⟩
    rw [hb, ha]

def inter : Space D where
  cut x := A.cut (B.cut x)
  inside x := D.trans (A.inside _) (B.inside x)
  fixed := by
    intro x y h
    rw [fixed_both]
    constructor
    · rintro ⟨ha, hb⟩
      exact (A.fixed ((B.fixed h).mp hb)).mp ha
    · intro hx
      have hb := D.trans hx (A.inside (B.cut y))
      exact ⟨(A.fixed hb).mpr hx, (B.fixed h).mpr hb⟩

theorem cut_cut (ab : ∀ y, A.cut y = y → B.cut y = y) (x : F) :
    A.cut (B.cut x) = A.cut x := by
  apply D.antisymm
  · exact (A.fixed ((A.inter B).inside x)).mp (A.idem (B.cut x))
  · have h := (B.fixed (A.inside x)).mp (ab _ (A.idem x))
    exact (A.fixed h).mp (A.idem x)

theorem trans (ab : A.StrongIn B) (bc : B.StrongIn C) : A.StrongIn C := by
  refine ⟨fun x h => bc.1 x (ab.1 x h), ?_⟩
  intro x hc hx
  by_cases hb : B.cut x = x
  · exact ab.2 x hb hx
  · have hlt := bc.2 x hc hb
    rw [← A.cut_cut B ab.1 x]
    by_cases he : A.cut (B.cut x) = B.cut x
    · rw [he]
      exact hlt
    · exact Nat.lt_trans (ab.2 _ (B.idem x) he) hlt

theorem restrict (ab : A.StrongIn B) :
    (A.inter C).StrongIn (B.inter C) := by
  constructor
  · intro x hx
    obtain ⟨ha, hc⟩ := (A.fixed_both C x).mp hx
    exact (B.fixed_both C x).mpr ⟨ab.1 x ha, hc⟩
  · intro x hx hn
    obtain ⟨hb, hc⟩ := (B.fixed_both C x).mp hx
    change A.cut (C.cut x) ≠ x at hn
    change D.δ (A.cut (C.cut x)) < D.δ x
    rw [hc] at hn ⊢
    exact ab.2 x hb hn

theorem inter_strong (ha : A.StrongIn D.whole) (hb : B.StrongIn D.whole) :
    (A.inter B).StrongIn D.whole :=
  trans (A.inter B) B D.whole (restrict A D.whole B ha) hb

/-- If C is the intersection of an arbitrary family of strong subsets,
then it is strong. Each nontrivial cut strictly decreases the finite size,
so no compactness assumption on the family is needed. -/
theorem family_strong {ι : Type v} (U : ι → Space D)
    (hc : ∀ x, C.cut x = x ↔ ∀ i, (U i).cut x = x)
    (hu : ∀ i, (U i).StrongIn D.whole) : C.StrongIn D.whole := by
  refine ⟨fun _ _ => rfl, ?_⟩
  suffices h : ∀ n x, D.size x = n → C.cut x ≠ x → D.δ (C.cut x) < D.δ x from
    fun x _ hx => h _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hn hx
    have bad : ∃ i, (U i).cut x ≠ x := by
      apply Classical.byContradiction
      intro he
      exact hx ((hc x).mpr fun i => Classical.byContradiction fun h => he ⟨i, h⟩)
    obtain ⟨i, hi⟩ := bad
    have drop := (hu i).2 x rfl hi
    have same := C.cut_cut (U i) (fun y hy => (hc y).mp hy i) x
    rw [← same]
    by_cases e : C.cut ((U i).cut x) = (U i).cut x
    · rw [e]
      exact drop
    · have smaller := D.larger ((U i).inside x) hi
      rw [hn] at smaller
      exact Nat.lt_trans (ih _ smaller _ rfl e) drop

end Space

/-- Submodularity converts the condition on proper finite supersets into
the strict inequality on every finite set meeting the complement. -/
theorem Data.strong_iff (A : F) :
    D.Strong A ↔ (D.principal A).StrongIn D.whole := by
  constructor
  · intro ha
    refine ⟨fun _ _ => rfl, ?_⟩
    intro y _ hy
    change D.meet y A ≠ y at hy
    have hj : A ≠ D.join y A := by
      intro e
      exact hy (D.meet_eq.mpr (e.symm ▸ D.joinLeft y A))
    have h1 := ha _ (D.joinRight y A) hj
    have h2 := D.submod y A
    change D.δ (D.meet y A) < D.δ y
    omega
  · intro ha y hay hne
    have he : D.meet y A = A :=
      D.antisymm (D.meetRight y A) (D.lower hay (D.refl A))
    have hn : D.meet y A ≠ y := fun h => hne (he.symm.trans h)
    have hlt : D.δ (D.meet y A) < D.δ y := ha.2 y rfl hn
    rw [he] at hlt
    exact hlt

private theorem minimize (P : F → Prop) (f : F → Nat) (x : F) (hx : P x) :
    ∃ z, P z ∧ ∀ y, P y → f z ≤ f y := by
  by_cases h : ∃ y, P y ∧ f y < f x
  · obtain ⟨y, hy, hlt⟩ := h
    exact minimize P f y hy
  · exact ⟨x, hx, fun y hy => Nat.le_of_not_gt fun hl => h ⟨y, hy, hl⟩⟩
termination_by f x

/-- Least among all strong supersets, including infinite ones. -/
def Data.IsClosure (X Z : F) : Prop :=
  D.sub X Z ∧ D.Strong Z ∧
    ∀ A : Space D, A.StrongIn D.whole → A.cut X = X → A.cut Z = Z

theorem Data.exists_closure (X : F) :
    ∃ Z, D.IsClosure X Z ∧ D.size Z ≤ D.bound (D.δ Z) ∧ D.δ Z ≤ D.δ X := by
  obtain ⟨m, hm, hmin⟩ := minimize (D.sub X) D.δ X (D.refl X)
  obtain ⟨z, ⟨hxz, hz⟩, hmax⟩ :=
    minimize (fun y => D.sub X y ∧ D.δ y = D.δ m)
      (fun y => D.bound (D.δ m) - D.size y) m ⟨hm, rfl⟩
  refine ⟨z, ⟨hxz, ?_, ?_⟩, D.bounded z, hz ▸ hmin X (D.refl X)⟩
  · intro y hzy hne
    have hxy := D.trans hxz hzy
    have hle := hmin y hxy
    have hsize := D.larger hzy hne
    by_cases he : D.δ y = D.δ m
    · have hmax' := hmax y ⟨hxy, he⟩
      have hb := D.bounded y
      rw [he] at hb
      omega
    · omega
  · intro A ha hax
    by_cases h : A.cut z = z
    · exact h
    · have hlt := ha.2 z rfl h
      have hle := hmin (A.cut z) ((A.fixed hxz).mp hax)
      omega

/-- The numerical closure bound used in the first-order tests. Here growth
is already in its equivalent exponential form. -/
theorem Data.closure_bound (X : F) (N : Nat)
    (growth : ∀ y, D.size y ≤ 2 ^ D.δ y - 1)
    (upper : D.δ X ≤ N * D.size X) :
    ∃ Z, D.IsClosure X Z ∧ D.size Z ≤ 2 ^ (N * D.size X) - 1 := by
  obtain ⟨z, hz, _, hle⟩ := D.exists_closure X
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hle upper)
  exact ⟨z, hz, Nat.le_trans (growth z) (Nat.sub_le_sub_right hp 1)⟩

/-- Strength can be tested on strict extensions up to the displayed bound.
This is a mathematical equivalence, not a formalization of first-order syntax. -/
theorem Data.strength_test (X : F) (N : Nat)
    (growth : ∀ y, D.size y ≤ 2 ^ D.δ y - 1)
    (upper : D.δ X ≤ N * D.size X) :
    D.Strong X ↔ ∀ y, D.sub X y → X ≠ y →
      D.size y ≤ 2 ^ (N * D.size X) - 1 → D.δ X < D.δ y := by
  constructor
  · exact fun h y hxy hne _ => h y hxy hne
  · intro h y hxy hne
    by_cases lt : D.δ X < D.δ y
    · exact lt
    · have le := Nat.le_trans (Nat.le_of_not_gt lt) upper
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) le
      exact h y hxy hne (Nat.le_trans (growth y) (Nat.sub_le_sub_right hp 1))

/-- Once Z is strong and contains X, it suffices to exclude proper strong
subsets of that single finite Z that still contain X. -/
theorem Data.closure_test (X Z : F) :
    D.IsClosure X Z ↔ D.sub X Z ∧ D.Strong Z ∧
      ∀ Y, D.sub X Y → D.sub Y Z → D.Strong Y → Y = Z := by
  constructor
  · intro hz
    refine ⟨hz.1, hz.2.1, ?_⟩
    intro y hxy hyz hs
    exact D.antisymm hyz (D.meet_eq.mp
      (hz.2.2 (D.principal y) ((D.strong_iff y).mp hs) (D.meet_eq.mpr hxy)))
  · rintro ⟨hxz, hs, hmin⟩
    obtain ⟨c, hc, _, _⟩ := D.exists_closure X
    have hcz : D.sub c Z := D.meet_eq.mp
      (hc.2.2 (D.principal Z) ((D.strong_iff Z).mp hs) (D.meet_eq.mpr hxz))
    exact (hmin c hc.1 hcz hc.2.1) ▸ hc

/-- For a block containing X, take B to be the principal ideal generated
by X. All sets between X and B then have the same raw value d = δ + size,
by the block formula in the manuscript. This proves the closure conclusion
given that identity and the required strength of the principal block. -/
theorem Data.canonical_closure {X B : F} (hxb : D.sub X B) (hb : D.Strong B)
    (same : ∀ Y, D.sub X Y → D.sub Y B →
      D.δ Y + D.size Y = D.δ B + D.size B) :
    D.IsClosure X B := by
  refine (D.closure_test X B).mpr ⟨hxb, hb, ?_⟩
  intro y hxy hyb hy
  apply Classical.byContradiction
  intro hn
  have hd := same y hxy hyb
  have hsize := D.larger hyb hn
  have hlt := hy B hyb hn
  omega

/-- The least strong superset is unique. -/
theorem Data.unique_closure {X Y Z : F} (hy : D.IsClosure X Y)
    (hz : D.IsClosure X Z) : Y = Z := by
  apply D.antisymm
  · exact D.meet_eq.mp (hy.2.2 (D.principal Z) ((D.strong_iff Z).mp hz.2.1)
      (D.meet_eq.mpr hz.1))
  · exact D.meet_eq.mp (hz.2.2 (D.principal Y) ((D.strong_iff Y).mp hy.2.1)
      (D.meet_eq.mpr hy.1))

/-- A finite subset of a strong subspace is strong there iff it is strong
in the original node. -/
theorem Data.strong_inside (A : Space D) (ha : A.StrongIn D.whole)
    {Y : F} (hy : A.cut Y = Y) :
    (D.principal Y).StrongIn A ↔ D.Strong Y := by
  constructor
  · intro h
    exact (D.strong_iff Y).mpr (Space.trans _ _ _ h ha)
  · intro h
    have hs := (D.strong_iff Y).mp h
    refine ⟨?_, fun x _ hx => hs.2 x rfl hx⟩
    intro x hx
    have hxy : D.sub x Y := D.meet_eq.mp hx
    exact (A.fixed hxy).mpr (by rw [hy]; exact hxy)

/-- Computing the least strong superset inside a strong subspace containing
X gives the ambient result Z. The comparison allows infinite competitors. -/
theorem Data.preserve_closure (A : Space D) (ha : A.StrongIn D.whole)
    {X Z : F} (hx : A.cut X = X) (hz : D.IsClosure X Z) :
    D.sub X Z ∧ (D.principal Z).StrongIn A ∧
      ∀ B : Space D, B.StrongIn A → B.cut X = X → B.cut Z = Z := by
  have hza := hz.2.2 A ha hx
  refine ⟨hz.1, (D.strong_inside A ha hza).mpr hz.2.1, ?_⟩
  intro B hb hbx
  exact hz.2.2 B (Space.trans B A D.whole hb ha) hbx

#print axioms Data.strong_iff
#print axioms Space.trans
#print axioms Space.restrict
#print axioms Space.inter_strong
#print axioms Space.family_strong
#print axioms Data.exists_closure
#print axioms Data.closure_bound
#print axioms Data.strength_test
#print axioms Data.closure_test
#print axioms Data.canonical_closure
#print axioms Data.unique_closure
#print axioms Data.strong_inside
#print axioms Data.preserve_closure

end Audit.Strength
