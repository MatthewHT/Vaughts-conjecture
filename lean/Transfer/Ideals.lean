/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
# Continuing blocks and the cut in the path lifting argument

This checks the principal ideal step of section 5 of vaught_finitary_transfer.tex.
R is the disjoint union of the surviving representatives at all levels on a
fixed path. B indexes just the continuing blocks, including their subblocks.
The forward map is total on R and need not be globally injective.

The hypotheses in System are local. Each block has a greatest element.
Its image at the next level is a block, and the map on that block is a
bijection preserving the local order. Overlap is downward closed, as follows
from the intersection being a principal ideal on each side. No saturation,
ambient quotient order, global injectivity or global ideal property is assumed.
The argument does not need finiteness. It does not prove that finite selections
eventually lie in continuing blocks. In cut_block this is the hypothesis hw.
-/

namespace Audit.Ideals

universe u v u' v'

def walk {A : Type u} (f : A → A) : Nat → A → A
  | 0, x => x
  | n + 1, x => f (walk f n x)

theorem walk_add {A : Type u} (f : A → A) (i j : Nat) (x : A) :
    walk f (i + j) x = walk f i (walk f j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact congrArg f ih

theorem walk_comm {A : Type u} (f : A → A) (i j : Nat) (x : A) :
    walk f i (walk f j x) = walk f j (walk f i x) := by
  rw [← walk_add, ← walk_add, Nat.add_comm i j]

structure System (R : Type u) (B : Type v) where
  level : R → Nat
  step : R → R
  up : B → B
  mem : B → R → Prop
  localLE : B → R → R → Prop
  top : B → R
  nextLevel : ∀ x, level (step x) = level x + 1
  sameLevel : ∀ b x y, mem b x → mem b y → level x = level y
  topMem : ∀ b, mem b (top b)
  toTop : ∀ b x, mem b x → localLE b x (top b)
  forward : ∀ b x, mem b x → mem (up b) (step x)
  onto : ∀ b y, mem (up b) y → ∃ x, mem b x ∧ step x = y
  injective : ∀ b x y, mem b x → mem b y → step x = step y → x = y
  monotone : ∀ b x y, mem b x → mem b y → localLE b x y →
    localLE (up b) (step x) (step y)
  overlap : ∀ b c x y, mem b x → mem b y → mem c y → localLE b x y → mem c x

namespace System

variable {R : Type u} {B : Type v} (S : System R B)

/-- Walks may start at different levels. Equality of tagged representatives
ensures that the common endpoint is at a common level. -/
def merge (x y : R) : Prop := ∃ i j, walk S.step i x = walk S.step j y

theorem merge_equiv : Equivalence S.merge := by
  constructor
  · intro x
    exact ⟨0, 0, rfl⟩
  · intro x y h
    obtain ⟨i, j, hij⟩ := h
    exact ⟨j, i, hij.symm⟩
  · intro x y z h h'
    obtain ⟨i, j, hij⟩ := h
    obtain ⟨k, l, hkl⟩ := h'
    refine ⟨k + i, j + l, ?_⟩
    rw [walk_add, walk_add, hij, walk_comm S.step k j, hkl]

def eventual : Setoid R := ⟨S.merge, S.merge_equiv⟩

abbrev Decoded := Quotient S.eventual

def cls (x : R) : S.Decoded := Quotient.mk S.eventual x

theorem merged {x y : R} (h : S.cls x = S.cls y) : S.merge x y :=
  Quotient.exact h

theorem walk_cls (n : Nat) (x : R) : S.cls (walk S.step n x) = S.cls x :=
  Quotient.sound (show S.merge (walk S.step n x) x from ⟨0, n, rfl⟩)

theorem walk_level (n : Nat) (x : R) :
    S.level (walk S.step n x) = S.level x + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, S.nextLevel, ih, Nat.add_assoc]

theorem walk_mem (n : Nat) {b : B} {x : R} (hx : S.mem b x) :
    S.mem (walk S.up n b) (walk S.step n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact S.forward _ _ ih

theorem walk_onto (n : Nat) (b : B) (y : R) (hy : S.mem (walk S.up n b) y) :
    ∃ x, S.mem b x ∧ walk S.step n x = y := by
  induction n generalizing y with
  | zero => exact ⟨y, hy, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, e⟩ := S.onto (walk S.up n b) y hy
    obtain ⟨x, hx, f⟩ := ih z hz
    exact ⟨x, hx, (congrArg S.step f).trans e⟩

theorem walk_mono (n : Nat) {b : B} {x y : R} (hx : S.mem b x)
    (hy : S.mem b y) (hxy : S.localLE b x y) :
    S.localLE (walk S.up n b) (walk S.step n x) (walk S.step n y) := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact S.monotone _ _ _ (S.walk_mem n hx) (S.walk_mem n hy) ih

theorem walk_inj (n : Nat) {b : B} {x y : R} (hx : S.mem b x) (hy : S.mem b y)
    (e : walk S.step n x = walk S.step n y) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact ih (S.injective _ _ _ (S.walk_mem n hx) (S.walk_mem n hy) e)

/-- Points of one continuing block cannot merge, even at a later stage. -/
theorem faithful {b : B} {x y : R} (hx : S.mem b x) (hy : S.mem b y)
    (e : S.cls x = S.cls y) : x = y := by
  obtain ⟨i, j, h⟩ := S.merged e
  have ht := congrArg S.level h
  rw [S.walk_level, S.walk_level, S.sameLevel b x y hx hy] at ht
  have hij : i = j := Nat.add_left_cancel ht
  subst j
  exact S.walk_inj i hx hy h

/-- Existential reading in *any* continuing block. -/
def below (p q : S.Decoded) : Prop :=
  ∃ (c : B) (x y : R), S.mem c x ∧ S.mem c y ∧ S.localLE c x y ∧
    S.cls x = p ∧ S.cls y = q

def occurs (b : B) (p : S.Decoded) : Prop :=
  ∃ x, S.mem b x ∧ S.cls x = p

/-- Transport two readings to a common point, use local downward closure
there, then pull the lower point back inside the original block. -/
theorem downward {b : B} {u : R} {p : S.Decoded} (hu : S.mem b u)
    (h : S.below p (S.cls u)) : S.occurs b p := by
  obtain ⟨c, x, y, hx, hy, hxy, hxp, hyu⟩ := h
  obtain ⟨i, j, hij⟩ := S.merged hyu
  have hu' := S.walk_mem j hu
  rw [← hij] at hu'
  have lower := S.overlap _ _ _ _ (S.walk_mem i hx) (S.walk_mem i hy) hu'
    (S.walk_mono i hx hy hxy)
  obtain ⟨z, hz, ez⟩ := S.walk_onto j b (walk S.step i x) lower
  refine ⟨z, hz, ?_⟩
  calc
    S.cls z = S.cls (walk S.step j z) := (S.walk_cls j z).symm
    _ = S.cls (walk S.step i x) := congrArg S.cls ez
    _ = p := (S.walk_cls i x).trans hxp

/-- The set of classes of a continuing block is exactly the principal ideal
at its top for the existential reading. -/
theorem whole_ideal (b : B) (p : S.Decoded) :
    S.occurs b p ↔ S.below p (S.cls (S.top b)) := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    exact ⟨b, x, S.top b, hx, S.topMem b, S.toTop b x hx, hxp, rfl⟩
  · exact S.downward (S.topMem b)

/-!
The cut in Lemma 5.3. Assume j is onto and preserves and reflects the
decoded order. These are consequences of being a diagram isomorphism.
For each x in the source block b, a representative w x of the prescribed
target class has been chosen in one continuing target block c. Values of
w outside b play no role. The local block rule supplies a subblock at
any vertex of c whose top is that vertex.

The conclusion concerns actual representatives at the cut, not just their
classes. It supplies the whole block needed for the strength argument.
-/
theorem cut_block {R' : Type u'} {B' : Type v'} (T : System R' B')
    (b : B) (c : B') (j : S.Decoded → T.Decoded)
    (surj : ∀ q, ∃ p, j p = q)
    (order : ∀ p q, S.below p q ↔ T.below (j p) (j q))
    (w : R → R') (hw : ∀ x, S.mem b x → T.mem c (w x))
    (image : ∀ x, S.mem b x → T.cls (w x) = j (S.cls x))
    (subblock : ∀ z, T.mem c z → ∃ d, T.top d = z ∧ ∀ y, T.mem d y → T.mem c y) :
    ∃ d, ∀ y, T.mem d y ↔ ∃ x, S.mem b x ∧ w x = y := by
  obtain ⟨d, hd, sub⟩ := subblock (w (S.top b)) (hw _ (S.topMem b))
  have topEq : T.cls (T.top d) = j (S.cls (S.top b)) :=
    (congrArg T.cls hd).trans (image _ (S.topMem b))
  refine ⟨d, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨p, hp⟩ := surj (T.cls y)
    have lower := (T.whole_ideal d (T.cls y)).mp ⟨y, hy, rfl⟩
    rw [topEq, ← hp] at lower
    obtain ⟨x, hx, ex⟩ := (S.whole_ideal b p).mpr ((order p _).mpr lower)
    refine ⟨x, hx, T.faithful (hw x hx) (sub y hy) ?_⟩
    rw [image x hx, ex, hp]
  · rintro ⟨x, hx, rfl⟩
    have lower := (S.whole_ideal b (S.cls x)).mp ⟨x, hx, rfl⟩
    have lower' := (order _ _).mp lower
    rw [← topEq, ← image x hx] at lower'
    obtain ⟨z, hz, ez⟩ := (T.whole_ideal d _).mpr lower'
    exact (T.faithful (sub z hz) (hw x hx) ez) ▸ hz

end System

end Audit.Ideals

#print axioms Audit.Ideals.System.faithful
#print axioms Audit.Ideals.System.whole_ideal
#print axioms Audit.Ideals.System.cut_block
