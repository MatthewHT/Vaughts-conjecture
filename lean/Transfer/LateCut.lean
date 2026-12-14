/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
A check of the nonempty late cut in Lemma 5.3.

Both quotients are written as Q, using the proposed isomorphism to align them.
R consists of surviving occurrences (not classes). The value carry n r for n
before the birth of r can be set arbitrarily. Stable blocks are nonempty.
The input about the quotient is that whenever a stable block contains a
representative of t, it contains the whole principal ideal below t, and
restriction to that ideal is a block. This fact is established separately
in the mathematical argument. The proof here only chooses a representative
of the desired top. It proves simultaneous eventual inclusion of any finite
old tail, and a class-preserving bijective correspondence of the two cuts.
It does not formalize the finite extension scheme or the full back-and-forth.
-/
namespace Audit.LateCut

def push {R : Type} (f : R → R) (B : R → Prop) : R → Prop :=
  fun r => ∃ x, B x ∧ f x = r

structure Path (Q R : Type) (below : Q → Q → Prop) where
  read : R → Q
  carry : Nat → R → R
  stable : Nat → (R → Prop) → Prop
  -- Every class occurs in some block that continues forever.
  covered : ∀ t, ∃ i B x, stable i B ∧ B x ∧ read x = t
  -- Whole-ideal property and the block restriction rule.
  lower : ∀ {i B x}, stable i B → B x → ∀ q, below q (read x) → ∃ y, B y ∧ read y = q
  restrict : ∀ {i B x}, stable i B → B x →
    stable i (fun y => B y ∧ below (read y) (read x))
  -- Forward transport on continuing blocks.
  propagate : ∀ {i B}, stable i B → ∀ m, i ≤ m → stable m (push (carry m) B)
  preserve : ∀ {i B x}, stable i B → B x → ∀ m, i ≤ m → read (carry m x) = read x
  separate : ∀ {i B x y}, stable i B → B x → B y → read x = read y → x = y
  merge : ∀ x y, read x = read y → ∃ k, ∀ m, k ≤ m → carry m x = carry m y

variable {Q R S : Type} {below : Q → Q → Prop}

def exactRange (p : Path Q R below) (B : R → Prop) (t : Q) : Prop :=
  ∀ q, (∃ y, B y ∧ p.read y = q) ↔ below q t

theorem oneTop (p : Path Q R below) (t : Q) :
    ∃ i B, p.stable i B ∧ exactRange p B t := by
  obtain ⟨i, B, x, hb, hx, rfl⟩ := p.covered t
  refine ⟨i, _, p.restrict hb hx, ?_⟩
  intro q
  constructor
  · rintro ⟨y, ⟨_, hy⟩, rfl⟩
    exact hy
  · intro h
    obtain ⟨y, hy, ey⟩ := p.lower hb hx q h
    exact ⟨y, ⟨hy, ey.symm ▸ h⟩, ey⟩

theorem pushRange (p : Path Q R below) {i B t}
    (hb : p.stable i B) (he : exactRange p B t) (m : Nat) (hm : i ≤ m) :
    exactRange p (push (p.carry m) B) t := by
  intro q
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact (he q).mp ⟨x, hx, (p.preserve hb hx m hm).symm.trans e⟩
  · intro h
    obtain ⟨x, hx, e⟩ := (he q).mpr h
    exact ⟨_, ⟨x, hx, rfl⟩, (p.preserve hb hx m hm).trans e⟩

theorem collect (p : Path Q R below) {B t} (he : exactRange p B t)
    (old : List R) (h : ∀ x ∈ old, below (p.read x) t) :
    ∃ k, ∀ m, k ≤ m → ∀ x ∈ old, push (p.carry m) B (p.carry m x) := by
  induction old with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    obtain ⟨y, hy, ey⟩ := (he (p.read x)).mpr (h x (by simp))
    obtain ⟨l, hl⟩ := p.merge y x ey
    refine ⟨max k l, ?_⟩
    intro m hm z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, hy, hl m (by omega)⟩
    · exact hk m (by omega) z hz

def corresponds (s : Path Q S below) (p : Path Q R below)
    (A : S → Prop) (B : R → Prop) : Prop :=
  (∀ x, A x → ∃ y, B y ∧ s.read x = p.read y ∧
      ∀ z, B z → s.read x = p.read z → z = y) ∧
  (∀ y, B y → ∃ x, A x ∧ s.read x = p.read y ∧
      ∀ w, A w → s.read w = p.read y → w = x)

theorem cut (s : Path Q S below) (p : Path Q R below)
    {i : Nat} {A : S → Prop} {t : Q} (ha : s.stable i A)
    (hs : exactRange s A t) (old : List R) (ho : ∀ x ∈ old, below (p.read x) t)
    (floor : Nat) :
    ∃ k B, floor ≤ k ∧ ∀ m, k ≤ m →
      s.stable m (push (s.carry m) A) ∧ p.stable m (push (p.carry m) B) ∧
      (∀ x ∈ old, push (p.carry m) B (p.carry m x)) ∧
      corresponds s p (push (s.carry m) A) (push (p.carry m) B) := by
  obtain ⟨j, B, hb, hp⟩ := oneTop p t
  obtain ⟨l, hl⟩ := collect p hp old ho
  refine ⟨max (max i j) (max floor l), B, by omega, ?_⟩
  intro m hm
  have sm := s.propagate ha m (by omega)
  have pm := p.propagate hb m (by omega)
  have es := pushRange s ha hs m (by omega)
  have ep := pushRange p hb hp m (by omega)
  refine ⟨sm, pm, hl m (by omega), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, ey⟩ := (ep _).mpr ((es _).mp ⟨x, hx, rfl⟩)
    exact ⟨y, hy, ey.symm, fun z hz e => p.separate pm hz hy (e.symm.trans ey.symm)⟩
  · intro y hy
    obtain ⟨x, hx, ex⟩ := (es _).mpr ((ep _).mp ⟨y, hy, rfl⟩)
    exact ⟨x, hx, ex, fun w hw e => s.separate sm hw hx (e.trans ex.symm)⟩

#print axioms cut
end Audit.LateCut

