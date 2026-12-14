/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeInitialNumeric
import Transfer.TreeFresh

/-!
# Realization and genericity on countable names

The ambient tree has all finite lists as potential nodes. The given
infinite path uses only zero labels, leaving infinitely many unused
children at every node. A disjoint copy of the natural numbers is
reserved in the fibre names. This supplies the freshness condition also
when the initial diagram itself is infinite.
-/

namespace Transfer.Tree
open Concrete FO Realization Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

universe u
variable {U V I A : Type} {K : ℕ → Type u} {F : Frame U I} {N : ℕ → ℕ}
  {J : ℕ → Diagrams V K}

def listFrame (t : ℕ → I) : Frame (List ℕ) I where
  level := List.length
  parent := List.tail
  step v h := by cases v <;> simp_all
  t := t

def zeroPath (n : ℕ) := List.replicate (n+1) (0 : ℕ)

theorem zero_level (t : ℕ → I) (n) : (listFrame t).level (zeroPath n) = n+1 :=
  by simp [listFrame,zeroPath]

theorem zero_parent (t : ℕ → I) (n) : (listFrame t).parent (zeroPath (n+1)) = zeroPath n := by
  simp [listFrame,zeroPath,List.replicate_succ]

def oldNames (A : Type) : A ↪ (A ⊕ ℕ) := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩

private theorem outside {B : Type} (f : ℕ → B) (hf : Function.Injective f)
    (W : Set B) (hw : W.Finite) : ∃ n, f n ∉ W := by
  have finite : (f ⁻¹' W).Finite := hw.preimage hf.injOn
  let b := finite.toFinset.sup id
  refine ⟨b+1,?_⟩
  intro h
  have k : b+1 ≤ b := Finset.le_sup (f := id) (finite.mem_toFinset.mpr h)
  exact Nat.not_succ_le_self b k

variable [SemilatticeSup A] [Nonempty A] {D : Ideals A} {L : Lists D.parts}
  {p : Realization.Path L}

namespace Copy

variable {t : ℕ → I}
  (Z : Copy (listFrame t) K (A ⊕ ℕ) p)

theorem outside_node (hz : Z.path = zeroPath) (v : List ℕ) (n : ℕ) :
    ¬Z.board.node ((n+1)::v) := by
  rintro (e|h)
  · rw [hz] at e
    change (n+1)::v = [] at e
    contradiction
  · unfold onPath at h
    rw [hz,zeroPath,List.replicate_succ] at h
    exact Nat.succ_ne_zero n (List.cons.inj h).1

variable [LinearOrder I]

theorem room (hz : Z.path = zeroPath) (hi : Z.i = oldNames A)
    {J : ℕ → Diagrams (A ⊕ ℕ) K} (T : Numeric (listFrame t) N J Z.board)
    (inc : StrictMono (listFrame t).t) :
    Room (Z.config T inc) where
  child v W hw := by
    obtain ⟨n,hn⟩ := outside (fun n => Sum.inl ((n+1)::v))
      (fun _ _ e => Nat.succ.inj (List.cons.inj (Sum.inl.inj e)).1) W hw
    exact ⟨(n+1)::v,rfl,rfl,Z.outside_node hz v n,hn⟩
  point v W hw := by
    obtain ⟨n,hn⟩ := outside (fun n => Sum.inr (v,Sum.inr n))
      (fun _ _ e => Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj e))) W hw
    refine ⟨.inr n,?_,hn⟩
    rintro ⟨_,a,e⟩
    rw [hi] at e
    change Sum.inl a = (Sum.inr n : A ⊕ ℕ) at e
    contradiction

/-- Given the finite list identifications and the registry for individual
finite diagrams, the ordinary cofinal branch is realized in a generic
union. Every coordinatization satisfying the local rules satisfies the
entire extension scheme. -/
theorem countable_union [Countable A] [Countable I]
    {J : ℕ → Diagrams (A ⊕ ℕ) K} (M : Menu)
    (B : Registry (listFrame t) N J Z.test) (tables : B.Tables M)
    (profile : Z.Profile N J) (hz : Z.path = zeroPath) (hi : Z.i = oldNames A)
    (inc : StrictMono t) (cof : ∀ b, ∃ n, ¬ t n ≤ b) :
    ∃ (Y : Configuration (listFrame t) N J Z.test) (P : Branch (listFrame t) Y.board Y.d),
      Y.Generic (B.job M) ∧ P.path = Z.path ∧ P.test = Z.test ∧
      (∀ S, B.Reading M Y S → signature.Typed S → M.LocalTheory S → sat S M.theory) ∧
      ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
        ∀ m (x : Fin (m+1) → A),
          ∃ (n : ℕ) (C : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
            (∀ j, P.data.system.mem C (y j) ∧ P.time (y j).val = n ∧
              P.data.system.cls (y j) = g (x j)) ∧
            Y.board.code (P.path n) m (fun j => P.name (y j).val) = Z.code m (Z.i ∘ x) := by
  obtain ⟨T⟩ := profile.numerical
  have supply := B.supply M (B.available M tables (Z.room hz hi T inc))
  obtain ⟨Y,P,_,generic,pe,te,h⟩ := Z.generic_realization T inc (B.job M) cof supply
  exact ⟨Y,P,generic,pe,te,fun _ r ty loc => r.models ty loc generic,h⟩

end Copy
end
end Transfer.Tree

#print axioms Transfer.Tree.Copy.room
#print axioms Transfer.Tree.Copy.countable_union

