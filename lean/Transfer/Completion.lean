/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Prefix

/-! Passing from the first-order schemes to the full theory of any one model. -/

open FirstOrder FirstOrder.Language VaughtChallenge
namespace Transfer

variable {L : Language.{0,0}} {T U : L.Theory}

/-- Changing axioms without changing the models on ℕ preserves the quotient
and the perfect-set condition. This uses equality of the actual tables. -/
theorem change_axioms (h : ∀ N : L.Structure ℕ,
    @Theory.Model L ℕ N T ↔ @Theory.Model L ℕ N U)
    (hu : Uncountable (IsoClasses T)) (hp : ¬ HasPerfectSet T) :
    Uncountable (IsoClasses U) ∧ ¬ HasPerfectSet U := by
  let up : NatModel T → NatModel U := fun M => ⟨M.val, (h M.val).mp M.property⟩
  let down : NatModel U → NatModel T := fun M => ⟨M.val, (h M.val).mpr M.property⟩
  constructor
  · let f : IsoClasses T → IsoClasses U :=
      fun q => Quotient.mk (isoSetoid U) (up q.out)
    have hf : Function.Injective f := by
      intro a b hab
      have he : Isomorphic (up a.out) (up b.out) :=
        @Quotient.exact _ (isoSetoid U) _ _ hab
      exact a.out_eq.symm.trans ((@Quotient.sound _ (isoSetoid T) a.out b.out he).trans b.out_eq)
    exact hf.uncountable
  · rintro ⟨P, hne, hperf, hanti⟩
    apply hp
    refine ⟨down '' P, hne.image down, ?_, ?_⟩
    · rw [Set.image_image]
      exact hperf
    · rintro _ ⟨M,hM,rfl⟩ _ ⟨N,hN,rfl⟩ hne'
      exact hanti hM hN (fun he => hne' (congrArg down he))

def CompleteCounterexample : Prop :=
  ∃ L : Language.{0,0}, Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
    let U := @Language.completeTheory L ℕ A
    Uncountable (IsoClasses U) ∧ ¬ HasPerfectSet U

theorem CompleteCounterexample.counterexample (h : CompleteCounterexample) :
    VaughtChallenge.Counterexample := by
  obtain ⟨L,hL,A,hA⟩ := h
  exact ⟨L,hL,@Language.completeTheory L ℕ A,hA⟩

theorem CompleteCounterexample.refutes (h : CompleteCounterexample) :
    ¬ VaughtChallenge.CompleteStatement := by
  obtain ⟨L,hL,A,hu,hp⟩ := h
  intro hc
  exact (hc L A).elim (not_countable_iff.mpr hu) hp

theorem completion [hL : Countable L.Symbols] {level : L.Symbols → ℕ}
    (hmatch : ∀ M N : NatModel T, ∀ k, ∃ e, Match level k M.val N.val e)
    (hu : Uncountable (IsoClasses T)) (hp : ¬ HasPerfectSet T) :
    CompleteCounterexample := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (IsoClasses T))
  let A := q.out
  exact ⟨L,hL,A.val,change_axioms (fun N => (complete_models A (hmatch A) N).symm) hu hp⟩

end Transfer
