/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationMap

/-!
# Coherent base maps carrying a distinguished path

This version starts with a scale on natural numbers and a bijection of
the visible names. In particular it can be applied to a back-and-forth
that fixes a path throughout, independently of finite homogeneity.
-/

namespace Transfer.Concrete.Menu

open VaughtChallenge Skeleton Rows

noncomputable section

variable {K : Menu} {M N : NatModel K.theory} {w : ℕ → Prop}
  (e : Scale M.val N.val w)

def orderOfScale : (K.sortedBase M).I ≃o (K.sortedBase N).I := by
  let f : (K.sortedBase M).I ≃ (K.sortedBase N).I :=
    { toFun := fun x => (⟨e.f (Value.val x),e.dom (Value.property x)⟩ : Value N.val)
      invFun := fun y => (⟨e.g (Value.val y),e.ran (Value.property y)⟩ : Value M.val)
      left_inv := fun x => value_injective (e.left (Value.property x))
      right_inv := fun y => value_injective (e.right (Value.property y)) }
  have pres (x y : (K.sortedBase M).I) : x < y ↔ f x < f y :=
    e.order (Value.property x) (Value.property y)
  exact ⟨f,fun {x y} => by rw [← not_lt,← not_lt,pres]⟩

variable {f : Ground M.val w ≃ Ground N.val w} (coh : Match.Coherent K e f) (all : ∀ i, w i)

def isoOfCoherent : (K.sortedBase M).Iso (K.sortedBase N) where
  order := orderOfScale (M := M) (N := N) e
  constants n := value_injective (e.cuts (all (n+1))
    ((cut_iff (K.parts M).1 (K.parts M).2.1 n _).mpr rfl)
    ((cut_iff (K.parts N).1 (K.parts N).2.1 n _).mpr rfl))
  labels n := coh.nodes (K.parts M).1 (K.parts N).1 n (all n)
  comm n := coh.parent_map (K.parts M).1 (K.parts N).1
    (localModel M).rules (localModel N).rules n (all n) (all (n+1))

theorem lifts_coherent :
    (K.presented M).reps.Lifts (K.presented N).reps (isoOfCoherent (M := M) (N := N) e coh all) := by
  refine ⟨fun n => coh.reps (K.parts M).1 (K.parts N).1 n (all _),fun m => ?_⟩
  have d (n k) (v : Fin (k+1) → RepNames M.val n) :=
    coh.data_map (K.parts M).1 (K.parts N).1 (localModel M).rules (localModel N).rules
      n (all _) k v
  exact ⟨fun n _ => coh.owner_map (K.parts M).1 (K.parts N).1
      (localModel M).rules (localModel N).rules n (all _),
    fun n _ k r v => (d n k v).1 r,
    fun n _ k b v => (d n k v).2.1 b,
    fun n _ k v t => (d n k v).2.2 (Value.val t) (Value.property t),
    fun n _ => coh.edge_map (K.parts M).1 (K.parts N).1 n (all _) (all _)⟩

variable (K) {U V : Readout.Input K.theory}

/-- It suffices to map the natural-number names of the path. No
identification of a chosen representative of a ball is required. -/
theorem match_of_coherent {w : ℕ → Prop} (hw : ∀ i, w i)
    (e : Scale U.val.val V.val.val w)
    {g : Ground U.val.val w ≃ Ground V.val.val w}
    (h : Match.Coherent K e g)
    (carry : ∀ n (x : Ground U.val.val w), x.val = Readout.row.path U n →
      (g x).val = Readout.row.path V n) :
    K.semantic.matchPath U V := by
  refine ⟨_,lifts_coherent (M := U.val) (N := V.val) e h hw,?_⟩
  intro n
  let u : Level U.val.val n :=
    (K.presented U.val).row.path ((K.semantic.good_iff U.val).mp U.property) n
  let x := Match.Coherent.asNode (hw n) u
  have hx : x.val = Readout.row.path U n := (K.semantic.path_eq U n).symm
  exact Subtype.ext ((carry n x hx).trans (K.semantic.path_eq V n))

theorem equivalent_of_coherent {w : ℕ → Prop} (hw : ∀ i, w i)
    (e : Scale U.val.val V.val.val w)
    {g : Ground U.val.val w ≃ Ground V.val.val w}
    (h : Match.Coherent K e g)
    (carry : ∀ n (x : Ground U.val.val w), x.val = Readout.row.path U n →
      (g x).val = Readout.row.path V n) :
    signature.Equivalent U.val.val V.val.val :=
  (K.semantic.match_iff U V).mp (K.match_of_coherent (U := U) (V := V) hw e h carry)

end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.match_of_coherent
#print axioms Transfer.Concrete.Menu.equivalent_of_coherent

