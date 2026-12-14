/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathTransfer
import Transfer.PathMatch
import Transfer.PathExtend
import Transfer.RowPresentationPath
import Transfer.ModelBorelBranch

/-!
# Bounded extension and path lifting over isomorphic orders

Only the two orders and a choice of their isomorphism supply
coordinates for deadlines. Source values are mapped into the
target order. Target values retain their original codes.
-/
namespace Transfer.Concrete
open FO PathLifting
noncomputable section

variable {M N : Model} {K : Menu} {l r : ℕ → ℕ}

def Scale.initial (e : Scale M N (fun _ => True)) (m : ℕ) :
    Scale M N (fun n => n ≤ m+1) where
  f := e.f
  g := e.g
  dom := e.dom
  ran := e.ran
  left := e.left
  right := e.right
  order := e.order
  cuts _ a b := e.cuts trivial a b

namespace Spine

variable {P : Spine K M} {Q : Spine K N}

theorem extension (hn : sat N K.theory) (e : Scale M N (fun _ => True))
    (inj : ∀ x y, mem N .value x → mem N .value y → r x = r y → x = y)
    (coh : ∀ t, mem M .value t → r (e.f t) = l t) : P.Extension Q l r := by
  intro m g c F cut inc
  obtain ⟨T,dom,all⟩ := c.at_cut hn cut inc (e.initial m) inj coh
  have p : Carries P Q T m := fun i hi => all _ _ (Or.inl ⟨i,hi,rfl,rfl⟩)
  refine ⟨selectedPairs P Q T,p.compatible coh,?_,p.source cut dom⟩
  intro i hi x y xy
  exact ⟨(c.times hi xy).1,(c.times hi xy).2,all _ _ (Or.inr ⟨i,hi,x,y,xy,rfl,rfl⟩)⟩

variable {I J X Y Z : Type} [Preorder I] [Preorder J]
  {D : Joint.Data I X} {E : Joint.Data J Y} {le : Z → Z → Prop}
  {canon : ∀ _n k : ℕ, (Fin k → Z) → Facts}
  {A : Decorated D P.U le canon} {B : Decorated E Q.U le canon}

theorem transport (hm : sat M K.theory) (hn : sat N K.theory)
    (e : Scale M N (fun _ => True)) (p : Uses P e.f A) (q : Uses Q id B) :
    Nonempty (TransportIso P Q e.f id) := by
  apply p.lift q
  · exact extension hn e (fun _ _ _ _ h => h) (fun _ _ => rfl)
  · apply extension hm (e.symm P.ty)
    · intro x y hx hy eq
      exact (e.left hx).symm.trans ((congrArg e.g eq).trans (e.left hy))
    · exact fun _ ht => e.right ht

end Spine

namespace Readout
open VaughtChallenge

theorem zero_kind (A : Input K.theory) : (K.sortedBase A.val).kind = 0 := by
  let B := K.sortedBase A.val
  apply (Orders.cofinal_iff B.inc).mp
  intro x
  obtain ⟨n,h⟩ := cofinal A (K.parts A.val).1 (K.parts A.val).2.1 x
  exact ⟨n,lt_of_not_ge h⟩

theorem scale (A B : Input K.theory) :
    Nonempty (Scale A.val.val B.val.val (fun _ => True)) := by
  obtain ⟨o,ho⟩ := (Orders.classify (K.sortedBase A.val).inc
    (K.sortedBase B.val).inc).mpr ((zero_kind A).trans (zero_kind B).symm)
  exact ⟨Menu.mapScale (K := K) (M := A.val) (N := B.val) o (fun i _ => ho i)⟩

end Readout
end
end Transfer.Concrete
#print axioms Transfer.Concrete.Spine.transport
#print axioms Transfer.Concrete.Readout.scale

