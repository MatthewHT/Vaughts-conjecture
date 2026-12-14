/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeProfile
import Transfer.TreeRecords
import Transfer.Orders
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable

/-!
# A cofinal branch over the rational order

Use the natural numbers inside the rational order for the thresholds.
The original representatives have left summand names. The right summand
is available for fresh representatives and nonzero children of the
finite-list tree are available for fresh nodes. We retain the run and its
stage-zero copy as well as the generic union.
-/

namespace Transfer.DiagramTypes.Coding

open _root_.Transfer.Tree Concrete Concrete.Menu Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section

def thresholds (n : ℕ) : ℚ := n

theorem thresholds_inc : StrictMono thresholds := by
  intro n m h
  exact Nat.cast_lt.mpr h

theorem thresholds_cofinal (b : ℚ) : ∃ n, ¬thresholds n ≤ b := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact ⟨n,not_le.mpr hn⟩

theorem thresholds_kind : Orders.kind thresholds = 0 :=
  (Orders.cofinal_iff thresholds_inc).mp fun b =>
    (thresholds_cofinal b).imp fun _ h => lt_of_not_ge h

abbrev frame := listFrame thresholds

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {A : Type} [SemilatticeSup A] [Nonempty A] {X : Chart A ℕ} {x : models σ}
  {hx : Valid (expand σ (read x.val)) c X}
  (p : Realization.Path (C.K.lists X hx))

abbrev registry (A : Type) :=
  Registry frame C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) Prod.snd

abbrev startCopy := C.zeroCopy p thresholds

def startNumeric : Numeric frame C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ))
    (C.startCopy p).board := (C.zeroProfile p thresholds).numerical.some

def initial := (C.startCopy p).config (C.startNumeric p) thresholds_inc

def initialSpine : Run.Spine (C.initial p) :=
  (C.startCopy p).spine (C.startNumeric p) thresholds_inc

theorem room : Room (C.initial p) :=
  (C.startCopy p).room rfl rfl (C.startNumeric p) thresholds_inc

variable (B : C.registry A)

theorem available (tables : B.Tables C.menu) : B.Available C.menu (C.initial p) :=
  B.available C.menu tables (C.room p)

theorem run [Countable A] (tables : B.Tables C.menu) :
    Nonempty (Run (B.job C.menu) (C.initial p)) :=
  Run.build (B.job C.menu) (fun b => exists_gt b)
    (B.supply C.menu (C.available p B tables))

theorem run_limit [Countable A] (tables : B.Tables C.menu) :
    ∃ R : Run (B.job C.menu) (C.initial p), Nonempty (R.Limit (C.initialSpine p)) := by
  obtain ⟨R⟩ := C.run p B tables
  exact ⟨R,R.limit _⟩

theorem run_generic [Countable A] (tables : B.Tables C.menu) :
    ∃ (R : Run (B.job C.menu) (C.initial p)) (Y : R.Limit (C.initialSpine p)),
      (C.initial p).Sub Y.result ∧ Y.result.Generic (B.job C.menu) ∧
      (R.chain (C.initialSpine p)).stages 0 = (C.startCopy p).board ∧
      (R.chain (C.initialSpine p)).path = zeroPath := by
  obtain ⟨R,⟨Y⟩⟩ := C.run_limit p B tables
  exact ⟨R,Y,Y.initial,Y.generic,congrArg Configuration.board R.starts,rfl⟩

end
end Transfer.DiagramTypes.Coding

#print axioms Transfer.DiagramTypes.Coding.thresholds_kind
#print axioms Transfer.DiagramTypes.Coding.run_generic

