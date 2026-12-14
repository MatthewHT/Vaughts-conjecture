/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelLink
import Transfer.TreeConcrete
import Transfer.TreeNormalRun

/-!
# From a numbered generic union to realization of the original chart

All numbering and visibility conditions below are on the original
first-order presentation. The path quotient, the least representatives,
and the comparison of the label structures then follow from the chain.
-/

namespace Transfer.Concrete.Readout
open _root_.Transfer.Tree DiagramTypes Normal Normal.Admission Sorted.Signature
open Predimension.Amalgam
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)

/-- A model on natural numbers reading the distinguished path in the
same coordinates as the finite records. -/
def PresentsTree : Prop :=
  ∀ (base : TupleCode (ℕ ⊕ ℕ) Menu.Colour)
    (Y : Configuration Coding.frame C.menu.scale (C.menu.treeDiagrams (ℕ ⊕ ℕ)) Prod.snd),
    Presentable Y → Default Y base →
    Y.Generic ((Relabel.registry C Coding.frame base).job C.menu) →
    (∀ n, Y.board.node (zeroPath n)) →
    ∃ M : Input C.menu.theory, Clean M.val ∧
      ∃ e : Presentable.Encoding Y M.val.val,
        ∀ n, row.path M (n+1) = e.number (.inl (zeroPath n))

theorem retains_of_coordinates (h : PresentsTree C) : Retains C := by
  intro x X
  let _ := X.order
  obtain ⟨p⟩ := DiagramTypes.path C.K X
  let base := (C.startCopy (X := X.chart) (hx := X.valid) p).code
  let B := Relabel.registry C Coding.frame base
  obtain ⟨Y,S,g,pe,_,can,bg,⟨G,H,start,path⟩,_⟩ :=
    C.normalized_union (X := X.chart) (hx := X.valid) p B
      (Relabel.tables C Coding.frame base) (Relabel.responses C Coding.frame base)
  have nodes (n : ℕ) : Y.board.node (zeroPath n) := by
    rw [← pe]
    cases n with
    | zero =>
      rw [← S.parent 0]
      exact Y.valid.parent (S.edgeNode 0)
    | succ n => exact (S.edgeNode n).1
  obtain ⟨M,clean,e,atRow⟩ := h base Y can bg g nodes
  obtain ⟨A⟩ := (fibre C M _ rfl).linked e nodes atRow
  have link : Linked Y.board S.path (actualPath C M) := pe.symm ▸ A
  exact ⟨M,clean,link.retained H X p start path⟩

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.retains_of_coordinates

