/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreePresentation
import Transfer.TreeLayout

/-!
# Reading a numbered tree in the extension scheme

The order coordinates of a finite copy are obtained by reading its
value parameters in the numbered model. The diagrams at all occupied
names are compared by agreement of the pulled-back tables.
-/

namespace Transfer.Tree.Presentable.Encoding
open Concrete Concrete.Menu FO Relabel Predimension.Amalgam
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I] {t : ℕ → I} {L : Menu}
  {Y : Configuration (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}
  {M : Concrete.Model} (e : Encoding Y M)
  {B : Registry (listFrame t) L.scale (L.treeDiagrams V) Prod.snd}

theorem parameters {D : Description} {z : Fin D.p → ℕ} (h : D.Parameters M z) :
    OrderedAt (listFrame t) D (e.value ∘ z) := by
  refine ⟨fun i j he => h.1 (e.injective _ _ (h.2.1 i) (h.2.1 j) he),?_,?_⟩
  · intro i j
    rw [Function.comp_apply,Function.comp_apply,← e.lt,
      e.val_onto _ (h.2.1 i),e.val_onto _ (h.2.1 j)]
    exact h.2.2.1 i j
  · intro n
    rw [Function.comp_apply,(e.cut _ _).mp (h.2.2.2 n),e.val_inv]
    rfl

include e in
theorem localTheory (s : L.Scene M) : L.LocalTheory M :=
  ⟨e.sk,e.row,fun n => ⟨s.blocks n,s.times n,s.transport n⟩⟩

def coordinates (c : B.Uniform L)
    (order : ∀ D z, OrderedAt (listFrame t) D z → B.order D z)
    (agrees : (c.tables M e.value e.slot e.number).Agrees Y) :
    c.Coordinates Y M where
  value := e.value
  slot := e.slot
  number := e.number
  order _ _ h := order _ _ (e.parameters h)
  node := e.node
  point := e.point
  parent := e.parent
  owner := e.owner
  vertex := e.vertex
  representative := e.representative
  injective := e.injective
  inverse := e.inverse
  agrees := agrees

theorem satisfies (s : L.Scene M) (c : B.Uniform L)
    (order : ∀ D z, OrderedAt (listFrame t) D z → B.order D z)
    (agrees : (c.tables M e.value e.slot e.number).Agrees Y)
    (reflect : c.Reflects) (generic : Y.Generic (B.job L)) :
    sat M L.theory :=
  (e.coordinates c order agrees).satisfies e.typed (e.localTheory s) reflect generic

end
end Transfer.Tree.Presentable.Encoding

#print axioms Transfer.Tree.Presentable.Encoding.parameters
#print axioms Transfer.Tree.Presentable.Encoding.satisfies
