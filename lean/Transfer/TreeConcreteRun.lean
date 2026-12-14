/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeNormalRun
import Transfer.TreeEncoding
import Transfer.TreeConcrete

/-!
# Realizing a chart in an actual generic tree

The registry now consists of all finite relabelled samples. Its
background table is the tuple table of the initial copy. The generic
tree retains that table on tuples which have not yet entered a block.
-/

namespace Transfer.Tree.Presentable.Encoding

open Concrete Concrete.Menu FO Relabel Predimension.Amalgam DiagramTypes
open Normal (Formula Codes)
open _root_.Transfer.Tree
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} {C : Coding c}
  {V I : Type} [LinearOrder I] {t : ℕ → I}
  {Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams V) Prod.snd}
  {M : Concrete.Model} (e : Encoding Y M) {base : TupleCode V Colour}

def concrete (s : C.menu.Scene M)
    (h : (raw (listFrame t) s e.value e.slot e.number base).Agrees Y) :
    (uniform C (listFrame t) base).Coordinates Y M := by
  refine e.coordinates (uniform C (listFrame t) base) (fun _ _ h => h) ?_
  change (records C (listFrame t) base M e.value e.slot e.number).Agrees Y
  rw [records,dite_eq_left s]
  exact h

theorem models (s : C.menu.Scene M)
    (h : (raw (listFrame t) s e.value e.slot e.number base).Agrees Y)
    (reflect : (uniform C (listFrame t) base).Reflects)
    (generic : Y.Generic ((Relabel.registry C (listFrame t) base).job C.menu)) :
    sat M C.menu.theory :=
  (e.concrete s h).satisfies e.typed (e.localTheory s) reflect generic

end
end Transfer.Tree.Presentable.Encoding

namespace Transfer.DiagramTypes.Coding

open _root_.Transfer.Tree Concrete Concrete.Menu Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {A : Type} [SemilatticeSup A] [Nonempty A] {X : Chart A ℕ} {x : models σ}
  {hx : Valid (expand σ (read x.val)) c X}
  (p : Realization.Path (C.K.lists X hx))

abbrev placedRegistry := Relabel.registry C frame (C.startCopy p).code

theorem concrete_union [Countable A] :
    ∃ (Y : Configuration frame C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) Prod.snd)
      (P : Branch frame Y.board Y.d),
      Y.Generic ((C.placedRegistry p).job C.menu) ∧ P.path = zeroPath ∧ P.test = Prod.snd ∧
      Presentable Y ∧ Default Y (C.startCopy p).code ∧
      (∃ G, Direct G P ∧ G.stages 0 = (C.startCopy p).board ∧ G.path = zeroPath) := by
  obtain ⟨Y,P,h,e,w,a,d,g,_⟩ := C.normalized_union p (C.placedRegistry p)
    (Relabel.tables C frame (C.startCopy p).code)
    (Relabel.responses C frame (C.startCopy p).code)
  exact ⟨Y,P,h,e,w,a,d,g⟩

end
end Transfer.DiagramTypes.Coding

#print axioms Transfer.Tree.Presentable.Encoding.models
#print axioms Transfer.DiagramTypes.Coding.concrete_union
