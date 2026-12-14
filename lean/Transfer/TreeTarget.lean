/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeConcrete
import Transfer.TreeReflect

/-!
# Recovering a named fragment of a coordinatized model

The inverse of the coordinate map is needed on every representative
in the ambient column. This is what permits recovery of the negative
image tests and the ambient strong closure tests.
-/

namespace Transfer.Tree.Relabel
open Concrete Concrete.Menu FO Predimension Predimension.Amalgam Configuration
open Normal (Formula Codes)
open DiagramTypes
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {U V I : Type} [LinearOrder I] (F : Frame U I) (base : TupleCode V Colour)

theorem records_scene {M : Model} (a : C.menu.Scene M) (u f g) :
    (uniform C F base).tables M u f g = raw F a u f g base := by
  change records C F base M u f g = _
  rw [records,dite_eq_left a]

variable {Y : Space C F (V := V)} {M : Model}
  (d : (uniform C F base).Coordinates Y M)

theorem decode_column (ty : signature.Typed M)
    {v} (hv : Y.board.node v) {b} (h : Owned M (F.level v-1) (d.number (.inl v)) b) :
    ∃ p, dec d.slot b = some p ∧ enc d.number v p = b := by
  have mem := ty.support (n := 2) ⟨.owner (F.level v-1),rfl⟩ ![b,d.number (.inl v)] h 0
  obtain ⟨kind,_,num⟩ := d.point (F.level v-1) b mem
  have eq := d.owner _ _ _ h
  rw [d.inverse (.inl v) hv] at eq
  cases he : d.slot b with
  | inl w =>
    rw [he] at kind
    contradiction
  | inr r =>
    rcases r with ⟨w,p⟩
    rw [he] at eq num
    have e : w = v := Sum.inl.inj eq
    subst w
    exact ⟨p,by rw [dec,he],num⟩

def target (ty : signature.Typed M) (loc : C.menu.LocalTheory M)
    {D : Description} {t} (ht : D.Parameters M t)
    {y : D.Slots → Name U V} (s : Sample F C.menu D (d.value ∘ t) y)
    (sub : ∀ w, (realize C F base s).uses w → Y.uses w)
    (eq : ((uniform C F base).tables M d.value d.slot d.number).Agrees (realize C F base s)) :
    Target s base := by
  rw [records_scene C F base (loc.scene ty)] at eq
  have tr := d.tree ty loc.1 s.placed (fun i => sub _ ((uses C F base s _).mpr ⟨i,rfl⟩))
  exact ⟨M,loc.scene ty,t,d.value,d.slot,d.number,tr,ht,fun _ => rfl,d.injective,
    fun v hv _ h => decode_column C F base d ty (sub (.inl v) hv) h,
    eq.count,eq.closure,eq.block,eq.code,eq.edge,eq.deadline⟩

end
end Transfer.Tree.Relabel

#print axioms Transfer.Tree.Relabel.target

