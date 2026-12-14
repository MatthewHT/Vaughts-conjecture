/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteTree
import Transfer.PathSide

/-!
# Embedding the representatives over the distinguished path

The branch used to read the Borel invariant has a canonical injection
into the carrier of the bounded extension argument. This identifies the
partial branch map with the restriction of transport to the next
distinguished node, including at representatives with no successor.
-/

namespace Transfer.Concrete.Readout
open DiagramTypes Normal Finset VaughtChallenge PathLifting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c) (A : Input C.menu.theory)

def spine : Spine C.menu A.val.val := by
  have h := (C.menu.models_iff A.val.val).mp A.val.property
  exact { ty := h.1
          rules := h.2.1
          path := row.path A
          nodes := fun n => (node A n).property
          steps := fun n => (Skeleton.up_iff h.1 h.2.1.1 n (node A (n+1)) (node A n)).mpr
            (parent A h.1 h.2.1.1 h.2.1.2.1 n) }

theorem actualScene : C.menu.Scene A.val.val :=
  (spine C A).rules.scene (spine C A).ty

def actualBranch :
    let a := actualScene C A
    let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
    Tree.Branch a.frame a.ordered a.clock := by
  intro a _
  let typed := (spine C A).ty
  let localTheory := (spine C A).rules
  exact
    { valid := a.order_valid C.laws
      legal := a.order_legal
      test := id
      geom := C.geometry a
      path := fun n => ⟨n,node A (n+1)⟩
      edgeNode := fun _ => ⟨trivial,Nat.zero_lt_succ _⟩
      parent := fun n => congrArg (fun v : Skeleton.Level A.val.val (n+1) =>
        (⟨n,v⟩ : Menu.Scene.Vertex A.val.val))
          (parent A typed a.skeleton localTheory.2.1 (n+1))
      increasing := (Skeleton.base typed a.skeleton).inc
      cofinal := cofinal A typed a.skeleton }

abbrev Raw := {z : ℕ × ℕ // owner A.val.val z.1 z.2 ((spine C A).path (z.1 + 1))}

def put : (actualPath C A).X ↪ (spine C A).U where
  toFun x :=
    let z : Raw C A := x
    ⟨z.val.2, z.val.1, Or.inr ((spine C A).own z.property).1⟩
  inj' := by
    intro x y h
    let t : Raw C A := x
    let s : Raw C A := y
    have eq : t.val.2 = s.val.2 := congrArg Subtype.val h
    have he := t.property
    rw [eq] at he
    exact (show t = s from Subtype.ext (Prod.ext ((spine C A).unique he s.property).1 eq))

theorem put_owns (x : (actualPath C A).X) :
    owner A.val.val ((actualPath C A).D.level x) (put C A x).val
      ((spine C A).path ((actualPath C A).D.level x + 1)) :=
  (show Raw C A from x).property

theorem put_time (x : (actualPath C A).X) :
    (spine C A).time (put C A x) = (actualPath C A).D.level x :=
  (spine C A).rep_time ((spine C A).own (put_owns C A x)).1

theorem put_tag (x : (actualPath C A).X) :
    (actualPath C A).h.tag x = Nat.pair ((actualPath C A).D.level x) (put C A x).val :=
  rfl

theorem put_origin {n} {x : (spine C A).U}
    (e : owner A.val.val n x.val ((spine C A).path (n+1))) :
    ∃ a, put C A a = x ∧ (actualPath C A).D.level a = n :=
  ⟨(⟨(n,x.val),e⟩ : Raw C A),Subtype.ext rfl,rfl⟩

theorem put_rep (x : (actualPath C A).X) : ¬ (spine C A).child (put C A x) := by
  intro h
  exact nomatch (show SortId.node _ = .rep _ from
    (spine C A).ty.unique h ((spine C A).own (put_owns C A x)).1)

theorem put_noParent (x : (actualPath C A).X) : (spine C A).pred (put C A x) = none := by
  cases h : (spine C A).pred (put C A x) with
  | none => rfl
  | some y =>
    have p := ((spine C A).pred_iff _ _).mp h
    exact False.elim (put_rep C A x ((spine C A).ty.support (n := 2)
      ⟨.parent ((spine C A).time (put C A x)),rfl⟩ ![(put C A x).val,y.val] p 0))

theorem put_source (x y : (spine C A).U) (e : (spine C A).step none x = some y) :
    ∃ a, put C A a = x := by
  let P := spine C A
  obtain ⟨_,v,hv,p⟩ := P.edge_to ((P.step_iff _ _ _).mp e)
  have eq : v = P.path (P.time x + 1) := (P.tree _).2.1 _ _ _ p (P.steps _)
  rw [eq] at hv
  obtain ⟨a,ha,_⟩ := put_origin C A hv
  exact ⟨a,ha⟩

theorem put_edge (x y : (actualPath C A).X) :
    (actualPath C A).D.edge x = some y ↔
      (spine C A).step none (put C A x) = some (put C A y) := by
  let P := spine C A
  let a := actualScene C A
  let _ : LinearOrder (Skeleton.Value A.val.val) := Skeleton.ordering a.skeleton.1
  let B := actualBranch C A
  rw [P.step_iff, put_time]
  constructor
  · intro h
    exact a.move_iff.mp ((B.edge_iff (x := x) (y := y) rfl).mp h).2
  · intro h
    apply (B.edge_iff (x := x) (y := y) rfl).mpr
    exact ⟨(P.unique (put_owns C A y) (P.edge_to h).1).1, a.move_iff.mpr h⟩

theorem put_along (x : (actualPath C A).X) :
    (spine C A).step none (put C A x) = ((actualPath C A).D.edge x).map (put C A) := by
  cases h : (actualPath C A).D.edge x with
  | some y => exact (put_edge C A x y).mp h
  | none =>
    cases e : (spine C A).step none (put C A x) with
    | none => rfl
    | some y =>
      have own := ((spine C A).edge_to (((spine C A).step_iff _ _ _).mp e)).1
      obtain ⟨z,rfl,_⟩ := put_origin C A own
      cases h.symm.trans ((put_edge C A x z).mpr e)

end
end Transfer.Concrete.Readout
#print axioms Transfer.Concrete.Readout.put_source
#print axioms Transfer.Concrete.Readout.put_along
