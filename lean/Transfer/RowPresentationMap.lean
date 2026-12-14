/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationRemark
import Transfer.RowPresentationStart
import Transfer.RowPresentationMatch
import Transfer.BaseDescription

/-!
# Finite homogeneity and full extension on the actual models

Apply the back-and-forth above a fixed order isomorphism, starting
with the ancestors of the requested pair of nodes. This gives both
the finite homogeneity required to prove completeness and the
extension property required to count exceptional models.
-/

namespace Transfer.Concrete.Menu
open VaughtChallenge Skeleton Rows Sorted.Signature

noncomputable section

variable {K : Menu} {M N : NatModel K.theory} {w : ℕ → Prop}

theorem localModel (M : NatModel K.theory) : LocalModel K M.val :=
  ⟨(K.parts M).1,((K.models_iff M.val).mp M.property).2.1⟩

theorem covered (M : NatModel K.theory) (hw : Window w) : Covered K M.val w :=
  (localModel M).covered hw

variable (o : (K.sortedBase M).I ≃o (K.sortedBase N).I)
  (c : ∀ i, w (i+1) → o ((K.sortedBase M).t i) = (K.sortedBase N).t i)
  {f : Ground M.val w ≃ Ground N.val w} (h : Match.Coherent K (mapScale o c) f)

def basePrefix (m : ℕ) (wd : ∀ i, i ≤ m → w i) :
    Rows.Prefix (K.sortedBase M) (K.sortedBase N) m where
  order := o
  constants i hi := c i (wd _ hi)
  labels n hn := h.nodes (K.parts M).1 (K.parts N).1 n (wd n hn)
  comm n hn := h.parent_map (K.parts M).1 (K.parts N).1
    (localModel M).rules (localModel N).rules n (wd n (Nat.le_of_succ_le hn)) (wd (n+1) hn)

theorem baseInitial (m : ℕ) (wd : ∀ i, i ≤ m → w i) :
    (K.presented M).reps.Initial (K.presented N).reps (basePrefix o c h m wd)
      (fun n hn => h.reps (K.parts M).1 (K.parts N).1 n (wd (n+1) hn)) := by
  have d (n) (hn : n+1 ≤ m) (k) (v : Fin (k+1) → RepNames M.val n) :=
    h.data_map (K.parts M).1 (K.parts N).1 (localModel M).rules (localModel N).rules
      n (wd _ hn) k v
  constructor
  · exact fun n hn => h.owner_map (K.parts M).1 (K.parts N).1
      (localModel M).rules (localModel N).rules n (wd _ hn)
  · exact fun n hn k r v => (d n hn k v).1 r
  · exact fun n hn k b v => (d n hn k v).2.1 b
  · intro n hn k v t
    have j := (d n hn k v).2.2 (Value.val t) (Value.property t)
    change deadline M.val n _ (Value.val t) ↔
      deadline N.val n _ (moveValue o (Value.val t)) at j
    erw [move_val o t] at j
    exact j
  · exact fun n hn => h.edge_map (K.parts M).1 (K.parts N).1
      n (wd _ (Nat.le_of_succ_le hn)) (wd _ hn)

include c in
theorem finite_extension (hw : Window w) (m : ℕ) (wd : ∀ i, i ≤ m → w i)
    (x : (K.sortedBase M).X m) (y : (K.sortedBase N).X m) :
    ∃ e : Rows.Prefix (K.sortedBase M) (K.sortedBase N) m, ∃ g,
      (K.presented M).reps.Initial (K.presented N).reps e g ∧
        e.order = o ∧ e.labels m le_rfl x = y := by
  obtain ⟨T,pair⟩ := starter (mapScale o c) m wd x y
  obtain ⟨g,hit,coh⟩ := T.limit M.property N.property (covered M hw) (covered N hw)
  refine ⟨basePrefix o c coh m wd,_,baseInitial o c coh m wd,rfl,?_⟩
  let a := Match.Coherent.asNode (wd m le_rfl) (M := M.val) x
  let b := Match.Coherent.asNode (wd m le_rfl) (M := N.val) y
  exact Subtype.ext (congrArg (fun z : Ground N.val w => z.val) (hit a b (pair a b rfl rfl)))

theorem homogeneous (K : Menu) : K.Homogeneous := by
  intro M N m o constants x y
  let w := fun i => i ≤ m
  have hw : Window w := ⟨Nat.zero_le _,fun h l => h.trans l⟩
  exact finite_extension (w := w) o (fun i h => constants i h) hw m (fun _ => id) x y

theorem extension (K : Menu) : Rows.Presentation.Extends K.presented := by
  intro M N o constants
  let w := fun _ : ℕ => True
  have hw : Window w := ⟨trivial,fun _ _ => trivial⟩
  let cuts := fun i (_ : w (i+1)) => constants i
  obtain ⟨T,_⟩ := starter (mapScale (w := w) o cuts) 0 (fun _ _ => trivial)
    (K.sortedBase M).root (K.sortedBase N).root
  obtain ⟨g,_,coh⟩ := T.limit M.property N.property (covered M hw) (covered N hw)
  let e : (K.sortedBase M).Iso (K.sortedBase N) :=
    { order := o
      constants := constants
      labels := fun n => coh.nodes (K.parts M).1 (K.parts N).1 n trivial
      comm := fun n => coh.parent_map (K.parts M).1 (K.parts N).1
        (localModel M).rules (localModel N).rules n trivial trivial }
  refine ⟨e,⟨fun n => coh.reps (K.parts M).1 (K.parts N).1 n trivial,?_⟩,rfl⟩
  intro m
  exact baseInitial o cuts coh m (fun _ _ => trivial)

def semantic (K : Menu) : Readout.Interpretation K.theory :=
  K.interpretation K.extension

theorem all_segments (K : Menu) (M N : NatModel K.theory) (m : ℕ) :
    signature.Prefix M.val N.val m :=
  K.segments K.homogeneous M N m

/-- For each fixed menu, the theory of any one of its models has
exactly the countable presentations given by the first-order schemes. -/
theorem complete_models (K : Menu) (A : NatModel K.theory) (N : Model) :
    FO.sat N (@FirstOrder.Language.completeTheory L ℕ A.val) ↔ FO.sat N K.theory :=
  Transfer.complete_models A (level := signature.level)
    (fun M m => Sorted.Signature.match_of_prefix unbounded
      (K.parts A).1 (K.parts M).1 m (K.all_segments A M m)) N

end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.semantic
#print axioms Transfer.Concrete.Menu.complete_models

