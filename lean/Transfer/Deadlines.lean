/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Std

/-!
# Bounds for one-sided edges in Lemma 4.1

Fix a common parent. B owns a family E of child edges absent from C.
The old vertices have already been embedded into one ambient type U, with
common part B.points ∩ C.points. No cardinality hypothesis is made on E.

The hypotheses in EdgeRules are consequences of the old block, strong
closure and deadline rules. In particular we assume closure fixes the
empty set and stays inside every block containing its argument. We do
not assume that resolution is preserved by a restricted edge. We derive
the needed implication using the rule on images of whole blocks.

Deadlines are total functions for convenience. Only deadlines of finite
nonempty pending sets are used in comparisons involving source data.
The two main theorems concern bounds, not construction of the amalgam.
They leave the finite common-edge constraints to the descending induction
on common levels in the manuscript.
-/

namespace Audit.Deadlines

abbrev Part (U : Type) := U → Prop

variable {U V I E : Type}

def sub (S T : Part U) : Prop := ∀ x, S x → T x
def proper (S T : Part U) : Prop := sub S T ∧ ∃ x, T x ∧ ¬ S x
def cut (T A : Part U) : Part U := fun x => T x ∧ A x
def fin (T : Part U) : Prop := ∃ xs : List U, ∀ x, T x → x ∈ xs
def inhabitedPart (T : Part U) : Prop := ∃ x, T x

theorem fin_cut {T : Part U} (h : fin T) (A : Part U) : fin (cut T A) := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨xs, fun x h' => hx x h'.1⟩

def img (f : U → Option V) (T : Part U) : Part V :=
  fun y => ∃ x, T x ∧ f x = some y

theorem fin_img {T : Part U} (h : fin T) (f : U → Option V) : fin (img f T) := by
  obtain ⟨xs, hx⟩ := h
  refine ⟨xs.filterMap f, ?_⟩
  rintro y ⟨x, hT, hxy⟩
  exact List.mem_filterMap.mpr ⟨x, hx x hT, hxy⟩

theorem img_sub {S T : Part U} (h : sub S T) (f : U → Option V) :
    sub (img f S) (img f T) := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, h x hx, hxy⟩

structure Node (U I : Type) where
  points : Part U
  block : Part U → Prop
  deadline : Part U → I

def Node.resolved (B : Node U I) (T : Part U) : Prop := ∃ W, B.block W ∧ sub T W
def Node.pending (B : Node U I) (T : Part U) : Prop := inhabitedPart T ∧ ¬ B.resolved T

structure Edges (B : Node U I) (E : Type) where
  Out : E → Type
  child : ∀ e, Node (Out e) I
  transport : ∀ e, U → Option (Out e)
  close : ∀ e, Part (Out e) → Part (Out e)

variable {B C : Node U I} (F : Edges B E)

def Edges.oldPlus (e : E) (S : Part U) : Part (F.Out e) :=
  F.close e (img (F.transport e) S)

-- In the amalgam, the map is undefined on every extra point outside B.
def Edges.newPlus (e : E) (T : Part U) : Part (F.Out e) :=
  F.close e (fun y => ∃ x, T x ∧ B.points x ∧ F.transport e x = some y)

theorem restrict_edge (e : E) (T : Part U) :
    F.newPlus e T = F.oldPlus e (cut T B.points) := by
  unfold Edges.newPlus Edges.oldPlus
  apply congrArg (F.close e)
  funext y
  apply propext
  constructor
  · rintro ⟨x, ht, hb, hxy⟩
    exact ⟨x, ⟨ht, hb⟩, hxy⟩
  · rintro ⟨x, ⟨ht, hb⟩, hxy⟩
    exact ⟨x, ht, hb, hxy⟩

variable [LE I]

structure EdgeRules : Prop where
  empty : ∀ e R, ¬ inhabitedPart R → ¬ inhabitedPart (F.close e R)
  inside : ∀ e R W, fin R → (F.child e).block W → sub R W → sub (F.close e R) W
  blocks : ∀ e W, B.block W → inhabitedPart (img (F.transport e) W) →
    (F.child e).block (img (F.transport e) W)
  forward : ∀ e S, fin S → sub S B.points → B.pending S →
    (F.child e).pending (F.oldPlus e S) →
    (F.child e).deadline (F.oldPlus e S) ≤ B.deadline S

-- A nonempty pending target forces a *pending* trace. A resolved trace
-- would transport into the image of a block, which is itself a block.
theorem pending_trace (rules : EdgeRules F) {T : Part U} (hfin : fin T) (e : E)
    (ht : (F.child e).pending (F.newPlus e T)) : B.pending (cut T B.points) := by
  rw [restrict_edge] at ht
  have hi : inhabitedPart (img (F.transport e) (cut T B.points)) :=
    Classical.byContradiction (fun hn => rules.empty e _ hn ht.1)
  obtain ⟨y, hy⟩ := hi
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  · rintro ⟨W, hw, hs⟩
    have hiw := img_sub hs (F.transport e)
    have hb := rules.blocks e W hw ⟨y, hiw y hy⟩
    exact ht.2 ⟨_, hb, rules.inside e _ _ (fin_img (fin_cut hfin _) _) hb hiw⟩

def Edges.bounds (T : Part U) (d : I) : Prop :=
  ∀ e, (F.child e).pending (F.newPlus e T) → (F.child e).deadline (F.newPlus e T) ≤ d

-- One and the same trace gives a bound for *all* one-sided child edges.
theorem trace_bound (rules : EdgeRules F) {T : Part U} (hfin : fin T) :
    F.bounds T (B.deadline (cut T B.points)) := by
  intro e ht
  have hs := pending_trace F rules hfin e ht
  rw [restrict_edge] at ht ⊢
  exact rules.forward e _ (fin_cut hfin _) (fun _ h => h.2) hs ht

def MonotoneOnPending (C : Node U I) : Prop :=
  ∀ S T, fin S → fin T → sub S T → sub T C.points → C.pending S → C.pending T →
    C.deadline S ≤ C.deadline T

-- A C-block intersected with B meets exactly the common part, which
-- is strong in C. Its nonempty intersection is therefore a closed
-- subblock, recorded as a block on B as well. On pending common subsets,
-- the two old deadline tables agree.
structure Agreement (B C : Node U I) : Prop where
  blocks : ∀ W, C.block W → inhabitedPart (cut W B.points) → B.block (cut W B.points)
  time : ∀ S, fin S → sub S B.points → sub S C.points → B.pending S → C.pending S →
    B.deadline S = C.deadline S

omit [LE I] in
theorem common_pending (agree : Agreement B C) {S : Part U}
    (hin : sub S B.points) (_hinC : sub S C.points) (hp : B.pending S) : C.pending S := by
  refine ⟨hp.1, ?_⟩
  rintro ⟨W, hw, hs⟩
  have hcut : sub S (cut W B.points) := fun x hx => ⟨hs x hx, hin x hx⟩
  obtain ⟨x, hx⟩ := hp.1
  exact hp.2 ⟨_, agree.blocks W hw ⟨x, hcut x hx⟩, hcut⟩

variable (trans : ∀ {a b c : I}, a ≤ b → b ≤ c → a ≤ c)

include trans in
/-- A mixed set needs no new bounds from the B-only edges. It suffices
to dominate the old deadlines of its proper pending B-subsets. -/
theorem mixed_source (rules : EdgeRules F) {T : Part U} (hfin : fin T)
    (outside : ∃ x, T x ∧ ¬ B.points x) {d : I}
    (chosen : ∀ S, fin S → sub S B.points → proper S T → B.pending S → B.deadline S ≤ d) :
    F.bounds T d := by
  intro e ht
  obtain ⟨x, hx, hn⟩ := outside
  have hp : proper (cut T B.points) T :=
    ⟨fun _ h => h.1, x, hx, fun h => hn h.2⟩
  exact trans (trace_bound F rules hfin e ht)
    (chosen _ (fin_cut hfin _) (fun _ h => h.2) hp (pending_trace F rules hfin e ht))

include trans in
/-- For a source set wholly in C the bound is its old C-deadline.
On this set the trace on B is exactly the trace on the common part. -/
theorem other_side_source (rules : EdgeRules F) (agree : Agreement B C)
    (mono : MonotoneOnPending C) {T : Part U} (hfin : fin T) (hc : sub T C.points) :
    F.bounds T (C.deadline T) := by
  intro e ht
  have hb := pending_trace F rules hfin e ht
  have hfb := fin_cut hfin B.points
  have hsub : sub (cut T B.points) T := fun _ h => h.1
  have hinB : sub (cut T B.points) B.points := fun _ h => h.2
  have hinC : sub (cut T B.points) C.points := fun x h => hc x h.1
  have hp := common_pending agree hinB hinC hb
  have hpT : C.pending T := by
    obtain ⟨x, hx⟩ := hp.1
    refine ⟨⟨x, hx.1⟩, ?_⟩
    rintro ⟨W, hw, hs⟩
    exact hp.2 ⟨W, hw, fun y hy => hs y (hsub y hy)⟩
  have bound := trace_bound F rules hfin e ht
  rw [agree.time _ hfb hinB hinC hb hp] at bound
  exact trans bound (mono _ _ hfb hfin hsub hc hp hpT)

#print axioms pending_trace
#print axioms trace_bound
#print axioms common_pending
#print axioms mixed_source
#print axioms other_side_source

end Audit.Deadlines
