/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Deadlines

/-!
# Choosing the mixed deadlines in the tree amalgam

Index only pending nonempty finite sets. For a mixed index the dependencies
are proper pending subsets and pending forward closures on common edges.
Only those dependencies have to be listed. A bound from a one-sided edge
can factor through any listed dependency, e.g. the pending trace.
-/
namespace Audit.Deadlines
open Std
variable {J I : Type} [LE I] [LT I] [IsLinearOrder I] [LawfulOrderLT I]

structure Schedule (J I : Type) [LE I] [LT I] where
  depthLeft : J → Nat
  size : J → Nat
  constant : J → I
  old : J → Option I
  prev : J → List J
  earlier : ∀ j k, k ∈ prev j →
    depthLeft k < depthLeft j ∨ (depthLeft k = depthLeft j ∧ size k < size j)
  threshold : ∀ j v, old j = some v → constant j < v
  kept : ∀ j v, old j = some v → ∀ k ∈ prev j, ∃ w, old k = some w ∧ w ≤ v

namespace Schedule
variable (D : Schedule J I)

private theorem strict_bound (up : ∀ t : I, ∃ s, t < s) (t : I) (l : List I) :
    ∃ s, t < s ∧ ∀ v ∈ l, v ≤ s := by
  induction l generalizing t with
  | nil =>
    obtain ⟨s,h⟩ := up t
    exact ⟨s,h,by simp⟩
  | cons a l ih =>
    rcases Std.le_total (a := a) (b := t) with h|h
    · obtain ⟨s,hs,hb⟩ := ih t
      exact ⟨s,hs,List.forall_mem_cons.mpr ⟨Std.le_trans h (Std.le_of_lt hs),hb⟩⟩
    · obtain ⟨s,hs,hb⟩ := ih a
      exact ⟨s,Std.lt_of_le_of_lt h hs,List.forall_mem_cons.mpr ⟨Std.le_of_lt hs,hb⟩⟩

private noncomputable def assign (up : ∀ t : I, ∃ s, t < s) (j : J) : I :=
  match D.old j with
  | some v => v
  | none => (strict_bound up (D.constant j)
      ((D.prev j).attach.map (fun k => assign up k.val))).choose
termination_by (D.depthLeft j, D.size j)
decreasing_by
  all_goals
    rcases D.earlier j k.val k.property with h | ⟨h,g⟩
    · exact Prod.Lex.left _ _ h
    · rw [h]
      exact Prod.Lex.right _ g

theorem exists_assignment (up : ∀ t : I, ∃ s, t < s) :
    ∃ d : J → I, (∀ j v, D.old j = some v → d j = v) ∧
      (∀ j, D.constant j < d j) ∧ (∀ j, ∀ k ∈ D.prev j, d k ≤ d j) := by
  let d := D.assign up
  have keep (j v) (h : D.old j = some v) : d j = v := by
    unfold d
    rw [assign,h]
  have valid (j) : D.constant j < d j ∧ ∀ k ∈ D.prev j, d k ≤ d j := by
    cases hj : D.old j with
    | some v =>
      rw [keep j v hj]
      refine ⟨D.threshold j v hj,?_⟩
      intro k hk
      obtain ⟨w,hw,h⟩ := D.kept j v hj k hk
      rwa [keep k w hw]
    | none =>
      have h := (strict_bound up (D.constant j)
        ((D.prev j).attach.map (fun k => d k.val))).choose_spec
      have eq : d j = (strict_bound up (D.constant j)
          ((D.prev j).attach.map (fun k => d k.val))).choose := by
        unfold d
        rw [assign,hj]
      rw [eq]
      exact ⟨h.1,fun k hk => h.2 _ (List.mem_map.mpr ⟨⟨k,hk⟩,List.mem_attach _ _,rfl⟩)⟩
  exact ⟨d,keep,fun j => (valid j).1,fun j => (valid j).2⟩

/-- The common tree is finite, but the family of extra inequalities
indexed by E need not be countable. The upper bound on each such edge
comes from an old pending subset of the source. -/
theorem with_extra {E : Type} (up : ∀ t : I, ∃ s, t < s)
    (target : J → E → I) (active : J → E → Prop)
    (trace : ∀ j e, active j e → ∃ k v, (k = j ∨ k ∈ D.prev j) ∧
      D.old k = some v ∧ target j e ≤ v) :
    ∃ d : J → I, (∀ j v, D.old j = some v → d j = v) ∧
      (∀ j, D.constant j < d j) ∧ (∀ j, ∀ k ∈ D.prev j, d k ≤ d j) ∧
      ∀ j e, active j e → target j e ≤ d j := by
  obtain ⟨d,keep,hc,hm⟩ := D.exists_assignment up
  refine ⟨d,keep,hc,hm,?_⟩
  intro j e ha
  obtain ⟨k,v,hk,hv,h⟩ := trace j e ha
  rw [← keep k v hv] at h
  rcases hk with rfl | hk
  · exact h
  · exact Std.le_trans h (hm j k hk)

end Schedule
end Audit.Deadlines

#print axioms Audit.Deadlines.Schedule.with_extra
