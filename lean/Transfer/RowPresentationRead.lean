/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentationIso
import Transfer.Skeleton

/-!
# Recovering all sorted carriers from an arbitrary model

The existing natural numbers serve as the names of the points and
representatives. This is the converse to the disjoint sum construction.
-/

namespace Transfer.Concrete.Skeleton

open Rows
noncomputable section

variable {M : Model} (ty : signature.Typed M) (sk : Skeleton M)

abbrev RepNames (M : Model) (n : ℕ) := {r : ℕ // mem M (.rep n) r}

def source (n : ℕ) (r : RepNames M n) : Level M (n+1) :=
  let ex := (sk.2.2 n).2.2.2.2.1 r.val r.property
  ⟨ex.choose,ty.support (n := 2) ⟨.owner n,rfl⟩ ![r.val,ex.choose] ex.choose_spec 1⟩

theorem source_iff (n : ℕ) (r : RepNames M n) (u : Level M (n+1)) :
    owner M n r.val u.val ↔ source ty sk n r = u :=
  ⟨fun h => Subtype.ext ((sk.2.2 n).2.2.2.2.2.1 _ _ _
    ((sk.2.2 n).2.2.2.2.1 r.val r.property).choose_spec h),
    by rintro rfl; exact ((sk.2.2 n).2.2.2.2.1 r.val r.property).choose_spec⟩

def representatives : Representatives (base ty sk) where
  R := RepNames M
  inhabited n := ⟨⟨_,(ty.present (.rep n)).choose_spec⟩⟩
  small _ := inferInstance
  owner := source ty sk
  count n k d v := atom M (.count n k d) (fun j => (v j).val)
  block n k b v := atom M (.block n k b) (fun j => (v j).val)
  deadline n k v t := atom M (.deadline n k)
    (Fin.snoc (fun j => (v j).val) (Value.val t))
  edge n u r s := edge M n (Subtype.val u) r.val s.val
  functional {n u r s t} h g :=
    Subtype.ext ((sk.2.2 n).2.2.2.2.2.2.1 _ _ _ _ h g)
  endpoints {n u r s} h := by
    obtain ⟨a,v,b,c⟩ := (sk.2.2 n).2.2.2.2.2.2.2 _ _ _ h
    have hv : mem M (.node (n+1)) v :=
      ty.support (n := 2) ⟨.owner n,rfl⟩ ![r.val,v] b 1
    exact ⟨(source_iff ty sk _ _ _).mp a,
      ((up_iff ty sk (n+1) u ⟨v,hv⟩).mp c).trans
        ((source_iff ty sk n r ⟨v,hv⟩).mp b).symm⟩

variable (h : RowTheory M)

def presentation : Rows.Presentation (base ty sk) :=
  ⟨representatives ty sk,rows ty sk h⟩

def sortEquiv : ∀ i : SortId,
    (presentation ty sk h).carrier i ≃ signature.Carrier M i
  | .value => ⟨fun a => ⟨Value.val a,Value.property a⟩,fun b => ⟨b.val,b.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  | .node _ | .rep _ | .row _ => Equiv.refl _

private theorem one (x : Fin 1 → ℕ) : x = ![x 0] := by funext j; fin_cases j; rfl
private theorem two (x : Fin 2 → ℕ) : x = ![x 0,x 1] := by funext j; fin_cases j <;> rfl
private theorem three (x : Fin 3 → ℕ) : x = ![x 0,x 1,x 2] := by funext j; fin_cases j <;> rfl

theorem graph (s : Symbol) (v : (presentation ty sk h).Tuple s) :
    atom M s (fun j => (sortEquiv ty sk h _ (v j)).val) ↔
      (presentation ty sk h).table s v := by
  let P := presentation ty sk h
  have replace {a b : SortId} (e : a = b) (z : P.carrier a) :
      (sortEquiv ty sk h b (P.retype e z)).val =
      (sortEquiv ty sk h a z).val := by cases e; rfl
  cases s with
  | lt =>
    refine (Iff.of_eq (congrArg (atom M .lt) (two _))).trans ?_
    exact Iff.rfl
  | threshold n =>
    refine (Iff.of_eq (congrArg (atom M (.threshold n)) (one _))).trans ?_
    exact (cut_iff ty sk n _).trans value_injective.eq_iff
  | parent n =>
    refine (Iff.of_eq (congrArg (atom M (.parent n)) (two _))).trans ?_
    exact up_iff ty sk n (v (0 : Fin 2)) (v (1 : Fin 2))
  | owner n =>
    refine (Iff.of_eq (congrArg (atom M (.owner n)) (two _))).trans ?_
    exact source_iff ty sk n (v (0 : Fin 2)) (v (1 : Fin 2))
  | count | block => exact Iff.rfl
  | edge n =>
    exact Iff.of_eq (congrArg (atom M (.edge n)) (three _))
  | deadline n k =>
    have eq : (fun j => (sortEquiv ty sk h _ (v j)).val) =
        Fin.snoc (fun i => (sortEquiv ty sk h (.rep n) (P.args v i)).val)
          (sortEquiv ty sk h .value (P.time v)).val := by
      funext j
      change Fin (k+2) at j
      cases j using Fin.lastCases
      · rw [Fin.snoc_last]
        exact (replace (Rows.Presentation.arg_last n k) (v (Fin.last (k+1)))).symm
      · rename_i j
        rw [Fin.snoc_castSucc]
        exact (replace (Rows.Presentation.arg_rep n k j) (v j.castSucc)).symm
    exact Iff.of_eq (congrArg (atom M (.deadline n k)) eq)
  | proj n =>
    refine (Iff.of_eq (congrArg (atom M (.proj n)) (two _))).trans ?_
    cases n with
    | zero =>
      have hp := (reads ty sk h).projections 0 (v (0 : Fin 2)) (v (1 : Fin 2))
      exact iff_of_true (hp.mpr (((rows ty sk h).tower.trivial _).trans
        ((rows ty sk h).tower.trivial _).symm))
        ((base ty sk).single _)
    | succ n => exact (reads ty sk h).projections (n+1) (v (0 : Fin 2)) (v (1 : Fin 2))
  | lab n =>
    refine (Iff.of_eq (congrArg (atom M (.lab n)) (two _))).trans ?_
    exact (reads ty sk h).labels (n+1) (v (0 : Fin 2)) (v (1 : Fin 2))
  | sim n =>
    refine (Iff.of_eq (congrArg (atom M (.sim n)) (three _))).trans ?_
    exact (reads ty sk h).metric n (v (0 : Fin 3)) (v (1 : Fin 3)) (v (2 : Fin 3))
  | mark n =>
    refine (Iff.of_eq (congrArg (atom M (.mark n)) (one _))).trans ?_
    exact (reads ty sk h).marking (n+1) (v (0 : Fin 1))

def encoding : (presentation ty sk h).Encoding M :=
  ⟨sortEquiv ty sk h,graph ty sk h⟩

end
end Transfer.Concrete.Skeleton

#print axioms Transfer.Concrete.Skeleton.encoding

