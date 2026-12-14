/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorel
import Transfer.Skeleton
import Transfer.TreeBranch

/-!
# From the represented row to a branch of the concrete tree

The vertex tags in the Borel readout are the actual pairs (level, name)
on the tree branch. The tree is permitted to carry any additional code,
for example the order relation recovered from singleton closures.
-/

namespace Transfer.Concrete.Readout

open VaughtChallenge Sorted.Signature
open scoped Classical
noncomputable section

variable {T : L.Theory} (M : Input T)

def node (n : ℕ) : Skeleton.Level M.val.val n :=
  ⟨row.path M n,(row.path_spec M n).1⟩

private theorem one (a : ℕ) : (fun _ : Fin 1 => a) = ![a] := by
  ext i
  fin_cases i
  rfl

private theorem two (a b : ℕ) : pair a b = ![a,b] := by
  ext i
  fin_cases i <;> rfl

private theorem three (a b c : ℕ) : Fin.cons a (pair b c) = ![a,b,c] := by
  ext i
  fin_cases i <;> rfl

variable (ty : signature.Typed M.val.val) (sk : Skeleton M.val.val)

theorem parent (hr : RowTheory M.val.val) (n : ℕ) :
    Skeleton.up ty sk n (node M (n+1)) = node M n := by
  have a := ofCoordinates (M := M.val) (E := Skeleton.rows ty sk hr)
    (Skeleton.coordinates ty sk) (Skeleton.reads ty sk hr)
  have h := a.parent_path M.property n
  rw [two] at h
  exact (Skeleton.up_iff ty sk n _ _).mp h

theorem cofinal :
    let _ : LinearOrder (Skeleton.Value M.val.val) := Skeleton.ordering sk.1
    ∀ b, ∃ n, ¬ Skeleton.cut ty sk n ≤ b := by
  intro _ b
  obtain ⟨n,t,_,ht,h⟩ := M.property.1 b.val b.property
  rw [one] at ht
  rw [two] at h
  have e := (Skeleton.cut_iff ty sk (n-1) t).mp ht
  rw [e] at h
  exact ⟨n-1,not_le_of_gt (show b < Skeleton.cut ty sk (n-1) from h)⟩

include ty in
theorem active_iff (n x : ℕ) :
    vertices.active M (Nat.pair n x) ↔ owner M.val.val n x (row.path M (n+1)) := by
  refine (vertices.active_at M n x).trans ?_
  rw [two]
  exact and_iff_right_of_imp fun h =>
    ty.support (n := 2) ⟨.owner n,rfl⟩ ![x,row.path M (n+1)] h 0

universe u
variable {U I : Type} [LinearOrder I] {K : ℕ → Type u} {F : Tree.Frame U I}
    {B : Tree.Board U ℕ K} {d : Tree.Table U ℕ I}

/-- The comparison has no choice of a vertex ordering. Its tags are
definitionally the pairs of the level and original representative. -/
def identify (P : Tree.Branch F B d)
    (hp : ∀ n x, B.point (P.path n) x ↔ owner M.val.val n x (row.path M (n+1)))
    (he : ∀ n x y, B.edge (P.path (n+1)) x = some y ↔
      edge M.val.val n (row.path M (n+2)) x y) :
    vertices.Identifies M P.data := by
  let tag : P.Rep ↪ ℕ := {
    toFun x := Nat.pair (P.time x) (P.name x)
    inj' := by
      intro x y h
      have e := congrArg Nat.unpair h
      simp only [Nat.unpair_pair] at e
      exact Subtype.ext e
  }
  have act (x : P.Rep) : vertices.active M (tag x) :=
    (active_iff M ty _ _).mpr ((hp _ _).mp x.property)
  refine ⟨tag,?_,?_⟩
  · intro i
    rw [← Nat.pair_unpair i]
    rw [active_iff M ty,← hp]
    exact ⟨fun h => ⟨⟨Nat.unpair i,h⟩,rfl⟩,fun ⟨x,hx⟩ =>
      (hp _ _).mpr ((active_iff M ty _ _).mp (hx ▸ act x))⟩
  · intro x i
    obtain ⟨n,y,rfl⟩ : ∃ n y, Nat.pair n y = i := ⟨_,_,Nat.pair_unpair i⟩
    constructor
    · intro h
      have e : n = P.time x + 1 := by
        have hn := h.1
        change (Nat.unpair (Nat.pair n y)).1 =
          (Nat.unpair (Nat.pair (P.time x) (P.name x))).1 + 1 at hn
        simpa only [Nat.unpair_pair] using hn
      subst n
      have hc := (vertices.edge_at M _ _ _).mp h
      have hx := hc.2.2
      rw [three] at hx
      let z : P.Rep := ⟨(P.time x + 1,y),(hp _ _).mpr ((active_iff M ty _ _).mp hc.2.1)⟩
      exact ⟨z,(P.edge_iff (x := x) (y := z) rfl).mpr ⟨rfl,(he _ _ _).mpr hx⟩,rfl⟩
    · rintro ⟨z,hz,tz⟩
      rw [← tz]
      obtain ⟨et,em⟩ := (P.edge_iff (x := x) (y := z) rfl).mp hz
      change vertices.edge M (Nat.pair (P.time x) (P.name x)) (Nat.pair (P.time z) (P.name z))
      rw [et]
      apply (vertices.edge_at M (P.time x) (P.name x) (P.name z)).mpr
      rw [three]
      have az := act z
      change vertices.active M (Nat.pair (P.time z) (P.name z)) at az
      rw [et] at az
      exact ⟨act x,az,(he _ _ _).mp em⟩

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.identify
#print axioms Transfer.Concrete.Readout.parent
#print axioms Transfer.Concrete.Readout.cofinal
