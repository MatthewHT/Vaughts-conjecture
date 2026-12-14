/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathMatchImage
import Transfer.RowPresentationPath

/-!
# Assembling the full map from a path isomorphism

The names of all visible items split as a disjoint union of the
distinguished nodes and the side items. Each finite tuple is contained
in a closed cut. Transport of that cut witnesses coherence of the same
bijection on every tuple.
-/

namespace Transfer.Concrete.Spine

open Finset VaughtChallenge
open scoped Classical
noncomputable section

variable {K : Menu} {M N : Model} (P : Spine K M)

abbrev Names (M : Model) := Ground M (fun _ => True)

def enumerate : ℕ ⊕ P.U → Names M
  | .inl n => ⟨P.path n,Or.inl ⟨n,trivial,P.nodes n⟩⟩
  | .inr x => ⟨x.val,by
      rcases P.side x with ⟨h,_⟩ | h
      · exact Or.inl ⟨_,trivial,h⟩
      · exact Or.inr ⟨_,trivial,h⟩⟩

theorem enumerate_bijective : Function.Bijective P.enumerate := by
  constructor
  · rintro (n | x) (k | y) h
    · have eq : P.path n = P.path k := congrArg Subtype.val h
      have hn := P.nodes n
      rw [eq] at hn
      exact congrArg Sum.inl (SortId.node.inj (P.ty.unique hn (P.nodes k)))
    · exact False.elim (P.off y n (congrArg Subtype.val h.symm))
    · exact False.elim (P.off x k (congrArg Subtype.val h))
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : Names M => a.val) h))
  · intro a
    rcases a.property with ⟨n,_,h⟩ | ⟨n,_,h⟩
    · cases n with
      | zero => exact ⟨.inl 0,Subtype.ext (P.skeleton.2.1 _ _ (P.nodes 0) h)⟩
      | succ n =>
        by_cases e : a.val = P.path (n+1)
        · exact ⟨.inl _,Subtype.ext e.symm⟩
        exact ⟨.inr ⟨a.val,n,Or.inl ⟨h,e⟩⟩,rfl⟩
    exact ⟨.inr ⟨a.val,n,Or.inr h⟩,rfl⟩

def numbering : ℕ ⊕ P.U ≃ Names M := Equiv.ofBijective _ P.enumerate_bijective

theorem tuple_cut {ι : Type} [Finite ι] (a : ι → Names M) :
    ∃ m F, P.Cut m F ∧ ∀ i, P.Pick m F (a i).val := by
  let := Fintype.ofFinite ι
  let A := univ.image (fun i => (a i).val)
  have lev (i) : ∃ j, (a i).val = P.path j ∨
        ∃ x, P.restrict A j x ∧ x.val = (a i).val := by
    obtain ⟨j | x,h⟩ := P.enumerate_bijective.2 (a i)
    · exact ⟨j,Or.inl (congrArg Subtype.val h.symm)⟩
    have eq : x.val = (a i).val := congrArg Subtype.val h
    exact ⟨P.time x,Or.inr ⟨x,⟨rfl,mem_image.mpr ⟨i,mem_univ _,eq.symm⟩⟩,eq⟩⟩
  choose j hj using lev
  let m := univ.sup j
  have ub (i) : j i ≤ m := Finset.le_sup (f := j) (mem_univ i)
  obtain ⟨F,c,s⟩ := P.bounded m (P.restrict A) (fun n _ =>
    ⟨(P.restricted_finite A n).toFinset.toList,fun _ h =>
      mem_toList.mpr ((P.restricted_finite A n).mem_toFinset.mpr h)⟩)
    (fun _ _ _ h => h.1)
  refine ⟨m,F,c,fun i => ?_⟩
  rcases hj i with h | ⟨x,hx,eq⟩
  · exact Or.inl ⟨j i,(ub i).trans (Nat.le_succ _),h⟩
  exact Or.inr ⟨j i,ub i,x,s _ (ub i) x hx,eq⟩

namespace TransportIso

variable {P : Spine K M} {Q : Spine K N} {l r : ℕ → ℕ}
  (I : TransportIso P Q l r)

def whole : Names M ≃ Names N :=
  P.numbering.symm.trans ((Equiv.sumCongr (Equiv.refl ℕ)
    (Equiv.ofBijective I.map ⟨fun {_ _} => I.inj _ _,I.onto⟩)).trans Q.numbering)

def act (a : ℕ) :=
  if h : Visible M (fun _ => True) a then (I.whole ⟨a,h⟩).val else 0

theorem whole_eq (a : Names M) : I.act a.val = (I.whole a).val := by
  unfold act
  rw [dite_eq_left a.property]

theorem path_eq (n : ℕ) : I.act (P.path n) = Q.path n := by
  change I.act (P.numbering (.inl n)).val = _
  rw [I.whole_eq]
  unfold whole
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem side_eq (x : P.U) : I.act x.val = (I.map x).val := by
  change I.act (P.numbering (.inr x)).val = _
  rw [I.whole_eq]
  unfold whole
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem graph {m F a} (h : P.Pick m (src (I.pairs F)) a) :
    Graph m (I.pairs F) a (I.act a) := by
  rw [I.source] at h
  rcases h with ⟨n,hn,rfl⟩ | ⟨n,hn,x,hx,rfl⟩
  · exact Or.inl ⟨n,hn,rfl,(I.path_eq n).symm⟩
  exact Or.inr ⟨n,hn,x,I.map x,⟨hx,rfl⟩,rfl,(I.side_eq x).symm⟩

include I

theorem coherent (e : Scale M N (fun _ => True))
    (inj : ∀ x y, mem N .value x → mem N .value y → r x = r y → x = y)
    (coh : ∀ t, mem M .value t → r (e.f t) = l t) :
    ∃ f : Names M ≃ Names N, Match.Coherent K e f ∧
      ∀ n x, x.val = P.path n → (f x).val = Q.path n := by
  refine ⟨I.whole,?_,fun n x hx => (I.whole_eq x).symm.trans
    ((congrArg I.act hx).trans (I.path_eq n))⟩
  intro ι hi a
  obtain ⟨m,F,d,sub⟩ := P.tuple_cut a
  have c := I.compatible d
  have pm := c.partial_map (fun _ h => I.graph h) e inj coh
  obtain ⟨D,_,t,x,copy,_,hx⟩ := c.left.selection.description
    ⟨Nat.zero_le _,fun sub le => sub.trans le⟩ (V := ∅) (by simp)
  have dom (b) : b ∈ c.left.nodes ∪ c.left.reps ↔ ∃ i, x i = b :=
    mem_union.trans (hx b)
  have copied := pm.copy P.toLocalModel Q.skeleton (fun _ _ => trivial) copy dom
  let T : Match K e := ⟨D,fun _ _ => trivial,t,x,I.act ∘ x,copy,copied⟩
  refine ⟨T,fun i => ?_⟩
  have hi : P.Pick m (src (I.pairs F)) (a i).val := by rw [I.source]; exact sub i
  obtain ⟨j,eq⟩ := (dom _).mp (c.left.selected.mpr hi)
  exact ⟨j,eq,(congrArg I.act eq).trans (I.whole_eq _)⟩

omit I in
theorem match_path {A B : Readout.Input K.theory}
    {S : Spine K A.val.val} {T : Spine K B.val.val}
    (J : TransportIso S T l r)
    (e : Scale A.val.val B.val.val (fun _ => True))
    (inj : ∀ x y, mem B.val.val .value x → mem B.val.val .value y → r x = r y → x = y)
    (coh : ∀ t, mem A.val.val .value t → r (e.f t) = l t)
    (srcPath : ∀ n, S.path n = Readout.row.path A n)
    (dstPath : ∀ n, T.path n = Readout.row.path B n) :
    K.semantic.matchPath A B := by
  obtain ⟨f,h,carry⟩ := J.coherent e inj coh
  exact K.match_of_coherent (U := A) (V := B) (fun _ => trivial) e h
    (fun n x hx => (carry n x (hx.trans (srcPath n).symm)).trans (dstPath n))

end TransportIso
end
end Transfer.Concrete.Spine

#print axioms Transfer.Concrete.Spine.TransportIso.coherent
#print axioms Transfer.Concrete.Spine.TransportIso.match_path

