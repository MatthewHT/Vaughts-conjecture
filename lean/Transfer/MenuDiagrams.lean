/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Menu
import Transfer.NodeAmalgam

/-!
# The finite menu as diagrams for node amalgamation

A tuple code specifies the set of symbols on each nonempty tuple.
A presentation of a finite block lists its vertices without repetition.
Every predicate on every subtuple must agree with the given finite
restriction table. The span is independent of the chosen presentation.
-/

namespace Transfer.Concrete.Menu

open Predimension.Amalgam
open scoped Classical

abbrev Tag (_ : ℕ) := ℕ → Prop

structure Laws (M : Menu) : Prop where
  pos : ∀ {n k b}, (k,b) ∈ M.list n → 0 < k
  refl : ∀ {n k b}, (k,b) ∈ M.list n → M.part b b (id : Fin k → Fin k)
  empty : ∀ b k, M.span b (∅ : Finset (Fin k)) = ∅
  ext : ∀ {k} b (A : Finset (Fin k)), A ⊆ M.span b A
  intermediate : ∀ {k b} {A B : Finset (Fin k)}, A ⊆ B → B ⊆ M.span b A →
    M.span b B = M.span b A
  part : ∀ {k m a b} {f : Fin m → Fin k}, M.part b a f → ∀ A,
    (M.span a A).image f = M.span b (A.image f)

variable {V : Type} {M : Menu} {n k b : ℕ} {S : Finset V}
  {s : TupleCode V Tag} {x : Fin k → V}

structure Shape (M : Menu) (n : ℕ) (S : Finset V) (s : TupleCode (↥S) Tag)
    (b : ℕ) (x : Fin k → V) : Prop where
  inj : Function.Injective x
  rng : ∀ v, v ∈ S ↔ ∃ i, x i = v
  mem : (k,b) ∈ M.list n
  placed : ∀ m c (f : Fin (m+1) → Fin k) (y : Fin (m+1) → ↥S),
    (∀ i, (y i).val = x (f i)) → (s m y c ↔ M.part b c f)

variable [DecidableEq V]

noncomputable def diagrams (M : Menu) (n : ℕ) (V : Type) [DecidableEq V] :
    Diagrams V Tag where
  allowed S s := ∃ (k b : ℕ) (x : Fin k → V), Shape M n S s b x
  span S s Y := S.filter fun v =>
    ∃ (k b : ℕ) (x : Fin k → V) (A : Finset (Fin k)),
      Shape M n S s b x ∧ Y = A.image x ∧ v ∈ (M.span b A).image x
  F := M.F n

omit [DecidableEq V] in
private theorem shape (inj : Function.Injective x) (rng : ∀ v, v ∈ S ↔ ∃ i, x i = v)
    (mem : (k,b) ∈ M.list n)
    (placed : ∀ m c (f : Fin (m+1) → Fin k), s m (x ∘ f) c ↔ M.part b c f) :
    Shape M n S (restrictCode s S) b x := by
  refine ⟨inj,rng,mem,?_⟩
  intro m c f y hy
  have eq : Subtype.val ∘ y = x ∘ f := funext hy
  rw [restrictCode,eq]
  exact placed _ _ _

private theorem reflect_sub {A B : Finset (Fin k)} (inj : Function.Injective x)
    (h : A.image x ⊆ B.image x) : A ⊆ B := by
  intro i hi
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  exact inj eq ▸ hj

private theorem coordinates (rng : ∀ v, v ∈ S ↔ ∃ i, x i = v)
    {Y : Finset V} (h : Y ⊆ S) : ∃ A : Finset (Fin k), Y = A.image x := by
  refine ⟨Finset.univ.filter (fun i => x i ∈ Y),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,rfl⟩ := (rng v).mp (h hv)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2

namespace Laws

variable (h : M.Laws) (inj : Function.Injective x) (rng : ∀ v, v ∈ S ↔ ∃ i, x i = v)
    (mem : (k,b) ∈ M.list n)
    (placed : ∀ m c (f : Fin (m+1) → Fin k), s m (x ∘ f) c ↔ M.part b c f)

include h inj rng mem placed

theorem span_eq (A : Finset (Fin k)) :
    (M.diagrams n V).span S (restrictCode s S) (A.image x) = (M.span b A).image x := by
  ext v
  rw [diagrams,Finset.mem_filter]
  constructor
  · rintro ⟨_,l,c,y,B,T,eq,hv⟩
    have sub (i : Fin l) := (rng _).mp ((T.rng _).mpr ⟨i,rfl⟩)
    choose f hf using sub
    have yf : y = x ∘ f := funext fun i => (hf i).symm
    have part : M.part b c f := by
      cases l with
      | zero => exact False.elim (Nat.not_lt_zero _ (h.pos T.mem))
      | succ l =>
        let w : Fin (l+1) → ↥S := fun i => ⟨y i,(T.rng _).mpr ⟨i,rfl⟩⟩
        have hy : s l y c := (T.placed l c id w (fun _ => rfl)).mpr (h.refl T.mem)
        rw [yf] at hy
        exact (placed l c f).mp hy
    rw [yf,← Finset.image_image] at eq hv
    have e := Finset.Subset.antisymm (reflect_sub inj eq.subset) (reflect_sub inj eq.symm.subset)
    rw [h.part part,← e] at hv
    exact hv
  · intro hv
    refine ⟨?_,k,b,x,A,shape inj rng mem placed,rfl,hv⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (rng _).mpr ⟨i,rfl⟩

theorem entry : Entry (M.diagrams n V) S s := by
  have eq := h.span_eq inj rng mem placed
  constructor
  · exact ⟨k,b,x,shape inj rng mem placed⟩
  · simpa only [Finset.image_empty,h.empty] using eq ∅
  · intro Y _
    exact Finset.filter_subset _ _
  · intro Y hY
    obtain ⟨A,rfl⟩ := coordinates rng hY
    rw [eq]
    exact Finset.image_mono _ (h.ext _ _)
  · intro Y hY Z sub sup
    have hZ : Z ⊆ S := Finset.Subset.trans sup (Finset.filter_subset _ _)
    obtain ⟨A,rfl⟩ := coordinates rng hY
    obtain ⟨B,rfl⟩ := coordinates rng hZ
    rw [eq] at sup
    rw [eq,eq,h.intermediate (reflect_sub inj sub) (reflect_sub inj sup)]

end Laws

end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.Laws.entry
