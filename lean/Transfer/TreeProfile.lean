/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.DiagramMenu
import Transfer.TreeInitialNumeric
import Transfer.TreeRealize

/-!
# Reading the menu on a tree copy

The first component of a tuple colour is the set of block predicates.
The second component on a pair reads the order. Most pairs do not
themselves form a block, so the order is supplied separately and checked
against singleton spans on every block containing the pair.

The initial tree uses one colour at all levels. The finite core at a
level determines which occurrences are blocks at that level.
-/

namespace Transfer

open Predimension.Amalgam Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section

namespace Concrete.Menu

abbrev Colour (n : ℕ) := Tag n × Prop

variable {V : Type} (M : Menu)

/-- Forget the auxiliary order comparison. -/
def tags (t : TupleCode V Colour) : TupleCode V Tag := fun n f => (t n f).1

def scale (n : ℕ) := M.N (n-1)

/-- The tree's root has level zero. All nonempty fibres have positive
level, and the menu for level n+1 is indexed by n. -/
def treeDiagrams (V : Type) (n : ℕ) : Diagrams V Colour where
  F := M.F (n-1)
  span S t := (M.diagrams (n-1) V).span S (tags t)
  allowed S t := (M.diagrams (n-1) V).allowed S (tags t) ∧
    ∀ k (f : Fin (k+1) → ↥S), (t k f).2 ↔
      (f 0).val ∈ (M.diagrams (n-1) V).span S (tags t) {(f (Fin.last k)).val}

theorem reads_pair {n} {S : Finset V} {t : TupleCode (↥S) Colour}
    (h : (M.treeDiagrams V n).allowed S t) (x y : ↥S) :
    (t 1 (Tree.pair x y)).2 ↔
      x.val ∈ (M.treeDiagrams V n).span S t {y.val} :=
  h.2 1 (Tree.pair x y)

end Concrete.Menu

namespace DiagramTypes.Coding

open Concrete.Menu

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {A V : Type} [SemilatticeSup A] [Nonempty A] (i : A ↪ V)

/-- The code uses only the inverse names on the embedded copy. -/
def colour (X : Chart A ℕ) (x : models σ) : TupleCode V Colour := fun k f =>
  (fun b => C.Holds X x b (Function.invFun i ∘ f),
    Function.invFun i (f 0) ≤ Function.invFun i (f (Fin.last k)))

variable {X : Chart A ℕ} {x : models σ} {hx : Valid (expand σ (read x.val)) c X}
  (p : Realization.Path (C.K.lists X hx))
  {n : ℕ} {S : Finset A} {Y : Finset V}

theorem colour_named (k : ℕ) (f : Fin (k+1) → A) (b : ℕ) :
    (C.colour i X x k (i ∘ f)).1 b ↔ C.Holds X x b f := by
  change C.Holds X x b (Function.invFun i ∘ i ∘ f) ↔ _
  rw [show Function.invFun i ∘ i ∘ f = f from
    funext fun j => Function.leftInverse_invFun i.injective (f j)]

theorem colour_order (u v : A) :
    (C.colour i X x 1 (Tree.pair (i u) (i v))).2 ↔ u ≤ v := by
  change Function.invFun i (i u) ≤ Function.invFun i (i v) ↔ u ≤ v
  rw [Function.leftInverse_invFun i.injective,Function.leftInverse_invFun i.injective]


theorem colour_presentation (h : p.IsBlock n S) :
    ∃ (k b : ℕ) (f : Fin k → A), C.Holds X x b f ∧
      (∀ v, v ∈ S.image i ↔ ∃ j, (i ∘ f) j = v) ∧ (k,b) ∈ C.menu.list n ∧
      ∀ m a (g : Fin (m+1) → Fin k), tags (C.colour i X x) m ((i ∘ f) ∘ g) a ↔
        C.menu.part b a g := by
  obtain ⟨k,b,f,hf,rng,mem,_⟩ := C.path_presentation p h
  refine ⟨k,b,f,hf,?_,mem,fun m a g =>
    (C.colour_named i m (f ∘ g) a).trans (hf.part g)⟩
  intro v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,rfl⟩ := (rng w).mp hw
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact Finset.mem_image.mpr ⟨f j,(rng _).mpr ⟨j,rfl⟩,rfl⟩

theorem colour_span (h : p.IsBlock n S) (sub : Y ⊆ S.image i) :
    (C.menu.diagrams n V).span (S.image i)
      (restrictCode (tags (C.colour i X x)) (S.image i)) Y =
      ((ideals X).parts.cl (Y.image (Function.invFun i))).image i := by
  obtain ⟨k,b,f,hf,rng,mem,placed⟩ := C.colour_presentation i p h
  let A' := Finset.univ.filter (fun j => i (f j) ∈ Y)
  have eq : Y = A'.image (i ∘ f) := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,rfl⟩ := (rng _).mp (sub hv)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    · intro hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hj).2
  have inj := i.injective.comp hf.inj
  have pre : Y.image (Function.invFun i) = A'.image f := by
    rw [eq,Finset.image_image]
    exact congrArg (fun g => A'.image g)
      (funext fun j => Function.leftInverse_invFun i.injective (f j))
  rw [pre,eq,C.laws.span_eq inj rng mem placed,← Finset.image_image,hf.span]
  rfl

theorem colour_allowed (h : p.IsBlock n S) :
    (C.menu.treeDiagrams V (n+1)).allowed (S.image i)
      (restrictCode (C.colour i X x) (S.image i)) := by
  constructor
  · obtain ⟨_,_,_,hf,rng,mem,placed⟩ := C.colour_presentation i p h
    exact (C.laws.entry (i.injective.comp hf.inj) rng mem placed).allowed
  · intro k f
    let u := f 0
    let v := f (Fin.last k)
    change Function.invFun i u.val ≤ Function.invFun i v.val ↔
      u.val ∈ (C.menu.diagrams n V).span (S.image i)
        (restrictCode (tags (C.colour i X x)) (S.image i)) {v.val}
    rw [C.colour_span i p h (Finset.singleton_subset_iff.mpr v.property),
      Finset.image_singleton]
    have down (a : A) : (ideals X).parts.cl {a} = (ideals X).down a := by
      change (ideals X).span {a} = _
      simp [Realization.Ideals.span]
    rw [down,Finset.mem_image]
    constructor
    · intro huv
      have hi : i (Function.invFun i u.val) = u.val := by
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp u.property
        rw [← ha,Function.leftInverse_invFun i.injective]
      exact ⟨_,(ideals X).mem.mpr huv,hi⟩
    · rintro ⟨a,ha,eq⟩
      rw [← eq,Function.leftInverse_invFun i.injective]
      exact (ideals X).mem.mp ha

variable {U I : Type} (F : Tree.Frame U I) (r : ℕ → U)
  (level : ∀ n, F.level (r n) = n+1)
  (parent : ∀ n, F.parent (r (n+1)) = r n)

def treeCopy : Tree.Copy (D := ideals X) (L := C.K.lists X hx) F Colour V p where
  path := r
  level := level
  parent := parent
  i := i
  code := C.colour i X x
  test := Prod.snd
  reads := C.colour_order i

theorem treeProfile :
    (C.treeCopy i p F r level parent).Profile C.menu.scale (C.menu.treeDiagrams V) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro v S h
    obtain ⟨_,T,hT,rfl⟩ := h
    exact C.colour_allowed i p hT
  · intro v S h Y sub
    obtain ⟨_,T,hT,rfl⟩ := h
    exact C.colour_span i p hT sub

end DiagramTypes.Coding
end
end Transfer

#print axioms Transfer.DiagramTypes.Coding.treeProfile


/-!
# Realization with the actual finite diagram predicates

Apply the generic realization theorem in the tree of finite lists of
natural numbers. The comparison on any recovered tuple now gives exactly
the block symbols of the input chart and its order, independently of the
stage at which the tuple becomes resolved.
-/

namespace Transfer.DiagramTypes.Coding

open _root_.Transfer.Tree Concrete Concrete.Menu Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {A I : Type} [SemilatticeSup A] [Nonempty A] {X : Chart A ℕ} {x : models σ}
  {hx : Valid (expand σ (read x.val)) c X} (p : Realization.Path (C.K.lists X hx))
  (t : ℕ → I)

def zeroCopy : Tree.Copy (D := ideals X) (L := C.K.lists X hx)
    (listFrame t) Colour (A ⊕ ℕ) p :=
  C.treeCopy (oldNames A) p (listFrame t) zeroPath (zero_level t) (zero_parent t)

theorem zeroProfile :
    (C.zeroCopy p t).Profile C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) :=
  C.treeProfile (oldNames A) p (listFrame t) zeroPath (zero_level t) (zero_parent t)

theorem zeroCode (m : ℕ) (z : Fin (m+1) → A) :
    (C.zeroCopy p t).code m ((oldNames A) ∘ z) =
      (fun b => C.Holds X x b z,z 0 ≤ z (Fin.last m)) := by
  apply Prod.ext
  · funext b
    exact propext (C.colour_named (oldNames A) m z b)
  · change (Function.invFun (oldNames A) (oldNames A (z 0)) ≤
      Function.invFun (oldNames A) (oldNames A (z (Fin.last m)))) = _
    rw [Function.leftInverse_invFun (oldNames A).injective,
      Function.leftInverse_invFun (oldNames A).injective]

open _root_.Transfer.Tree.Configuration

include p in
theorem realized [LinearOrder I] [Countable A] [Countable I]
    (B : Tree.Registry (listFrame t) C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) Prod.snd)
    (tables : B.Tables C.menu)
    (inc : StrictMono t) (cof : ∀ b, ∃ n, ¬ t n ≤ b) :
    ∃ (Y : Configuration (listFrame t) C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) Prod.snd)
      (P : Branch (listFrame t) Y.board Y.d),
      Y.Generic (B.job C.menu) ∧ P.path = zeroPath ∧ P.test = Prod.snd ∧
      (∀ S, B.Reading C.menu Y S → signature.Typed S → C.menu.LocalTheory S →
        FO.sat S C.menu.theory) ∧
      ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
        ∀ m (z : Fin (m+1) → A),
          ∃ (n : ℕ) (D : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
            (∀ j, P.data.system.mem D (y j) ∧ P.time (y j).val = n ∧
              P.data.system.cls (y j) = g (z j)) ∧
            Y.board.code (P.path n) m (fun j => P.name (y j).val) =
              (fun b => C.Holds X x b z,z 0 ≤ z (Fin.last m)) := by
  obtain ⟨Y,P,generic,pe,te,h,g,ord,hcode⟩ := (C.zeroCopy p t).countable_union C.menu B
    tables (C.zeroProfile p t) rfl rfl inc cof
  refine ⟨Y,P,generic,pe,te,h,g,ord,fun m z => ?_⟩
  obtain ⟨n,D,y,hy,eq⟩ := hcode m z
  exact ⟨n,D,y,hy,eq.trans (C.zeroCode p t m z)⟩

end
end Transfer.DiagramTypes.Coding

#print axioms Transfer.DiagramTypes.Coding.zeroProfile
#print axioms Transfer.DiagramTypes.Coding.realized
