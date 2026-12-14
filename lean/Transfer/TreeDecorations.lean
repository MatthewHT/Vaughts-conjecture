/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeProfile
import Transfer.NodeConcreteBlocks

/-!
# Lifting a numbered column to an ambient tree fibre

A choice of names for a strong part of a column specifies the diagram
on each of its blocks. No agreement of tuple colours is needed outside
the resolved part. Closure determines the order coordinate.
-/

namespace Transfer.Concrete.Menu.Laws
open Predimension Predimension.Amalgam Finset
open scoped Classical
noncomputable section

variable {K : Menu} {V : Type} {M : Model} {n u : ℕ}
  {B : V → Prop} {f : V → ℕ} {b : Finset V → Prop} {s : TupleCode V Colour}

private theorem image_inj {X Y : Finset V} (inj : Set.InjOn f {x | B x})
    (hX : Within B X) (hY : Within B Y) (eq : X.image f = Y.image f) : X = Y := by
  ext x
  constructor
  · intro hx
    have hy : f x ∈ Y.image f := eq ▸ mem_image_of_mem f hx
    obtain ⟨y,hy,e⟩ := mem_image.mp hy
    exact inj (hY _ hy) (hX _ hx) e ▸ hy
  · intro hy
    have hx : f x ∈ X.image f := eq.symm ▸ mem_image_of_mem f hy
    obtain ⟨y,hx,e⟩ := mem_image.mp hx
    exact inj (hX _ hx) (hY _ hy) e ▸ hx

private theorem lift_block (h : K.Blocks M n)
    (inj : Set.InjOn f {x | B x}) {X : Finset V} (hx : Within B X)
    (number : numbered M n u (X.image f))
    (eq : ∀ k (x : Fin (k+1) → V), (∀ i, x i ∈ X) →
      (s k x).1 = Concrete.tags M n k (f ∘ x)) :
    ∃ (k a : ℕ) (x : Fin k → V), Function.Injective x ∧
      (∀ v, v ∈ X ↔ ∃ i, x i = v) ∧ Items M n u (f ∘ x) ∧
      block M n (f ∘ x) a ∧
      ∀ m c (g : Fin (m+1) → Fin k), tags s m (x ∘ g) c ↔ K.part a c g := by
  obtain ⟨k,a,y,hy,tag,range⟩ := number
  have pre (i : Fin k) : ∃ z ∈ X, f z = y i :=
    mem_image.mp (range.symm ▸ mem_image_of_mem y (mem_univ i))
  choose x inside same using pre
  have sy : f ∘ x = y := funext same
  subst y
  refine ⟨k,a,x,fun i j e => (show Function.Injective (f ∘ x) from hy.2) (congrArg f e),?_,hy,tag,?_⟩
  · intro v
    constructor
    · intro hv
      have hm : f v ∈ univ.image (f ∘ x) := range ▸ mem_image_of_mem f hv
      obtain ⟨i,hi⟩ := (full_image _ _).mp hm
      exact ⟨i,inj (hx _ (inside i)) (hx _ hv) hi⟩
    · rintro ⟨i,rfl⟩
      exact inside i
  · intro m c g
    have e := eq m (x ∘ g) (fun i => inside (g i))
    change (s m (x ∘ g)).1 c ↔ _
    rw [e]
    exact h.tag_table tag m c g

private theorem coordinates {X Y : Finset V} {k : ℕ} {x : Fin k → V}
    (rng : ∀ v, v ∈ X ↔ ∃ i, x i = v) (sub : Y ⊆ X) :
    ∃ A : Finset (Fin k), Y = A.image x := by
  refine ⟨univ.filter (fun i => x i ∈ Y),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,rfl⟩ := (rng _).mp (sub hv)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2

private theorem raw_entry (laws : K.Laws) (h : K.Blocks M n) (tr : TreeLevel M n)
    (inj : Set.InjOn f {x | B x}) {X : Finset V} (hx : Within B X)
    (number : numbered M n u (X.image f))
    (eq : ∀ k (x : Fin (k+1) → V), (∀ i, x i ∈ X) →
      (s k x).1 = Concrete.tags M n k (f ∘ x)) :
    Entry (K.diagrams n V) X (tags s) ∧
    ∀ Y ⊆ X, ((K.diagrams n V).span X (restrictCode (tags s) X) Y).image f =
      (K.diagrams n ℕ).span (X.image f)
        (restrictCode (Concrete.tags M n) (X.image f)) (Y.image f) := by
  obtain ⟨k,a,x,xi,rng,items,tag,p⟩ := lift_block h inj hx number eq
  have mem := (h.admitted tr items tag).1
  refine ⟨laws.entry xi rng mem p,?_⟩
  intro Y sub
  obtain ⟨A,rfl⟩ := coordinates rng sub
  have rng' (z : ℕ) : z ∈ X.image f ↔ ∃ i, (f ∘ x) i = z := by
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨i,rfl⟩ := (rng _).mp hv
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact mem_image.mpr ⟨x i,(rng _).mpr ⟨i,rfl⟩,rfl⟩
  rw [laws.span_eq xi rng mem p,image_image,image_image]
  exact (laws.span_eq (x := f ∘ x) items.2 rng' mem (h.tag_table tag) A).symm

/-- An injection on the named set whose image is closed transports
the numerical block decoration, including the order coordinate. -/
theorem decorated_pull (laws : K.Laws)
    (q : Column M n (K.N n) u) (h : K.Blocks M n) (tr : TreeLevel M n)
    {B : V → Prop} [DecidablePred B] {f : V → ℕ} (inj : Set.InjOn f {x | B x})
    {b : Finset V → Prop}
    (blocks : ∀ X, b X ↔ Within B X ∧ numbered M n u (X.image f))
    (D : Node (Subtype B) (K.N n))
    (counts : ∀ X, Within B X → D.d (X.subtype B) =
      q.D.d ((X.image f).subtype (Owned M n u)))
    (inside : ∀ x, B x → Owned M n u (f x))
    (closure : ∀ X, Within B X →
      (Closure.close D X).image f = Closure.close q.D (X.image f))
    {s : TupleCode V Colour}
    (eq : ∀ X, b X → ∀ k (x : Fin (k+1) → V), (∀ i, x i ∈ X) →
      (s k x).1 = Concrete.tags M n k (f ∘ x) ∧
      ((s k x).2 ↔ x 0 ∈ Closure.close D {x (Fin.last k)})) :
    Decorated (K.treeDiagrams V (n+1)) D b s := by
  have orig := h.decorated tr laws q
  have intern (X) (hx : b X) := ((blocks X).mp hx).1
  have num (X) (hx : b X) := ((blocks X).mp hx).2
  have data (X) (hx : b X) := raw_entry laws h tr inj (intern X hx) (num X hx)
    (s := s) (fun k x hx' => (eq X hx k x hx').1)
  let span (X Y : Finset V) := (K.diagrams n V).span X (restrictCode (tags s) X) Y
  have in_span (X) (hx : b X) (Y) (sub : Y ⊆ X) : Within B (span X Y) :=
    (intern X hx).mono ((data X hx).1.inside _ sub)
  have close_span (X) (hx : b X) (Y) (sub : Y ⊆ X) : Closure.close D Y = span X Y := by
    apply image_inj inj (Closure.within _ _) (in_span X hx Y sub)
    exact (closure _ ((intern _ hx).mono sub)).trans
      ((orig.closure (num X hx) (image_subset_image sub)).trans ((data X hx).2 Y sub).symm)
  refine ⟨intern,fun X hx => image_nonempty.mp (numbered_nonempty (num X hx)),?_,?_,?_,?_⟩
  · intro X hx
    have en := (data X hx).1
    refine ⟨⟨en.allowed,?_⟩,en.empty,en.inside,en.extensive,en.intermediate⟩
    intro k t
    exact (eq X hx k (Subtype.val ∘ t) (fun i => (t i).property)).2.trans
      (iff_of_eq (congrArg (fun U => (t 0).val ∈ U)
        (close_span X hx _ (singleton_subset_iff.mpr (t (Fin.last k)).property))))
  · intro X hx Y sub ne
    apply (blocks _).mpr
    refine ⟨in_span X hx Y sub,?_⟩
    change numbered M n u ((span X Y).image f)
    exact ((data X hx).2 Y sub).symm ▸
      (orig.parts _ (num X hx) _ (image_subset_image sub) (ne.image f))
  · intro X hx Y sub
    have card : ((span X Y).image f).card = (span X Y).card :=
      card_image_of_injOn (fun _ h₁ _ h₂ => inj (in_span X hx Y sub _ h₁)
        (in_span X hx Y sub _ h₂))
    change D.d (Y.subtype B) = K.F n (span X Y).card
    rw [counts _ ((intern _ hx).mono sub),orig.canonical _ (num X hx) _
      (image_subset_image sub),← (data X hx).2 _ sub]
    exact congrArg (K.F n) card
  · intro X hx
    have wi : Within (Owned M n u) (X.image f) := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact inside _ (intern X hx _ hv)
    have cl : Closure.close D X = X := image_inj inj (Closure.within _ _) (intern X hx)
      ((closure _ (intern X hx)).trans
        (Closure.of_strong q.D wi (orig.strong _ (num X hx))))
    exact cl ▸ Closure.strong D X

end
end Transfer.Concrete.Menu.Laws

#print axioms Transfer.Concrete.Menu.Laws.decorated_pull
