/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteBlocks

/-!
# Interpreting a decorated fibre as block relation tables

A tuple code is consulted only on tuples in marked sets. No condition is
imposed on its remaining entries. Restriction tables imply that any symbol
true on a subtuple is supported on a marked set of its own.
-/

namespace Transfer.Concrete.Menu
open FO Predimension Predimension.Amalgam Finset
open scoped Classical
noncomputable section

variable {K : Menu} {M : Model} {n u k b : ℕ}

def InjectiveParts (K : Menu) : Prop :=
  ∀ {k m b c} {f : Fin m → Fin k}, K.part b c f → Function.Injective f

/-- Decorated structure over the count and owner tables of a candidate
model, before interpreting its block relation symbols. -/
structure Reading (K : Menu) (M : Model) (n u : ℕ) where
  q : Column M n (K.N n) u
  marks : Finset ℕ → Prop
  s : TupleCode ℕ Tag
  valid : Decorated (K.diagrams n ℕ) q.D marks s

namespace Reading
variable {X : Finset ℕ} {x : Fin (k+1) → ℕ} (p : K.Reading M n u)

/-- Interpret a numbered relation precisely on subtuples of marked sets. -/
def Interprets (P : ∀ u, K.Reading M n u) : Prop :=
  ∀ k (x : Fin (k+1) → ℕ) b, block M n x b ↔
    ∃ u X, (P u).marks X ∧ (∀ i, x i ∈ X) ∧ (P u).s k x b

theorem on_subtuple (laws : K.Laws) (inj : K.InjectiveParts) (mark : p.marks X)
    (sub : ∀ i, x i ∈ X) (hb : p.s k x b) :
    Items M n u x ∧ p.marks (univ.image x) := by
  obtain ⟨l,c,y,sh⟩ := (p.valid.entry X mark).allowed
  choose f hf using fun i => (sh.rng _).mp (sub i)
  have eq : y ∘ f = x := funext hf
  have placed (m a) (g : Fin (m+1) → Fin l) : p.s m (y ∘ g) a ↔ K.part c a g := by
    let z : Fin (m+1) → ↥X := fun i => ⟨y (g i),(sh.rng _).mpr ⟨g i,rfl⟩⟩
    exact sh.placed m a g z (fun _ => rfl)
  have part : K.part c b f := (placed k b f).mp (by rwa [eq])
  refine ⟨⟨fun i => p.valid.internal X mark _ (sub i),?_⟩,?_⟩
  · rw [← eq]
    exact fun _ _ h => inj part (sh.inj h)
  · have inside : (univ.image f).image y ⊆ X := by
      rw [image_image,eq]
      intro a ha
      obtain ⟨i,rfl⟩ := (full_image _ _).mp ha
      exact sub i
    have ne : ((univ.image f).image y).Nonempty :=
      image_nonempty.mpr (image_nonempty.mpr ⟨0,mem_univ _⟩)
    have full : K.span b (univ : Finset (Fin (k+1))) = univ :=
      Subset.antisymm (subset_univ _) (laws.ext b _)
    have marked := p.valid.parts X mark _ inside ne
    rw [laws.span_eq sh.inj sh.rng sh.mem placed,← laws.part part,full,image_image,eq] at marked
    exact marked

theorem bears (laws : K.Laws) (mark : p.marks X) :
    ∃ (k b : ℕ) (x : Fin (k+1) → ℕ), Items M n u x ∧ X = univ.image x ∧ p.s k x b := by
  obtain ⟨l,c,y,sh⟩ := (p.valid.entry X mark).allowed
  cases l with
  | zero => exact (Nat.lt_irrefl 0 (laws.pos sh.mem)).elim
  | succ l =>
    have hv (i) : y i ∈ X := (sh.rng _).mpr ⟨i,rfl⟩
    let z : Fin (l+1) → ↥X := fun i => ⟨y i,hv i⟩
    exact ⟨l,c,y,⟨fun i => p.valid.internal X mark _ (hv i),fun _ _ e => sh.inj e⟩,
      Finset.ext fun a => (sh.rng a).trans (full_image _ _).symm,
      (sh.placed l c id z (fun _ => rfl)).mpr (laws.refl sh.mem)⟩

namespace Interprets

variable {P : ∀ u, K.Reading M n u} (r : Interprets P)
include r

theorem located (laws : K.Laws) (inj : K.InjectiveParts) {m : ℕ} {y : Fin m → ℕ}
    (hb : block M n y b) : Located M n y := by
  cases m with
  | zero => exact False.elim hb
  | succ m =>
    obtain ⟨v,_,mark,sub,tag⟩ := (r m y b).mp hb
    exact ⟨v,((P v).on_subtuple laws inj mark sub tag).1⟩

theorem same (t : TreeLevel M n) (laws : K.Laws) (inj : K.InjectiveParts) :
    numbered M n u X ↔ (P u).marks X := by
  constructor
  · rintro ⟨m,c,y,hy,hc,rfl⟩
    cases m with
    | zero => exact False.elim hc
    | succ m =>
      obtain ⟨v,_,mark,sub,tag⟩ := (r m y c).mp hc
      obtain ⟨hv,h⟩ := (P v).on_subtuple laws inj mark sub tag
      obtain rfl := items_same_owner t hy hv 0
      exact h
  · intro mark
    obtain ⟨m,c,y,hy,rfl,tag⟩ := (P u).bears laws mark
    exact ⟨_,c,y,hy,(r m y c).mpr ⟨u,_,mark,fun i =>
      (full_image _ _).mpr ⟨i,rfl⟩,tag⟩,rfl⟩

theorem same_code (t : TreeLevel M n) (mark : (P u).marks X) :
    restrictCode (tags M n) X = restrictCode (P u).s X := by
  funext l y b
  let z : Fin (l+1) → ℕ := Subtype.val ∘ y
  have sub (i) : z i ∈ X := (y i).property
  apply propext
  change block M n z b ↔ (P u).s l z b
  rw [r l z b]
  refine ⟨?_,fun tag => ⟨u,X,mark,sub,tag⟩⟩
  rintro ⟨v,Y,hv,sv,tag⟩
  have eq := t.2.2.2.2.1 (z 0) u v
    ((P u).valid.internal X mark _ (sub 0))
    ((P v).valid.internal Y hv _ (sv 0))
  subst v
  exact tag

theorem decorated (t : TreeLevel M n) (laws : K.Laws) (inj : K.InjectiveParts) (u : ℕ) :
    Decorated (K.diagrams n ℕ) (P u).q.D (numbered M n u) (tags M n) := by
  have valid := (P u).valid
  have same (X) : numbered M n u X ↔ (P u).marks X := r.same t laws inj
  rw [show numbered M n u = (P u).marks from funext fun X => propext (same X)]
  refine ⟨valid.internal,valid.nonempty,?_,?_,?_,valid.strong⟩
  · intro X mark
    have en := valid.entry X mark
    constructor <;> simp only [r.same_code t mark]
    · exact en.allowed
    · exact en.empty
    · exact en.inside
    · exact en.extensive
    · exact en.intermediate
  · intro X mark
    rw [r.same_code t mark]
    exact valid.parts X mark
  · intro X mark
    rw [r.same_code t mark]
    exact valid.canonical X mark

theorem blocks (t : TreeLevel M n) (laws : K.Exact) (inj : K.InjectiveParts)
    (domain : ∀ k d, Domain M n k d) : K.Blocks M n :=
  (blocks_iff t laws).mpr ⟨domain,fun _ _ _ => r.located laws.toLaws inj,
    fun u => ⟨_,r.decorated t laws.toLaws inj u⟩⟩

end Interprets

theorem exists_reading (h : K.Blocks M n) (t : TreeLevel M n) (laws : K.Laws) :
    ∃ P : ∀ u, K.Reading M n u, Interprets P := by
  choose q valid using h.fibres t laws
  let P (u) : K.Reading M n u := ⟨q u,numbered M n u,tags M n,valid u⟩
  refine ⟨P,?_⟩
  intro k x b
  constructor
  · intro hb
    obtain ⟨u,hx⟩ := h.located hb
    exact ⟨u,univ.image x,⟨_,b,x,hx,hb,rfl⟩,
      fun i => (full_image x _).mpr ⟨i,rfl⟩,hb⟩
  · exact fun ⟨_,_,_,_,h⟩ => h

/-- A first-order block model is equivalent to an interpretation from
decorated fibres and counts confined to correctly sorted tuples. -/
theorem iff_blocks (t : TreeLevel M n) (laws : K.Exact) (inj : K.InjectiveParts) :
    K.Blocks M n ↔ (∀ k d, Domain M n k d) ∧
      ∃ P : ∀ u, K.Reading M n u, Interprets P :=
  ⟨fun h => ⟨h.2.1,exists_reading h t laws.toLaws⟩,
    fun ⟨dom,_,r⟩ => r.blocks t laws inj dom⟩

end Reading
end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.Reading.iff_blocks

