/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Relabel
import Transfer.Glue

/-!
# Recovering isomorphism from finite lists

An isomorphism of decorated diagrams gives one identification of each
finite list with the corresponding list. Commutativity on inclusions
forces one global identification, including on incomparable vertices.
-/
namespace Transfer.Normal.Admission
open Lift Relational
universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}
  {V W : Type} [SemilatticeSup V] [SemilatticeSup W]

/-- Values of f v outside the finite list at v have no significance. -/
structure LocalIso (X : Chart V ℕ) (Y : Chart W ℕ)
    (x y : models σ) where
  j : V ≃ W
  order : ∀ u v, u ≤ v ↔ j u ≤ j v
  f : V → ℕ → ℕ
  lists : ∀ v, (X.labels v).map (f v) = Y.labels (j v)
  inj : ∀ v a b, a ∈ X.labels v → b ∈ X.labels v → f v a = f v b → a = b
  commute : ∀ v w, v ≤ w → ∀ a ∈ X.labels v, f v a = f w a
  base : ∀ v n (r : R n) (t : Fin n → ℕ), (∀ i, t i ∈ X.labels v) →
    (read x.val n r t ↔ read y.val n r (f v ∘ t))
  expanded : ∀ v n (r : Name σ n) (t : Fin n → ℕ), (∀ i, t i ∈ X.labels v) →
    (expand σ (read x.val) n r t ↔ expand σ (read y.val) n r (f v ∘ t))

namespace LocalIso
variable {X : Chart V ℕ} {Y : Chart W ℕ} {x y : models σ} (e : LocalIso X Y x y)

noncomputable def globalMap (a : ℕ) := e.f (X.cover a).choose a

theorem restrict (v : V) (a : ℕ) (h : a ∈ X.labels v) : e.globalMap a = e.f v a := by
  let w := (X.cover a).choose
  exact (e.commute w (w ⊔ v) le_sup_left a (X.cover a).choose_spec).trans
    (e.commute v (w ⊔ v) le_sup_right a h).symm

theorem bijective : Function.Bijective e.globalMap := by
  constructor
  · intro a b h
    obtain ⟨v,hv⟩ := X.cover a
    obtain ⟨w,hw⟩ := X.cover b
    have ha := X.mono (show v ≤ v ⊔ w from le_sup_left) a hv
    have hb := X.mono (show w ≤ v ⊔ w from le_sup_right) b hw
    rw [e.restrict _ _ ha,e.restrict _ _ hb] at h
    exact e.inj _ a b ha hb h
  · intro b
    obtain ⟨w,hw⟩ := Y.cover b
    obtain ⟨v,rfl⟩ := e.j.surjective w
    rw [← e.lists] at hw
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hw
    exact ⟨a,(e.restrict v a ha).trans eq⟩

theorem all_relations [Infinite V] (n : ℕ) (r : R n) (t : Fin n → ℕ) :
    read x.val n r t ↔ read y.val n r (e.globalMap ∘ t) := by
  obtain ⟨v,hv⟩ := cover_finite (D := fun i => {a | a ∈ X.labels i})
    (fun _ _ h _ ha => X.mono h _ ha) X.cover (Set.finite_range t)
  have h (i : Fin n) : t i ∈ X.labels v := hv (Set.mem_range_self i)
  have eq : e.globalMap ∘ t = e.f v ∘ t := funext fun i => e.restrict v _ (h i)
  rw [eq]
  exact e.base v n r t h

theorem reflect [Infinite V] (d : LocalIso X Y x y) : (Relational.iso σ).r x y :=
  ⟨Equiv.ofBijective d.globalMap d.bijective,d.all_relations⟩

end LocalIso

/-- Any isomorphism of the decoded models lifts. In the other direction
an identification given separately on each list already suffices. -/
theorem diagram_iff [Infinite V] [Infinite W] [Countable V] [Countable W]
    {X : Chart V ℕ} {Y : Chart W ℕ} {x y : models σ}
    (hx : Valid (expand σ (read x.val)) c X) (hy : Valid (expand σ (read y.val)) c Y) :
    Nonempty (LocalIso X Y x y) ↔ (Relational.iso σ).r x y := by
  constructor
  · rintro ⟨d⟩
    exact d.reflect
  · intro h
    obtain ⟨f,j,hf,hj,hl⟩ := lift_models h hx hy
    exact ⟨⟨j,hj,fun _ => f,hl,fun _ _ _ _ _ he => f.injective he,fun _ _ _ _ _ => rfl,
      fun _ n r t _ => hf n r t,fun _ n r t _ => expand_preserves σ hf n r t⟩⟩

/-- A countable infinite diagram with natural-number labels. The order
on the vertices is included since there is no preferred enumeration. -/
structure Representation (c : Codes σ) (x : models σ) where
  order : SemilatticeSup ℕ
  chart : @Chart ℕ ℕ order
  valid : @Valid ℕ ℕ R σ (expand σ (read x.val)) c order chart

theorem represent (c : Codes σ) (x : models σ) : Nonempty (Representation c x) := by
  obtain ⟨s,X,hX⟩ := Glue.present c (read x.val) x.property
  exact ⟨⟨s,X,hX⟩⟩

def Representation.Matches {x y : models σ}
    (P : Representation c x) (Q : Representation c y) : Prop :=
  Nonempty (@LocalIso R σ ℕ ℕ P.order Q.order P.chart Q.chart x y)

theorem Representation.matches_iff {x y : models σ}
    (P : Representation c x) (Q : Representation c y) :
    P.Matches Q ↔ (Relational.iso σ).r x y :=
  @diagram_iff R σ c ℕ ℕ P.order Q.order inferInstance inferInstance
    inferInstance inferInstance P.chart Q.chart x y P.valid Q.valid

end Transfer.Normal.Admission

#print axioms Transfer.Normal.Admission.represent
#print axioms Transfer.Normal.Admission.Representation.matches_iff

#print axioms Transfer.Normal.Admission.diagram_iff
