/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.OrderTheory
import Transfer.Predimension

/-!
# First-order strength and strong closure

The formulas use only the table for d, the owner graph and equality.
They have fixed arities, and the bounds on extra points follow from the
growth inequality. The interpretation theorem is uniform in the size of
the ambient node.
-/
namespace Transfer.Concrete

open FO Predimension Finset
open scoped Classical
noncomputable section

variable {n N u k m : ℕ} {M : Model} {α : Type}

def Items (M : Model) (n u : ℕ) {k : ℕ} (x : Fin k → ℕ) :=
  (∀ i, owner M n (x i) u) ∧ ∀ i j, x i = x j → i = j

def val (M : Model) (n : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ → Prop
  | 0, _, d => d = 0
  | k+1, x, d => atom M (.count n k d) x

def inside {k m : ℕ} (x : Fin k → ℕ) (y : Fin m → ℕ) : Prop :=
  ∀ i, ∃ j, x i = y j

def Smaller (M : Model) (n N : ℕ) {k m : ℕ} (x : Fin k → ℕ) (y : Fin m → ℕ) : Prop :=
  ∃ a : Fin (N*k+1), ∃ b : Fin (N*m+1), val M n x a ∧ val M n y b ∧ a.val-k < b.val-m

def Strong (M : Model) (n N u : ℕ) {k : ℕ} (x : Fin k → ℕ) : Prop :=
  Items M n u x ∧
  ∀ m : Fin (2 ^ (N*k)), ∀ y : Fin m.val → ℕ,
    Items M n u y → inside x y → k < m.val → Smaller M n N x y

def Closure (M : Model) (n N u : ℕ) {k m : ℕ} (x : Fin k → ℕ) (z : Fin m → ℕ) : Prop :=
  Items M n u x ∧ inside x z ∧ Strong M n N u z ∧
  ∀ r : Fin (m+1), ∀ y : Fin r.val → ℕ,
    inside x y → inside y z → Strong M n N u y → inside z y

theorem items_def (n : ℕ) (a : α) (x : Fin k → α) :
    Def (fun (M : Model) v => Items M n (v a) (v ∘ x)) := by
  unfold Items
  apply Def.and
  · apply Def.allFin
    intro i
    exact owner_def n (x i) a
  · apply Def.allFin
    intro i
    apply Def.allFin
    intro j
    exact (Def.var (x i) (x j)).imp (Def.const _)

theorem val_def (n : ℕ) (x : Fin k → α) (d : ℕ) :
    Def (fun (M : Model) v => val M n (v ∘ x) d) := by
  cases k with
  | zero => exact Def.const (d = 0)
  | succ k => exact atom_def (.count n k d) x

theorem inside_def (x : Fin k → α) (y : Fin m → α) :
    Def (fun (_ : Model) v => inside (v ∘ x) (v ∘ y)) := by
  unfold inside
  apply Def.allFin
  intro i
  apply Def.exFin
  intro j
  exact Def.var (x i) (y j)

theorem smaller_def (n N : ℕ) (x : Fin k → α) (y : Fin m → α) :
    Def (fun (M : Model) v => Smaller M n N (v ∘ x) (v ∘ y)) := by
  unfold Smaller
  apply Def.exFin
  intro a
  apply Def.exFin
  intro b
  exact (val_def n x a).and ((val_def n y b).and (Def.const _))

theorem strong_def (n N : ℕ) (a : α) (x : Fin k → α) :
    Def (fun (M : Model) v => Strong M n N (v a) (v ∘ x)) := by
  unfold Strong
  apply Def.and (items_def n a x)
  apply Def.allFin
  intro m
  apply Def.allTuple
  let y : Fin m.val → α ⊕ Fin m.val := Sum.inr
  let z : Fin k → α ⊕ Fin m.val := Sum.inl ∘ x
  exact (items_def n (Sum.inl a) y).imp ((inside_def z y).imp
    ((Def.const (k < m.val)).imp (smaller_def n N z y)))

theorem closure_def (n N : ℕ) (a : α) (x : Fin k → α) (z : Fin m → α) :
    Def (fun (M : Model) v => Closure M n N (v a) (v ∘ x) (v ∘ z)) := by
  unfold Closure
  apply Def.and (items_def n a x)
  apply Def.and (inside_def x z)
  apply Def.and (strong_def n N a z)
  apply Def.allFin
  intro r
  apply Def.allTuple
  let y : Fin r.val → α ⊕ Fin r.val := Sum.inr
  let x' : Fin k → α ⊕ Fin r.val := Sum.inl ∘ x
  let z' : Fin m → α ⊕ Fin r.val := Sum.inl ∘ z
  exact (inside_def x' y).imp ((inside_def y z').imp
    ((strong_def n N (Sum.inl a) y).imp (inside_def z' y)))

variable {V : Type}

/-- A table for one fiber. Values on tuples with repeated entries are
irrelevant to the strength and closure tests. -/
structure Fiber (M : Model) (n N u : ℕ) (D : Node V N) where
  f : V ↪ ℕ
  mem : ∀ a, owner M n (f a) u
  covers : ∀ x, owner M n x u → ∃ a, f a = x
  table : ∀ {k} (x : Fin k → ℕ), Items M n u x → ∀ A : Finset V,
    A.map f = univ.image x → ∀ d, val M n x d ↔ D.d A = d

namespace Fiber

variable {D : Node V N} (p : Fiber M n N u D)

structure Lists (x : Fin k → ℕ) (A : Finset V) : Prop where
  items : Items M n u x
  range : A.map p.f = univ.image x

variable {p} {x : Fin k → ℕ} {z : Fin m → ℕ} {A B : Finset V}

theorem Lists.card (h : p.Lists x A) : A.card = k := by
  rw [← card_map (f := p.f),h.range,card_image_of_injective _ h.items.2]
  simp

theorem Lists.subset (h : p.Lists x A) (g : p.Lists z B) :
    inside x z ↔ A ⊆ B := by
  constructor
  · intro e a ha
    have ha' : p.f a ∈ A.map p.f := mem_map.mpr ⟨a,ha,rfl⟩
    rw [h.range] at ha'
    obtain ⟨i,_,hi⟩ := mem_image.mp ha'
    obtain ⟨j,hj⟩ := e i
    have hb : p.f a ∈ B.map p.f := by
      rw [g.range]
      exact mem_image.mpr ⟨j,mem_univ _,hj.symm.trans hi⟩
    obtain ⟨b,hb,eq⟩ := mem_map.mp hb
    exact p.f.injective eq ▸ hb
  · intro e i
    have hi : x i ∈ A.map p.f := by
      rw [h.range]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨a,ha,eq⟩ := mem_map.mp hi
    have hb : x i ∈ B.map p.f := mem_map.mpr ⟨a,e ha,eq⟩
    rw [g.range] at hb
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact ⟨j,hj.symm⟩

theorem name (p : Fiber M n N u D) (A : Finset V) : ∃ x : Fin A.card → ℕ, p.Lists x A := by
  let x := fun i => p.f (A.equivFin.symm i).val
  refine ⟨x,⟨fun i => p.mem _,?_⟩,?_⟩
  · intro i j he
    exact A.equivFin.symm.injective (Subtype.ext (p.f.injective he))
  · ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
      exact mem_image.mpr ⟨A.equivFin ⟨a,ha⟩,mem_univ _,by simp [x]⟩
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_map.mpr ⟨_,(A.equivFin.symm i).property,rfl⟩

variable [DecidableEq V]

theorem represented (p : Fiber M n N u D) (hx : Items M n u x) : ∃ A, p.Lists x A := by
  choose a ha using fun i => p.covers _ (hx.1 i)
  refine ⟨univ.image a,hx,?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨i,mem_univ _,(ha i).symm⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_map.mpr ⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,ha i⟩

omit [DecidableEq V] in
theorem Lists.smaller (h : p.Lists x A) (g : p.Lists z B) :
    Smaller M n N x z ↔ D.δ A < D.δ B := by
  constructor
  · rintro ⟨a,b,ha,hb,lt⟩
    rw [Node.δ,Node.δ,(p.table x h.items A h.range _).mp ha,
        (p.table z g.items B g.range _).mp hb,h.card,g.card]
    exact lt
  · intro lt
    have ea : D.d A ≤ N*k := h.card ▸ D.d_upper A
    have eb : D.d B ≤ N*m := g.card ▸ D.d_upper B
    refine ⟨⟨_,Nat.lt_succ_of_le ea⟩,⟨_,Nat.lt_succ_of_le eb⟩,
      (p.table x h.items A h.range _).mpr rfl,(p.table z g.items B g.range _).mpr rfl,?_⟩
    unfold Node.δ at lt
    rwa [h.card,g.card] at lt

theorem Lists.strong (h : p.Lists x A) : Strong M n N u x ↔ D.data.Strong A := by
  constructor
  · intro hs
    rw [D.strength_test]
    intro Y ha ne bound
    obtain ⟨y,hy⟩ := p.name Y
    have lt : k < Y.card := h.card ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha,ne⟩)
    rw [h.card] at bound
    have pos : 0 < 2^(N*k) := Nat.two_pow_pos _
    exact (h.smaller hy).mp (hs.2 ⟨Y.card,by omega⟩ y hy.items ((h.subset hy).mpr ha) lt)
  · intro hs
    refine ⟨h.items,?_⟩
    intro r y hy sub lt
    obtain ⟨Y,hY⟩ := p.represented hy
    apply (h.smaller hY).mpr
    apply hs Y ((h.subset hY).mp sub)
    intro eq
    exact (ne_of_lt lt) (h.card.symm.trans ((congrArg Finset.card eq).trans hY.card))

theorem Lists.closure (h : p.Lists x A) (g : p.Lists z B) :
    Closure M n N u x z ↔ D.data.IsClosure A B := by
  rw [D.data.closure_test]
  constructor
  · rintro ⟨_,sub,hb,minimal⟩
    refine ⟨(h.subset g).mp sub,g.strong.mp hb,?_⟩
    intro Y h₁ h₂ hy
    obtain ⟨y,hY⟩ := p.name Y
    have bound : Y.card ≤ m := g.card ▸ card_le_card (show Y ⊆ B from h₂)
    have incl := minimal ⟨Y.card,Nat.lt_succ_of_le bound⟩ y
      ((h.subset hY).mpr h₁) ((hY.subset g).mpr h₂) (hY.strong.mpr hy)
    exact Subset.antisymm h₂ ((g.subset hY).mp incl)
  · rintro ⟨sub,hb,minimal⟩
    refine ⟨h.items,(h.subset g).mpr sub,g.strong.mpr hb,?_⟩
    intro r y h₁ h₂ hy
    obtain ⟨Y,hY⟩ := p.represented hy.1
    have eq := minimal Y ((h.subset hY).mp h₁) ((hY.subset g).mp h₂) (hY.strong.mp hy)
    exact (g.subset hY).mpr (eq ▸ Subset.rfl)

end Fiber
end
end Transfer.Concrete

#print axioms Transfer.Concrete.closure_def
#print axioms Transfer.Concrete.Fiber.Lists.closure


/-!
# A finitary axiom scheme for the numerical node

On a tuple of k representatives the function d takes values in
{0,...,N*k}. Enumerate the finitely many candidate tables and check
the growth and representation conditions on each table externally.
No auxiliary symbols or arithmetic are added to the object language.
The proof also treats the empty tuple and empty fibers.
-/
namespace Transfer.Concrete

open FO Predimension Finset
open scoped Classical
noncomputable section

namespace Numerical
variable {k m N n u : ℕ} {α V : Type} {M : Model}

abbrev Profile (N k : ℕ) := Finset (Fin k) → Fin (N*k+1)

def Valid (p : Profile N k) : Prop :=
  (∀ A, A.card ≤ (p A).val ∧ A.card + 1 ≤ 2 ^ ((p A).val - A.card)) ∧
  ∃ (T : Type) (_ : DecidableEq T) (s : Fin k → Finset T),
    (∀ i, (s i).card ≤ N) ∧ ∀ A, (p A).val = (A.biUnion s).card

def Same (x : Fin k → ℕ) (A : Finset (Fin k)) (y : Fin m → ℕ) : Prop :=
  (∀ i, ∃ j, j ∈ A ∧ x j = y i) ∧ (∀ j, j ∈ A → ∃ i, y i = x j)

def Fits (M : Model) (n u : ℕ) (x : Fin k → ℕ) (p : Profile N k) : Prop :=
  ∀ A : Finset (Fin k), ∀ y : Fin A.card → ℕ, Items M n u y → Same x A y →
    ∀ d : Fin (N*k+1), (val M n y d.val ↔ (p A).val = d.val)

def Local (M : Model) (n N u k : ℕ) : Prop :=
  ∀ x : Fin k → ℕ, Items M n u x → ∃ p : Profile N k, Valid p ∧ Fits M n u x p

def Bounded (M : Model) (n N u k d : ℕ) : Prop :=
  ∀ x : Fin k → ℕ, Items M n u x → val M n x d → d ≤ N*k

def Laws (M : Model) (n N u : ℕ) : Prop :=
  (∀ k, Local M n N u k) ∧ ∀ k d, Bounded M n N u k d

theorem same_def (x : Fin k → α) (A : Finset (Fin k)) (y : Fin m → α) :
    Def (fun (_ : Model) v => Same (v ∘ x) A (v ∘ y)) := by
  unfold Same
  apply Def.and
  · apply Def.allFin
    intro i
    apply Def.exFin
    intro j
    exact (Def.const (j ∈ A)).and (Def.var (x j) (y i))
  · apply Def.allFin
    intro j
    apply Def.imp (Def.const (j ∈ A))
    apply Def.exFin
    intro i
    exact Def.var (y i) (x j)

theorem fits_def (n : ℕ) (a : α) (x : Fin k → α) (p : Profile N k) :
    Def (fun (M : Model) v => Fits M n (v a) (v ∘ x) p) := by
  unfold Fits
  apply Def.allFin
  intro A
  apply Def.allTuple
  let y : Fin A.card → α ⊕ Fin A.card := Sum.inr
  apply Def.imp (items_def n (Sum.inl a) y)
  apply Def.imp (same_def (Sum.inl ∘ x) A y)
  apply Def.allFin
  intro d
  exact (val_def n y d).iff (Def.const _)

theorem local_def (n N k : ℕ) (a : α) :
    Def (fun (M : Model) v => Local M n N (v a) k) := by
  unfold Local
  apply Def.allTuple
  let x : Fin k → α ⊕ Fin k := Sum.inr
  apply Def.imp (items_def n (Sum.inl a) x)
  apply Def.exFin
  intro p
  exact (Def.const _).and (fits_def n (Sum.inl a) x p)

theorem bounded_def (n N k d : ℕ) (a : α) :
    Def (fun (M : Model) v => Bounded M n N (v a) k d) := by
  unfold Bounded
  apply Def.allTuple
  let x : Fin k → α ⊕ Fin k := Sum.inr
  exact (items_def n (Sum.inl a) x).imp ((val_def n x d).imp (Def.const _))

theorem elementary (n N : ℕ) : Elementary (fun M => ∀ u, Laws M n N u) := by
  have h : Elementary (fun M => (∀ k u, Local M n N u k) ∧
      ∀ k d u, Bounded M n N u k d) := by
    apply Elementary.and
    · apply Elementary.scheme
      intro k
      apply Def.sentence
      apply Def.all
      exact local_def n N k (Sum.inr () : Empty ⊕ Unit)
    · apply Elementary.scheme
      intro k
      apply Elementary.scheme
      intro d
      apply Def.sentence
      apply Def.all
      exact bounded_def n N k d (Sum.inr () : Empty ⊕ Unit)
  exact h.congr (fun _ => ⟨fun ⟨l,b⟩ u => ⟨fun k => l k u,fun k d => b k d u⟩,
    fun h => ⟨fun k u => (h u).1 k,fun k d u => (h u).2 k d⟩⟩)

theorem same_iff (x : Fin k → ℕ) (A : Finset (Fin k)) (y : Fin m → ℕ) :
    Same x A y ↔ A.image x = univ.image y := by
  constructor
  · rintro ⟨l,r⟩
    apply Subset.antisymm
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj⟩ := r i hi
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr (l i)
  · intro e
    constructor
    · intro i
      apply mem_image.mp
      rw [e]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · intro j hj
      have h : x j ∈ univ.image y := e ▸ mem_image.mpr ⟨j,hj,rfl⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨i,hi⟩



def coord (E : Finset V) : Fin E.card ↪ V :=
  E.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem coord_eq (E : Finset V) : univ.map (coord E) = E := by
  ext a
  constructor
  · intro ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    exact (E.equivFin.symm j).property
  · intro ha
    exact mem_map.mpr ⟨E.equivFin ⟨a,ha⟩,mem_univ _,by
      change (E.equivFin.symm (E.equivFin ⟨a,ha⟩)).val = a
      rw [Equiv.symm_apply_apply]⟩

theorem map_eq (f : V ↪ ℕ) (e : Fin k ↪ V) (A : Finset (Fin k)) :
    (A.map e).map f = A.image (f ∘ e) := by
  rw [map_map,map_eq_image]
  rfl

theorem coords {f : V ↪ ℕ} (h : ∀ a, owner M n (f a) u) (E : Finset V) :
    Items M n u (f ∘ coord E) := by
  exact ⟨fun _ => h _,fun _ _ e => (coord E).injective (f.injective e)⟩

def Reads (M : Model) (n u : ℕ) (f : V ↪ ℕ) (E : Finset V) (a : ℕ) : Prop :=
  ∀ ⦃k⦄ (x : Fin k → ℕ), Items M n u x → E.map f = univ.image x → ∀ d, (val M n x d ↔ a = d)

theorem Reads.unique {f : V ↪ ℕ} {E : Finset V} {a b}
    (h : ∀ v, owner M n (f v) u) (ha : Reads M n u f E a) (hb : Reads M n u f E b) :
    a = b := by
  have hx := coords h E
  have eq := map_eq f (coord E) univ
  rw [coord_eq] at eq
  exact (ha _ hx eq _).mp ((hb _ hx eq _).mpr rfl)

theorem read_all {f : V ↪ ℕ} (h : Laws M n N u) (hf : ∀ a, owner M n (f a) u)
    (E : Finset V) :
    ∃ p : Profile N E.card, Valid p ∧
      ∀ A, Reads M n u f (A.map (coord E)) (p A).val := by
  obtain ⟨p,hp,fit⟩ := h.1 _ _ (coords hf E)
  refine ⟨p,hp,?_⟩
  intro A k y hy eq d
  have card : A.card = k := by
    have hc := congrArg Finset.card eq
    simpa [card_image_of_injective _ (show Function.Injective y from hy.2)] using hc
  subst k
  rw [map_eq] at eq
  have ha := (same_iff _ _ _).mpr eq
  by_cases bound : d ≤ N * E.card
  · exact fit A y hy ha ⟨d,Nat.lt_succ_of_le bound⟩
  · have le : N * A.card ≤ N * E.card :=
      Nat.mul_le_mul_left N (by simpa using card_le_univ A)
    exact iff_of_false (fun he => bound ((h.2 _ d y hy he).trans le))
      (fun he => bound (he ▸ Nat.le_of_lt_succ (p A).isLt))

theorem complete_table {f : V ↪ ℕ} (h : Laws M n N u) (hf : ∀ a, owner M n (f a) u) :
    ∃ d : Finset V → ℕ, ∀ E, Reads M n u f E (d E) := by
  have result (E : Finset V) : ∃ a, Reads M n u f E a := by
    obtain ⟨p,_,hp⟩ := read_all h hf E
    have he := hp univ
    rw [coord_eq] at he
    exact ⟨(p univ).val,he⟩
  exact ⟨fun E => (result E).choose,fun E => (result E).choose_spec⟩

theorem profile_eq {f : V ↪ ℕ} (h : Laws M n N u) (hf : ∀ a, owner M n (f a) u)
    {d : Finset V → ℕ} (hd : ∀ E, Reads M n u f E (d E)) (E : Finset V) :
    ∃ p : Profile N E.card, Valid p ∧ ∀ A, d (A.map (coord E)) = (p A).val := by
  obtain ⟨p,v,hp⟩ := read_all h hf E
  exact ⟨p,v,fun A => Reads.unique hf (hd _) (hp A)⟩

theorem restrict_union {T : Type} [DecidableEq T] {e : Fin k ↪ V}
    {S : V → Finset T} {s : Fin k → Finset T} (a : ∀ i, S (e i) = s i)
    (A : Finset (Fin k)) : (A.map e).biUnion S = A.biUnion s := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_biUnion.mpr ⟨i,hi,by rwa [← a]⟩
  · intro h
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨e i,mem_map.mpr ⟨_,hi,rfl⟩,by rwa [a]⟩

variable [DecidableEq V]

theorem is_node {f : V ↪ ℕ} (h : Laws M n N u) (hf : ∀ a, owner M n (f a) u)
    (surj : ∀ x, owner M n x u → ∃ a, f a = x) :
    ∃ D : Node V N, Nonempty (Fiber M n N u D) := by
  obtain ⟨d,hd⟩ := complete_table h hf
  suffices H : ∃ D : Node V N, D.d = d by
    obtain ⟨D,rfl⟩ := H
    exact ⟨D,⟨⟨f,hf,surj,fun x hx E e => hd E x hx e⟩⟩⟩
  refine ⟨⟨d,?_,?_⟩,rfl⟩
  · intro E
    obtain ⟨p,⟨_,⟨T,inst,s,bound,r⟩⟩,eq⟩ := profile_eq h hf hd E
    let S : V → Finset T := fun x => if hx : x ∈ E then s (E.equivFin ⟨x,hx⟩) else ∅
    have agree (i) : S (coord E i) = s i := by
      change S (E.equivFin.symm i).val = s i
      dsimp only [S]
      rw [dite_eq_left (E.equivFin.symm i).property]
      simp
    refine ⟨T,inst,S,?_,?_⟩
    · intro x hx
      unfold S
      rw [dite_eq_left hx]
      exact bound _
    intro X hx
    let A := univ.filter (fun i => coord E i ∈ X)
    have e : A.map (coord E) = X := by
      ext x
      constructor
      · intro H
        obtain ⟨i,hi,rfl⟩ := mem_map.mp H
        exact (mem_filter.mp hi).2
      · intro H
        have xE := hx H
        rw [← coord_eq E] at xE
        obtain ⟨i,_,rfl⟩ := mem_map.mp xE
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,H⟩,rfl⟩
    rw [← e,eq,restrict_union agree,r]
  · intro X
    obtain ⟨p,⟨g,_⟩,eq⟩ := profile_eq h hf hd X
    have hx := eq univ
    rw [coord_eq] at hx
    rw [hx]
    simpa using g univ

theorem laws {D : Node V N} (p : Fiber M n N u D) : Laws M n N u := by
  constructor
  · intro k x hx
    choose a ha using fun i => p.covers _ (hx.1 i)
    let e : Fin k ↪ V := ⟨a,fun i j hij =>
      hx.2 i j ((ha i).symm.trans ((congrArg p.f hij).trans (ha j)))⟩
    have he : p.f ∘ e = x := funext ha
    have bound (A : Finset (Fin k)) : D.d (A.map e) ≤ N*k := by
      apply (D.d_upper _).trans
      rw [card_map]
      exact Nat.mul_le_mul_left _ (by simpa using card_le_univ A)
    let q : Profile N k := fun A => ⟨_,Nat.lt_succ_of_le (bound A)⟩
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro A
      simpa only [card_map] using D.growth (A.map e)
    · obtain ⟨T,inst,S,sz,rep⟩ := D.symbols (univ.map e)
      refine ⟨T,inst,S ∘ e,fun i => sz (e i) (mem_map.mpr ⟨i,mem_univ i,rfl⟩),?_⟩
      intro A
      change D.d (A.map e) = _
      rw [rep _ (map_subset_map.mpr (subset_univ _))]
      exact congrArg Finset.card (restrict_union (S := S) (e := e) (s := S ∘ e)
        (fun _ => rfl) A)
    · intro A y hy same d
      have eq := map_eq p.f e A
      rw [he,(same_iff _ _ _).mp same] at eq
      exact p.table y hy (A.map e) eq _
  · intro k d x hx v
    obtain ⟨A,hA⟩ := p.represented hx
    rw [← (p.table _ hx _ hA.range d).mp v,← hA.card]
    exact D.d_upper _

/-- Exact axiomatization on the fiber of an arbitrary owner map. -/
theorem laws_iff :
    Laws M n N u ↔ ∃ D : Node {a : ℕ // owner M n a u} N,
      Nonempty (Fiber M n N u D) :=
  ⟨fun h => is_node (f := Function.Embedding.subtype _) h
    (fun x => x.property) (fun x hx => ⟨⟨x,hx⟩,rfl⟩),
    fun ⟨_,⟨p⟩⟩ => laws p⟩

end Numerical
end
end Transfer.Concrete

#print axioms Transfer.Concrete.Numerical.elementary
#print axioms Transfer.Concrete.Numerical.laws_iff
