/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BlockTest

/-!
# Closed copies and the extension scheme

The nodes and representatives have separate finite index sets. Parameters
are elements of the value order and include the named cuts through the
largest level. The order diagram is tested before the existential
quantifier for the larger copy. For each child we record the whole graph
on old representatives, including its undefined values. Tests for the
strong subsets still quantify over the ambient model.
-/

namespace Transfer.Concrete
open FO Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

structure Description where
  h : ℕ
  p : ℕ
  a : ℕ
  b : ℕ
  less : Fin p → Fin p → Prop
  cuts : Fin h → Fin p
  level : Fin a → ℕ
  par : Fin a → Fin a
  over : Fin b → Fin a
  image : Fin a → Fin b → Option (Fin b)
  size : ∀ k : Fin (b+1), (Fin k.val → Fin b) → ℕ
  labels : ∀ k : Fin (b+1), (Fin k.val → Fin b) → Finset ℕ
  time : ∀ k : Fin (b+1), (Fin k.val → Fin b) → Option (Fin p)

namespace Description
variable {α : Type} (D : Description)

def Parameters (M : Model) (t : Fin D.p → ℕ) : Prop :=
  Function.Injective t ∧ (∀ i, mem M .value (t i)) ∧
    (∀ i j, lt M (t i) (t j) ↔ D.less i j) ∧
    ∀ n, threshold M n.val (t (D.cuts n))

theorem inj_def {ι : Type} [Finite ι] (x : ι → α) :
    Def (fun (_ : Model) v => Function.Injective (v ∘ x)) := by
  have h : Def (fun (_ : Model) v => ∀ i j, v (x i) = v (x j) → i = j) := by
    apply Def.allFin
    intro i
    apply Def.allFin
    intro j
    exact (Def.var (x i) (x j)).imp (Def.const _)
  exact h.congr (fun _ _ => ⟨fun a _ _ => a _ _,fun a _ _ h => a h⟩)

theorem parameters_def (t : Fin D.p → α) :
    Def (fun (M : Model) v => D.Parameters M (v ∘ t)) := by
  unfold Parameters
  apply Def.and (inj_def t)
  apply Def.and
  · apply Def.allFin
    exact fun i => mem_def .value (t i)
  apply Def.and
  · apply Def.allFin
    intro i
    apply Def.allFin
    intro j
    exact (lt_def (t i) (t j)).iff (Def.const _)
  apply Def.allFin
  exact fun n => threshold_def n.val (t (D.cuts n))

abbrev Slots := Fin D.a ⊕ Fin D.b

def fibre (i : Fin D.a) : Finset (Fin D.b) := univ.filter fun r => D.over r = i

def Tree (M : Model) (x : D.Slots → ℕ) : Prop :=
  Function.Injective x ∧
  (∀ i, mem M (.node (D.level i)) (x (.inl i))) ∧
  (∀ i, 0 < D.level i → parent M (D.level i - 1) (x (.inl i)) (x (.inl (D.par i)))) ∧
  ∀ r, owner M (D.level (D.over r) - 1) (x (.inr r)) (x (.inl (D.over r)))

theorem tree_def (x : D.Slots → α) : Def (fun (M : Model) v => D.Tree M (v ∘ x)) := by
  unfold Tree
  apply Def.and (inj_def x)
  apply Def.and
  · apply Def.allFin
    exact fun i => mem_def (.node (D.level i)) (x (.inl i))
  apply Def.and
  · apply Def.allFin
    intro i
    exact (Def.const _).imp (parent_def (D.level i - 1) (x (.inl i)) (x (.inl (D.par i))))
  apply Def.allFin
  exact fun r => owner_def (D.level (D.over r) - 1) (x (.inr r)) (x (.inl (D.over r)))

def Images (M : Model) (x : D.Slots → ℕ) : Prop :=
  ∀ i, 2 ≤ D.level i → ∀ r t,
    edge M (D.level i-2) (x (.inl i)) (x (.inr r)) t ↔
      ∃ s, D.image i r = some s ∧ t = x (.inr s)

theorem images_def (x : D.Slots → α) :
    Def (fun (M : Model) v => D.Images M (v ∘ x)) := by
  unfold Images
  apply Def.allFin
  intro i
  apply Def.imp (Def.const _)
  apply Def.allFin
  intro r
  apply Def.all
  apply Def.iff (edge_def (D.level i-2) (Sum.inl (x (.inl i)))
    (Sum.inl (x (.inr r))) (Sum.inr ()))
  apply Def.exFin
  intro s
  exact (Def.const _).and (Def.var (Sum.inr ()) (Sum.inl (x (.inr s))))

def ClosedFibres (K : Menu) (M : Model) (x : D.Slots → ℕ) : Prop :=
  ∀ i, 0 < D.level i →
    Strong M (D.level i-1) (K.N (D.level i-1)) (x (.inl i))
      (x ∘ Sum.inr ∘ Numerical.coord (D.fibre i))

theorem closedFibres_def (K : Menu) (x : D.Slots → α) :
    Def (fun (M : Model) v => D.ClosedFibres K M (v ∘ x)) := by
  unfold ClosedFibres
  apply Def.allFin
  intro i
  exact (Def.const _).imp (strong_def (D.level i-1) (K.N (D.level i-1)) (x (.inl i))
      (x ∘ Sum.inr ∘ Numerical.coord (D.fibre i)))

def Row (K : Menu) (M : Model) (t : Fin D.p → ℕ) (x : D.Slots → ℕ)
    (n : ℕ) (k : Fin (D.b+1)) (r : Fin k.val → Fin D.b) : Prop :=
  let y := x ∘ Sum.inr ∘ r
  val M n y (D.size k r) ∧
    (∀ c : ↥(K.list n), block M n y c.val.2 ↔ c.val.2 ∈ D.labels k r) ∧
    ∀ s, deadline M n y s ↔ ∃ j, D.time k r = some j ∧ s = t j

theorem row_def (K : Menu) (t : Fin D.p → α) (x : D.Slots → α)
    (n : ℕ) (k : Fin (D.b+1)) (r : Fin k.val → Fin D.b) :
    Def (fun (M : Model) v => D.Row K M (v ∘ t) (v ∘ x) n k r) := by
  let y := x ∘ Sum.inr ∘ r
  unfold Row
  apply Def.and (val_def n y (D.size k r))
  apply Def.and
  · apply Def.allFin
    intro c
    exact (block_def n y c.val.2).iff (Def.const _)
  apply Def.all
  apply Def.iff (deadline_def n (Sum.inl ∘ y) (Sum.inr ()))
  apply Def.exFin
  intro j
  exact (Def.const _).and (Def.var (Sum.inr ()) (Sum.inl (t j)))

def Tables (K : Menu) (M : Model) (t : Fin D.p → ℕ) (x : D.Slots → ℕ) : Prop :=
  ∀ i (k : Fin (D.b+1)) (r : Fin k.val → Fin D.b),
    (0 < k.val ∧ Function.Injective r ∧ ∀ j, D.over (r j) = i) →
    D.Row K M t x (D.level i-1) k r

theorem tables_def (K : Menu) (t : Fin D.p → α) (x : D.Slots → α) :
    Def (fun (M : Model) v => D.Tables K M (v ∘ t) (v ∘ x)) := by
  unfold Tables
  apply Def.allFin
  intro i
  apply Def.allFin
  intro k
  apply Def.allFin
  intro r
  exact (Def.const _).imp (D.row_def K t x (D.level i-1) k r)

def Formed : Prop :=
  (∃ i, D.level i = 0) ∧ (∀ i, D.level i ≤ D.h) ∧
  (∀ i, 0 < D.level i → D.level (D.par i) + 1 = D.level i) ∧
  (∀ j, 0 < D.level (D.over j))

def Copy (K : Menu) (M : Model) (t : Fin D.p → ℕ) (x : D.Slots → ℕ) : Prop :=
  D.Formed ∧ D.Parameters M t ∧ D.Tree M x ∧ D.Images M x ∧
    D.ClosedFibres K M x ∧ D.Tables K M t x

theorem copy_def (K : Menu) (t : Fin D.p → α) (x : D.Slots → α) :
    Def (fun (M : Model) v => D.Copy K M (v ∘ t) (v ∘ x)) :=
  (Def.const D.Formed).and ((D.parameters_def t).and ((D.tree_def x).and
    ((D.images_def x).and ((D.closedFibres_def K x).and (D.tables_def K t x)))))

end Description

structure Request where
  P : Description
  Q : Description
  params : Fin P.p → Fin Q.p
  slots : P.Slots → Q.Slots

namespace Request
variable (J : Request) (K : Menu)

/-- Use the finite closed inclusions witnessed in models of the local
rules. There is no requirement to satisfy any extension axiom here. -/
def Possible : Prop :=
  ∃ (M : Model) (t : Fin J.Q.p → ℕ) (y : J.Q.Slots → ℕ), signature.Typed M ∧
    K.LocalTheory M ∧ J.Q.Copy K M t y ∧ J.P.Copy K M (t ∘ J.params) (y ∘ J.slots)

def Meets (M : Model) : Prop :=
  ∀ t, J.Q.Parameters M t → ∀ x, J.P.Copy K M (t ∘ J.params) x →
    ∃ y, J.Q.Copy K M t y ∧ ∀ i, y (J.slots i) = x i

theorem elementary : Elementary (J.Meets K) := by
  unfold Meets
  apply Def.sentence
  apply Def.allTuple
  let t : Fin J.Q.p → Empty ⊕ Fin J.Q.p := Sum.inr
  apply Def.imp (J.Q.parameters_def t)
  apply Def.allTuple
  let β := (Empty ⊕ Fin J.Q.p) ⊕ J.P.Slots
  let x : J.P.Slots → β := Sum.inr
  let t' : Fin J.Q.p → β := Sum.inl ∘ t
  apply Def.imp (J.P.copy_def K (t' ∘ J.params) x)
  apply Def.exTuple
  let y : J.Q.Slots → β ⊕ J.Q.Slots := Sum.inr
  apply Def.and (J.Q.copy_def K (Sum.inl ∘ t') y)
  apply Def.allFin
  exact fun i => Def.var (y (J.slots i)) (Sum.inl (x i))

end Request

namespace Menu
variable (K : Menu)

def Extensions (M : Model) := ∀ J : {J : Request // J.Possible K}, J.val.Meets K M

theorem extensions_elementary : Elementary K.Extensions := by
  apply Elementary.scheme
  exact fun J => J.val.elementary K

def Rules (M : Model) := K.LocalTheory M ∧ K.Extensions M

theorem rules_elementary : Elementary K.Rules :=
  K.localTheory_elementary.and K.extensions_elementary

/-- The sort axioms are included as a literal subset. -/
def theory : L.Theory := signature.axioms ∪ K.rules_elementary.choose

theorem typing : signature.axioms ⊆ K.theory := Set.subset_union_left

theorem models_iff (M : Model) :
    sat M K.theory ↔ signature.Typed M ∧ K.LocalTheory M ∧ K.Extensions M := by
  let : L.Structure ℕ := M
  change sat M K.theory ↔ signature.Typed M ∧ K.Rules M
  rw [← signature.typed_iff M, ← K.rules_elementary.choose_spec M]
  constructor
  · intro h
    exact ⟨⟨fun φ hφ => h.realize_of_mem φ (Or.inl hφ)⟩,
      ⟨fun φ hφ => h.realize_of_mem φ (Or.inr hφ)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun φ hφ => Or.elim hφ (a.realize_of_mem φ) (b.realize_of_mem φ)⟩

end Menu
end
end Transfer.Concrete
#print axioms Transfer.Concrete.Request.elementary
#print axioms Transfer.Concrete.Menu.models_iff

