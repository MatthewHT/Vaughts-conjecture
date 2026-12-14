/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseDescription

/-!
# Exact descriptions of finite closed selections

Closing an already selected family makes no change. Thus a given
closed selection, including either side of a partial isomorphism,
can be used as the domain of an extension request.
-/

namespace Transfer.Concrete
open Finset Predimension FO
open scoped Classical
noncomputable section
variable {M N : Model} {K : Menu} {w : ℕ → Prop} {Y R : Finset ℕ}

namespace LocalModel

structure Selection (h : LocalModel K M) (w : ℕ → Prop) (Y R : Finset ℕ) : Prop where
  tree : TreeSet M w Y
  root : ∃ u ∈ Y, mem M (.node 0) u
  here : ∀ a ∈ R, ∃ n u, u ∈ Y ∧ owner M n a u
  strong : ∀ u ∈ Y, ∀ n, Amalgam.Strong (h.col n u).D (R.filter (Owned M n u))
  closed : ∀ n u a b, u ∈ Y → a ∈ R → edge M n u a b → b ∈ R

variable {h : LocalModel K M}
namespace Selection
variable (p : h.Selection w Y R)
include p

theorem pool (n) : h.pool Y R n ⊆ R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    rw [h.pool_eq] at hx
    obtain ⟨u,hu,ex⟩ := mem_biUnion.mp hx
    have sub : (h.seed Y R n u).filter (Owned M n u) ⊆ R.filter (Owned M n u) := by
      intro b hb
      obtain ⟨hb,ho⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨?_,ho⟩
      cases n with
      | zero => exact hb
      | succ n =>
        change b ∈ R ∪ out M n u (h.pool Y R n) at hb
        rcases mem_union.mp hb with hb | hb
        · exact hb
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
        obtain ⟨ha,e⟩ := mem_filter.mp ha
        rw [dite_eq_left e]
        exact p.closed n u a _ hu (ih n (Nat.lt_succ_self _) ha) e.choose_spec
    have sub' := Amalgam.Closure.minimal (h.col n u).D
      (fun _ hz => (mem_filter.mp hz).2) sub (p.strong u hu n)
    exact (mem_filter.mp (sub' ex)).1

theorem fixed : h.pts Y R = R := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨n,_,hx⟩ := mem_biUnion.mp ha
    exact p.pool n hx
  · intro a ha
    obtain ⟨_,_,hu,e⟩ := p.here a ha
    exact h.include_seed hu e ha

theorem description (hw : Window w) {V : Finset ℕ} (hv : ∀ t ∈ V, mem M .value t) :
    ∃ D : Description, Within D w ∧ ∃ t x, D.Copy K M t x ∧
      (∀ s ∈ V, ∃ j, t j = s) ∧ (∀ a, a ∈ Y ∨ a ∈ R ↔ ∃ i, x i = a) := by
  obtain ⟨_,hu,e⟩ := p.root
  have q := h.describe (A := R) hw hv p.tree hu e
  rwa [p.fixed] at q

end Selection
end LocalModel

/-- A map of closed selections over a fixed map of orders. The graph
conditions impose no restrictions on arguments outside the selection. -/
structure Partial (K : Menu) (e : Scale M N w) (A : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b
  node : ∀ a ∈ A, ∀ n, mem M (.node n) a → mem N (.node n) (f a)
  par : ∀ a ∈ A, ∀ b ∈ A, ∀ n, parent M n a b → parent N n (f a) (f b)
  own : ∀ a ∈ A, ∀ b ∈ A, ∀ n, owner M n a b → owner N n (f a) (f b)
  images : ∀ a ∈ A, ∀ b ∈ A, ∀ n t,
    edge N n (f a) (f b) t ↔ ∃ s, edge M n a b s ∧ t = f s
  tables : ∀ n {k} (x : Fin k → ℕ), (∀ i, x i ∈ A) →
    (∀ d, val M n x d → val N n (f ∘ x) d) ∧
    (∀ b, block M n x b ↔ block N n (f ∘ x) b) ∧
    ∀ t, deadline N n (f ∘ x) t ↔ ∃ s, deadline M n x s ∧ t = e.f s
  strong : ∀ u ∈ A, ∀ n {k} (x : Fin k → ℕ), (∀ i, x i ∈ A) →
    (∀ a ∈ A, owner M n a u → ∃ i, x i = a) →
    Strong M n (K.N n) u x → Strong N n (K.N n) (f u) (f ∘ x)

namespace Partial

variable {e : Scale M N w} {A : Finset ℕ} {f : ℕ → ℕ}
  {D : Description} {t : Fin D.p → ℕ} {x : D.Slots → ℕ}

theorem fibre {u n a} (h : LocalModel K M) (q : D.Copy K M t x)
    (hx : ∀ a, a ∈ A ↔ ∃ i, x i = a) (ha : a ∈ A)
    (own : owner M n a (x (.inl u))) :
    ∃ i, (x ∘ Sum.inr ∘ Numerical.coord (D.fibre u)) i = a := by
  obtain ⟨j | j,rfl⟩ := (hx a).mp ha
  · have bad : SortId.node (D.level j) = .rep n :=
      h.ty.unique (q.2.2.1.2.1 j) (h.own own).1
    contradiction
  have old := q.2.2.1.2.2.2 j
  have eq := Sum.inl.inj (q.2.2.1.1 (h.unique old own).2)
  have hj : j ∈ D.fibre u := mem_filter.mpr ⟨mem_univ _,eq⟩
  rw [← Numerical.coord_eq (D.fibre u)] at hj
  obtain ⟨i,_,ei⟩ := mem_map.mp hj
  exact ⟨i,congrArg (x ∘ Sum.inr) ei⟩

theorem copy (p : Partial K e A f) (h : LocalModel K M) (sk : Skeleton N)
    (wd : Within D w) (q : D.Copy K M t x) (hx : ∀ a, a ∈ A ↔ ∃ i, x i = a) :
    D.Copy K N (e.f ∘ t) (f ∘ x) := by
  have memx (i) := (hx (x i)).mpr ⟨i,rfl⟩
  obtain ⟨tree,im,cl,tab⟩ := q.2.2
  refine ⟨q.1,e.move sk wd q.2.1,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j eq
    exact tree.1 (p.inj _ (memx i) _ (memx j) eq)
  · exact fun i => p.node _ (memx _) _ (tree.2.1 i)
  · exact fun i pos => p.par _ (memx _) _ (memx _) _ (tree.2.2.1 i pos)
  · exact fun j => p.own _ (memx _) _ (memx _) _ (tree.2.2.2 j)
  · intro i pos j v
    refine (p.images _ (memx (.inl i)) _ (memx (.inr j)) _ v).trans ?_
    constructor
    · rintro ⟨s,hg,rfl⟩
      obtain ⟨r,hr,rfl⟩ := (im i pos j s).mp hg
      exact ⟨r,hr,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨_,(im i pos j _).mpr ⟨r,hr,rfl⟩,rfl⟩
  · intro i pos
    exact p.strong _ (memx (.inl i)) _ (x ∘ Sum.inr ∘ Numerical.coord (D.fibre i))
      (fun j => memx _) (fun _ ha own => fibre h q hx ha own) (cl i pos)
  · intro i k r ok
    obtain ⟨val,blk,dl⟩ := p.tables (D.level i-1) (x ∘ Sum.inr ∘ r) (fun _ => memx _)
    obtain ⟨size,labels,time⟩ := tab i k r ok
    refine ⟨val _ size,fun c => (blk _).symm.trans (labels c),fun v => (dl v).trans ?_⟩
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (time s).mp hs
      exact ⟨j,hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,(time _).mpr ⟨j,hj,rfl⟩,rfl⟩

theorem extend (h : LocalModel K M) (hn : sat N K.theory) (hw : Window w)
    {Y' R' : Finset ℕ} (s : h.Selection w Y R) (s' : h.Selection w Y' R')
    (sub : Y ∪ R ⊆ Y' ∪ R') (p : Partial K e (Y ∪ R) f) :
    ∃ T : Match K e, (∀ a, a ∈ Y' ∪ R' ↔ ∃ i, T.x i = a) ∧
      ∀ a ∈ Y ∪ R, ∃ i, T.x i = a ∧ T.y i = f a := by
  obtain ⟨_,loc,ex⟩ := (K.models_iff N).mp hn
  obtain ⟨P,wp,t,x,c,_,hx⟩ := s.description hw (V := ∅) (by simp)
  have old := p.copy h loc.1 wp c (fun a => mem_union.trans (hx a))
  let V := univ.image t
  have hv (a) (ha : a ∈ V) : mem M .value a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact c.2.1.2.1 i
  obtain ⟨Q,wq,t',x',d,vs,hy⟩ := s'.description hw hv
  choose u hu using fun i => vs (t i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  choose v hv' using fun i => (hy (x i)).mp (mem_union.mp
    (sub (mem_union.mpr ((hx (x i)).mpr ⟨i,rfl⟩))))
  have et : t' ∘ u = t := funext hu
  have eq : x' ∘ v = x := funext hv'
  let J : Request := ⟨P,Q,u,v⟩
  have poss : J.Possible K := by
    refine ⟨M,t',x',h.ty,h.rules,d,?_⟩
    change P.Copy K M (t' ∘ u) (x' ∘ v)
    rwa [et,eq]
  have small : J.P.Copy K N ((e.f ∘ t') ∘ J.params) (f ∘ x) := by
    change P.Copy K N (e.f ∘ (t' ∘ u)) (f ∘ x)
    rwa [et]
  obtain ⟨y,r,ey⟩ := ex ⟨J,poss⟩ _ (e.move loc.1 wq d.2.1) _ small
  refine ⟨⟨Q,wq,t',x',y,d,r⟩,fun a => mem_union.trans (hy a),?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (hx a).mp (mem_union.mp ha)
  exact ⟨v i,hv' i,ey i⟩

end Partial
end
end Transfer.Concrete

#print axioms Transfer.Concrete.Partial.extend

