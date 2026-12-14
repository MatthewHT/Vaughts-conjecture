/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.BaseCover

/-!
# Coding a finite closed selection

Order parameters include every deadline on a tuple in the selection.
The copy test records transport even on pairs with no image. Empty
fibres therefore impose the appropriate negative requirements.
-/
namespace Transfer.Concrete
open Finset FO
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {K : Menu} {M : Model} {w : ℕ → Prop} {n k a b t s : ℕ}

namespace Numerical
theorem coord_mem {α : Type} (A : Finset α) (i) : coord A i ∈ A :=
  (A.equivFin.symm i).property

theorem coord_hit {A : Finset ℕ} (h : a ∈ A) : ∃ i, coord A i = a := by
  rw [← coord_eq A] at h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  exact ⟨i,e⟩

end Numerical

namespace LocalModel
open Numerical
variable (h : LocalModel K M)
include h

theorem deadline_mem {x : Fin k → ℕ} (e : deadline M n x t) : mem M .value t := by
  cases k with
  | zero => exact False.elim e
  | succ k =>
    have hs := h.ty.support (n := k+2) ⟨.deadline n k,rfl⟩
      (Fin.snoc x t) e (Fin.last (k+1))
    change mem M (if (Fin.last (k+1)).val = k+1 then .value else .rep n)
      ((Fin.snoc x t : Fin (k+2) → ℕ) (Fin.last (k+1))) at hs
    simpa using hs

theorem deadline_unique {x : Fin k → ℕ} (e : deadline M n x t) (f : deadline M n x s) :
    t = s := by
  have v := h.skeleton.1.2.2.1 _ _ (h.deadline_mem e) (h.deadline_mem f)
  have inc := (h.rules.2.2 n).2.1.2 k k x x
  have self : inside x x := fun i => ⟨i,rfl⟩
  exact v.resolve_right (fun a => a.elim (inc s t self f e) (inc t s self e f))

omit h in
theorem record {p : ℕ → Prop} (U : Finset ℕ) (sub : ∀ s, p s → s ∈ U)
    (unique : ∀ s t, p s → p t → s = t) :
    ∃ v : Option (Fin U.card), ∀ s, p s ↔ ∃ i, v = some i ∧ s = coord U i := by
  by_cases e : ∃ s, p s
  · obtain ⟨s,hs⟩ := e
    obtain ⟨i,hi⟩ := coord_hit (sub s hs)
    refine ⟨some i,fun t => ⟨fun ht => ⟨i,rfl,(unique _ _ ht hs).trans hi.symm⟩,?_⟩⟩
    rintro ⟨j,eq,rfl⟩
    obtain rfl := Option.some.inj eq
    rwa [hi]
  · refine ⟨none,fun s => iff_of_false (fun hs => e ⟨s,hs⟩) ?_⟩
    rintro ⟨i,h,_⟩
    contradiction

abbrev Queries (b : ℕ) := Σ k : Fin (b+1), Fin k.val → Fin b

omit h in
theorem value_set {ι : Type} [Finite ι] (V : Finset ℕ)
    (hv : ∀ a ∈ V, mem M .value a) (p : ι → ℕ → Prop)
    (support : ∀ i a, p i a → mem M .value a)
    (unique : ∀ i a b, p i a → p i b → a = b) :
    ∃ E : Finset ℕ, V ⊆ E ∧ (∀ a ∈ E, mem M .value a) ∧
      ∀ i a, p i a → a ∈ E := by
  let := Fintype.ofFinite ι
  let f := fun i => if e : ∃ a, p i a then e.choose else 0
  let D := univ.filter fun i => ∃ a, p i a
  refine ⟨V ∪ D.image f,subset_union_left,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact hv _ ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have e := (mem_filter.mp hi).2
    unfold f
    rw [dite_eq_left e]
    exact support _ _ e.choose_spec
  · intro i a ha
    have e : ∃ x, p i x := ⟨a,ha⟩
    apply mem_union_right
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,?_⟩
    unfold f
    rw [dite_eq_left e]
    exact unique i _ _ e.choose_spec ha

theorem parameters (V R : Finset ℕ) (hv : ∀ t ∈ V, mem M .value t)
    (H : ℕ) (lev : Queries R.card → ℕ) :
    ∃ E : Finset ℕ, V ⊆ E ∧ (∀ a ∈ E, mem M .value a) ∧
      (∀ n : Fin H, ∃ i, threshold M n (coord E i)) ∧
      ∀ q : Queries R.card, ∃ d : Option (Fin E.card), ∀ s,
        deadline M (lev q) (coord R ∘ q.2) s ↔ ∃ j, d = some j ∧ s = coord E j := by
  obtain ⟨U,sub,hu,all⟩ := value_set V hv (fun n : Fin H => threshold M n.val)
    (fun n a e => h.ty.support (n := 1) ⟨.threshold n.val,rfl⟩ ![a] e 0)
    (fun n => (h.skeleton.2.2 n.val).1.2.1)
  obtain ⟨E,sub',he,all'⟩ := value_set U hu
    (fun q : Queries R.card => deadline M (lev q) (coord R ∘ q.2))
    (fun _ _ e => h.deadline_mem e) (fun _ _ _ e f => h.deadline_unique e f)
  refine ⟨E,Subset.trans sub sub',he,?_,?_⟩
  · intro n
    obtain ⟨a,ha⟩ := (h.skeleton.2.2 n.val).1.1
    obtain ⟨i,hi⟩ := coord_hit (sub' (all n a ha))
    exact ⟨i,by rwa [hi]⟩
  · exact fun q => record E (all' q) (fun _ _ e f => h.deadline_unique e f)

theorem tree_slots {Y : Finset ℕ} (p : TreeSet M w Y) (i : Fin Y.card) :
    mem M (.node (level M (coord Y i))) (coord Y i) := by
  obtain ⟨n,_,e⟩ := p.here _ (coord_mem Y i)
  rwa [h.level_eq e]

theorem tree_predecessor {Y : Finset ℕ} (p : TreeSet M w Y) (i : Fin Y.card) :
    ∃ j, 0 < level M (coord Y i) →
      parent M (level M (coord Y i)-1) (coord Y i) (coord Y j) ∧
      level M (coord Y j) + 1 = level M (coord Y i) := by
  have hx := h.tree_slots p i
  cases he : level M (coord Y i) with
  | zero => exact ⟨i,by omega⟩
  | succ n =>
    rw [he] at hx
    obtain ⟨v,hv,hp⟩ := p.closed _ (coord_mem Y i) n hx
    obtain ⟨j,rfl⟩ := coord_hit hv
    have m : mem M (.node n) (coord Y j) :=
      h.ty.support (n := 2) ⟨.parent n,rfl⟩ ![coord Y i,coord Y j] hp 1
    exact ⟨j,fun _ => ⟨hp,congrArg Nat.succ (h.level_eq m)⟩⟩

theorem enumerate_pts (Y A : Finset ℕ) (j : Fin (h.pts Y A).card) :
    ∃ i : Fin Y.card, 0 < level M (coord Y i) ∧
      owner M (level M (coord Y i)-1) (coord (h.pts Y A) j) (coord Y i) := by
  obtain ⟨n,u,hu,e⟩ := h.member (coord_mem _ j)
  obtain ⟨i,rfl⟩ := coord_hit hu
  exact ⟨i,by rw [h.level_eq (h.own e).2]; exact ⟨Nat.succ_pos _,e⟩⟩

theorem enumerate_edge (Y A : Finset ℕ) (i : Fin Y.card) (j : Fin (h.pts Y A).card) :
    ∃ o : Option (Fin (h.pts Y A).card), ∀ s,
      edge M (level M (coord Y i)-2) (coord Y i) (coord (h.pts Y A) j) s ↔
        ∃ r, o = some r ∧ s = coord (h.pts Y A) r :=
  record _ (fun _ e => h.preserved (coord_mem Y i) (coord_mem _ j) e)
    (fun _ _ e f => (h.tree _).2.2.2.2.2.1 _ _ _ _ e f)

def labels (K : Menu) (M : Model) (n : ℕ) (x : Fin k → ℕ) :=
  ((K.list n).image Prod.snd).filter fun c => block M n x c

omit h in
theorem labels_eq (n : ℕ) (x : Fin k → ℕ) (c : ↥(K.list n)) :
    block M n x c.val.2 ↔ c.val.2 ∈ labels K M n x :=
  ⟨fun e => mem_filter.mpr ⟨mem_image.mpr ⟨_,c.property,rfl⟩,e⟩,
   fun e => (mem_filter.mp e).2⟩

def size (M : Model) (n : ℕ) (x : Fin k → ℕ) :=
  if e : ∃ d, val M n x d then e.choose else 0

theorem size_eq {x : Fin k → ℕ} {u : ℕ} (hx : Items M n u x) :
    val M n x (size M n x) := by
  have e : ∃ d, val M n x d := ⟨_,((h.col n u).count x hx _).mpr rfl⟩
  unfold size
  rw [dite_eq_left e]
  exact e.choose_spec

def arityLevel {l b : ℕ} (f : Fin l → ℕ) (g : Fin b → Fin l) (q : Queries b) :=
  if pos : 0 < q.1.val then f (g (q.2 ⟨0,pos⟩)) - 1 else 0

omit h in
theorem arity_eq {l b : ℕ} {f : Fin l → ℕ} {g : Fin b → Fin l} {i : Fin l}
    {q : Queries b} (pos : 0 < q.1.val) (hg : ∀ j, g (q.2 j) = i) :
    arityLevel f g q = f i - 1 := by
  unfold arityLevel
  rw [dite_eq_left pos,hg]

theorem within {Y : Finset ℕ} (hw : Window w) (p : TreeSet M w Y) (hy : Y.Nonempty) :
    ∀ n, n ≤ height M Y → w n := by
  intro n hn
  obtain ⟨u,hu,eq⟩ := Finset.exists_mem_eq_sup Y hy (level M)
  obtain ⟨m,wm,e⟩ := p.here u hu
  exact hw.down (hn.trans (eq.trans (h.level_eq e)).le) wm

theorem disjoint_pts {Y A : Finset ℕ} (p : TreeSet M w Y) :
    Function.Injective (Sum.elim (coord Y) (coord (h.pts Y A))) := by
  have dis (i : Fin Y.card) (j : Fin (h.pts Y A).card) :
      coord Y i ≠ coord (h.pts Y A) j := by
    intro eq
    obtain ⟨n,_,_,e⟩ := h.member (coord_mem _ j)
    have m := h.tree_slots p i
    rw [eq] at m
    have bad : SortId.node _ = .rep n := h.ty.unique m (h.own e).1
    contradiction
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((coord Y).injective e)
  · exact False.elim (dis _ _ e)
  · exact False.elim (dis _ _ e.symm)
  · exact congrArg Sum.inr ((coord _).injective e)

theorem fibre_strong {Y A : Finset ℕ} (i : Fin Y.card)
    {g : Fin (h.pts Y A).card → Fin Y.card}
    (hg : ∀ j, owner M (level M (coord Y (g j))-1) (coord (h.pts Y A) j) (coord Y (g j))) :
    let X := univ.filter fun j => g j = i
    let n := level M (coord Y i)-1
    Strong M n (K.N n) (coord Y i) (coord (h.pts Y A) ∘ coord X) := by
  let R := h.pts Y A
  let X := univ.filter fun j => g j = i
  let n := level M (coord Y i)-1
  let y := coord R ∘ coord X
  have own (j) : owner M n (coord R j) (coord Y i) ↔ g j = i := by
    constructor
    · intro e
      exact (coord Y).injective (h.unique (hg j) e).2
    · intro e
      have o := hg j
      rw [e] at o
      exact o
  have item : Items M n (coord Y i) y :=
    ⟨fun j => (own _).mpr (mem_filter.mp (coord_mem X j)).2,
      fun _ _ e => (coord X).injective ((coord R).injective e)⟩
  have eq : univ.image y = R.filter (Owned M n (coord Y i)) := by
    change univ.image (coord R ∘ coord X) = _
    rw [slice_image]
    ext a
    constructor
    · intro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨coord_mem R j,(own _).mpr (mem_filter.mp hj).2⟩
    · intro ha
      obtain ⟨aR,e⟩ := mem_filter.mp ha
      obtain ⟨j,rfl⟩ := coord_hit aR
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(own _).mp e⟩,rfl⟩
  apply ((h.col n _).strong item).mpr
  rw [eq]
  exact h.strong (coord_mem Y i) n

theorem describe (hw : Window w) {V A Y : Finset ℕ} (hv : ∀ t ∈ V, mem M .value t)
    (p : TreeSet M w Y) {u : ℕ} (hu : u ∈ Y) (hr : mem M (.node 0) u) :
    ∃ D : Description, Within D w ∧ ∃ t x, D.Copy K M t x ∧
      (∀ s ∈ V, ∃ j, t j = s) ∧ (∀ a, a ∈ Y ∨ a ∈ h.pts Y A ↔ ∃ i, x i = a) := by
  let R := h.pts Y A
  let f := level M ∘ coord Y
  choose par hp using h.tree_predecessor p
  choose g hg using h.enumerate_pts Y A
  choose im hi using h.enumerate_edge Y A
  let lev := arityLevel f g
  obtain ⟨E,sub,he,cuts,time⟩ := h.parameters V R hv (height M Y) lev
  choose c hc using cuts
  choose d hd using time
  let D : Description := {
    h := height M Y
    p := E.card
    a := Y.card
    b := R.card
    less := fun i j => lt M (coord E i) (coord E j)
    cuts := c
    level := f
    par := par
    over := g
    image := im
    size := fun k r => size M (lev ⟨k,r⟩) (coord R ∘ r)
    labels := fun k r => labels K M (lev ⟨k,r⟩) (coord R ∘ r)
    time := fun k r => d ⟨k,r⟩ }
  let x := Sum.elim (coord Y) (coord R)
  refine ⟨D,h.within hw p ⟨u,hu⟩,coord E,x,?_,fun _ e => coord_hit (sub e),?_⟩
  · refine ⟨⟨?_,?_,fun i pos => (hp i pos).2,fun j => (hg j).1⟩,
      ⟨(coord E).injective,fun i => he _ (coord_mem E i),fun _ _ => Iff.rfl,hc⟩,
      ⟨h.disjoint_pts p,h.tree_slots p,fun i pos => (hp i pos).1,fun j => (hg j).2⟩,
      fun i _ j s => hi i j s,fun i _ => h.fibre_strong i (fun j => (hg j).2),?_⟩
    · obtain ⟨i,ei⟩ := coord_hit hu
      exact ⟨i,(congrArg (level M) ei).trans (h.level_eq hr)⟩
    · exact fun i => le_sup (f := level M) (coord_mem Y i)
    · intro i k r ok
      have el : lev ⟨k,r⟩ = f i - 1 := arity_eq ok.1 ok.2.2
      have item : Items M (f i-1) (coord Y i) (coord R ∘ r) := by
        refine ⟨fun j => ?_,fun _ _ e => ok.2.1 ((coord R).injective e)⟩
        have o := (hg (r j)).2
        have er : g (r j) = i := ok.2.2 j
        rw [er] at o
        exact o
      change val M (f i-1) (coord R ∘ r) (size M (lev ⟨k,r⟩) (coord R ∘ r)) ∧
        (∀ c : ↥(K.list (f i-1)), block M (f i-1) (coord R ∘ r) c.val.2 ↔
          c.val.2 ∈ labels K M (lev ⟨k,r⟩) (coord R ∘ r)) ∧ _
      rw [el]
      refine ⟨h.size_eq item,labels_eq _ _,?_⟩
      have ht := hd ⟨k,r⟩
      rw [el] at ht
      exact ht
  · intro a
    constructor
    · rintro (e | e)
      · obtain ⟨i,hi⟩ := coord_hit e
        exact ⟨.inl i,hi⟩
      · obtain ⟨i,hi⟩ := coord_hit e
        exact ⟨.inr i,hi⟩
    · rintro ⟨i | i,rfl⟩
      · exact Or.inl (coord_mem Y i)
      · exact Or.inr (coord_mem R i)

theorem covered (hw : Window w) : Covered K M w := by
  intro V A hv ha
  obtain ⟨Y,p,⟨u,hu,hr⟩,hit⟩ := h.forest hw ha
  obtain ⟨D,wd,t,x,q,sub,all⟩ := h.describe (A := A) hw hv p hu hr
  refine ⟨D,wd,t,x,q,sub,?_⟩
  intro a ha'
  apply (all a).mp
  rcases hit a ha' with e | ⟨n,v,hv,own⟩
  · exact .inl e
  · exact .inr (h.include_seed hv own ha')

end LocalModel
end
end Transfer.Concrete
#print axioms Transfer.Concrete.LocalModel.covered

