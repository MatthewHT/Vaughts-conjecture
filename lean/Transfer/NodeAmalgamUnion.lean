/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeAmalgamTree

/-!
# Strong copies and increasing unions

At each node, the numerical data of any finite tuple in the union are
read in a stage containing it. A single such stage works simultaneously
for all subsets of the tuple. Thus the finite representation axiom and
strict strength both pass to the union.
-/

noncomputable section
open Finset
open scoped Classical

namespace Transfer.Predimension.Amalgam
variable {V : Type} {B C P : V → Prop} {N : ℕ}

theorem Extension.of_closure {D : Node (Subtype B) N} {M : Node (Subtype P) N}
    (incl : ∀ x, B x → P x)
    (table : ∀ X, Within B X → M.d (X.subtype P) = D.d (X.subtype B))
    (cl : ∀ X, Within B X → Closure.close M X = Closure.close D X) :
    Extension D M := by
  refine ⟨incl,table,fun _ _ => rfl,?_⟩
  intro Y _ ne
  let A := Y.filter (fun x => B x.val)
  have ha : Within B (up A) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  let Z := Closure.close M (up A)
  have hz : Within B Z := by
    unfold Z
    rw [cl _ ha]
    exact Closure.within _ _
  have eq : Y ∩ Z.subtype P = A := by
    ext x
    unfold A
    rw [mem_inter,mem_subtype,mem_filter]
    exact ⟨fun ⟨h,hx⟩ => ⟨h,hz x.val hx⟩,fun ⟨h,hx⟩ =>
      ⟨h,Closure.extensive M (within_up A)
        (mem_map.mpr ⟨x,mem_filter.mpr ⟨h,hx⟩,rfl⟩)⟩⟩
  have hs : M.data.Strong (Z.subtype P) := Closure.strong M (up A)
  have drop := ((M.data.strong_iff _).mp hs).2 Y rfl
  change Y ∩ Z.subtype P ≠ Y → M.δ (Y ∩ Z.subtype P) < M.δ Y at drop
  rw [eq] at drop
  exact drop ne

theorem Extension.trans {D : Node (Subtype B) N} {M : Node (Subtype C) N}
    {L : Node (Subtype P) N} (h : Extension D M) (g : Extension M L) :
    Extension D L :=
  Extension.of_closure (fun x hx => g.incl x (h.incl x hx))
    (fun X hx => (g.table X (hx.down h.incl)).trans (h.table X hx))
    (fun _ hx => (g.closure (hx.down h.incl)).trans (h.closure hx))

theorem Extension.refl (D : Node (Subtype B) N) : Extension D D :=
  Extension.of_closure (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl)


/-- A finite set in a union appears at a single stage. -/
theorem seen {A : ℕ → V → Prop} (mono : ∀ i j, i ≤ j → ∀ x, A i x → A j x)
    (domain : ∀ x, P x ↔ ∃ i, A i x)
    {X : Finset V} (hx : Within P X) : ∃ i, Within (A i) X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0,fun _ h => (notMem_empty _ h).elim⟩
  | @insert x X _ ih =>
    obtain ⟨i,h⟩ := ih (hx.mono (subset_insert _ _))
    obtain ⟨j,hj⟩ := (domain x).mp (hx x (mem_insert_self _ _))
    refine ⟨max i j,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mono _ _ (Nat.le_max_right i j) _ hj
    · exact mono _ _ (Nat.le_max_left i j) _ (h y hy)

/-- Read each finite table at any stage where all its entries are defined. -/
theorem increasing [Countable V] {A : ℕ → V → Prop}
    (D : ∀ i, Node (Subtype (A i)) N)
    (inc : ∀ i j, i ≤ j → Extension (D i) (D j))
    (domain : ∀ x, P x ↔ ∃ i, A i x) :
    ∃ M : Node (Subtype P) N, ∀ i, Extension (D i) M := by
  have inP (i) (x) (h : A i x) : P x := (domain x).mpr ⟨i,h⟩
  have stage (Y : Finset (Subtype P)) :=
    seen (fun i j le => (inc i j le).incl) domain (within_up Y)
  choose k atK using stage
  let d := fun Y => (D (k Y)).d ((up Y).subtype (A (k Y)))
  have readAt (Y : Finset (Subtype P)) (i : ℕ) (hy : Within (A i) (up Y)) :
      d Y = (D i).d ((up Y).subtype (A i)) :=
    ((inc (k Y) _ (Nat.le_max_left _ i)).table _ (atK Y)).symm.trans
      ((inc i _ (Nat.le_max_right (k Y) _)).table _ hy)
  let M : Node (Subtype P) N :=
    { d := d
      symbols := by
        intro Y
        obtain ⟨s,hs,eq⟩ := symbols (D (k Y))
        refine ⟨ℕ,inferInstance,fun x => s x.val,fun x _ => hs x.val,?_⟩
        intro X sub
        rw [readAt X _ ((atK Y).mono (up_mono sub)),eq,up_biUnion]
      growth := by
        intro Y
        have h := (D (k Y)).growth ((up Y).subtype (A (k Y)))
        rwa [(atK Y).card,up_card] at h }
  have table (i X) (h : Within (A i) X) :
      M.d (X.subtype P) = (D i).d (X.subtype (A i)) := by
    have hx := (h.down (inP i)).up_eq
    change d _ = _
    rw [readAt (X.subtype P) i (by rw [hx]; exact h),hx]
  have delta (i X) (h : Within (A i) X) :
      M.δ (X.subtype P) = (D i).δ (X.subtype (A i)) := by
    unfold Node.δ
    rw [table i X h,h.card,(h.down (inP i)).card]
  refine ⟨M,fun i => ⟨inP i,table i,fun _ _ => rfl,?_⟩⟩
  intro Y _ ne
  let j := max i (k Y)
  have present : Within (A j) (up Y) :=
    (atK Y).down (inc _ _ (Nat.le_max_right i _)).incl
  have e : ((up Y).filter (A i)).subtype P = Y.filter (fun x => A i x.val) := by
    ext x
    rw [mem_subtype,mem_filter,mem_filter]
    exact and_congr (mem_map' (Function.Embedding.subtype P)) Iff.rfl
  have diff : (up Y).filter (A i) ≠ up Y := by
    intro h
    rw [h,subtype_up] at e
    exact ne e.symm
  have lt := (inc i j (Nat.le_max_left i (k Y))).drop present diff
  rw [← delta j _ present,← delta j _ (present.mono (filter_subset (A i) _)),
    subtype_up,e] at lt
  exact lt

end Transfer.Predimension.Amalgam

namespace Transfer.Tree
open Predimension Predimension.Amalgam
universe u
variable {U V I : Type} {K : ℕ → Type u} {F : Frame U I}
  {N : ℕ → ℕ} {J : ℕ → Diagrams V K}
  {A B M : Board U V K} {d f g : Table U V I}

namespace StrongCopy

theorem refl (P : Numeric F N J A) (d : Table U V I) : StrongCopy P P d d :=
  ⟨fun _ => id,fun _ _ => id,fun _ => Extension.refl _,fun _ _ _ => Iff.rfl,
    fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem trans {P : Numeric F N J A} {Q : Numeric F N J B} {R : Numeric F N J M}
    (h : StrongCopy P Q d f) (k : StrongCopy Q R f g) : StrongCopy P R d g := by
  have inside {v X} (hx : A.In v X) : B.In v X := fun x hx' => h.points _ x (hx x hx')
  have edge {v} (e : A.Edge F v) : B.Edge F v := ⟨h.nodes _ e.1,e.2⟩
  exact ⟨fun v a => k.nodes v (h.nodes v a),fun v x a => k.points v x (h.points v x a),
    fun v => (h.numeric v).trans (k.numeric v),
    fun v X e => (k.blocks v X (inside e)).trans (h.blocks v X e),
    fun v X e => (k.closure v X (inside e)).trans (h.closure v X e),
    fun v n x e => (k.codes v n x (fun j => h.points _ _ (e j))).trans (h.codes v n x e),
    fun v x e a => (k.transport v x (edge e) (h.points _ _ a)).trans (h.transport v x e a),
    fun v X e a => (k.plus v X (edge e) (inside a)).trans (h.plus v X e a),
    fun v X e => (k.pending v X (inside e)).trans (h.pending v X e),
    fun v X p => (k.deadlines v X ((h.pending v X p.1).mpr p)).trans (h.deadlines v X p)⟩

theorem sequence {C : ℕ → Board U V K} {P : ∀ s, Numeric F N J (C s)}
    {D : ℕ → Table U V I}
    (step : ∀ s, StrongCopy (P s) (P (s+1)) (D s) (D (s+1))) {i j : ℕ} (le : i ≤ j) :
    StrongCopy (P i) (P j) (D i) (D j) := by
  induction le with
  | refl => exact refl _ _
  | @step j _ ih => exact ih.trans (step j)

end StrongCopy

variable {C : ℕ → Board U V K} {P : ∀ s, Numeric F N J (C s)}
    {D : ℕ → Table U V I}

/-- Extensional properties of a union of boards. These concern only
the recorded sets and values. The union has no numerical node data yet. -/
structure RawUnion (F : Frame U I) (C : ℕ → Board U V K) (D : ℕ → Table U V I)
    (M : Board U V K) (g : Table U V I) : Prop where
  nodes : ∀ s v, (C s).node v → M.node v
  points : ∀ v x, M.point v x ↔ ∃ i, (C i).point v x
  blocks : ∀ v X, M.block v X ↔ ∃ i, (C i).block v X
  closure : ∀ s v X, (C s).In v X → M.close v X = (C s).close v X
  codes : ∀ s v n (x : Fin (n+1) → V), (∀ j, (C s).point v (x j)) →
    M.code v n x = (C s).code v n x
  transport : ∀ s v x, (C s).Edge F v → (C s).point (F.parent v) x →
    M.edge v x = (C s).edge v x
  deadlines : ∀ s v X, (C s).Pending v X → g v X = D s v X

namespace RawUnion
variable (r : RawUnion F C D M g)
  (step : ∀ s, StrongCopy (P s) (P (s+1)) (D s) (D (s+1)))
include r step

theorem fibre [Countable V] (v : U) :
    ∃ L : Node (Subtype (M.point v)) (N (F.level v)),
      (∀ i, Extension ((P i).D v) L) ∧
      Decorated (J (F.level v)) L (M.block v) (M.code v) ∧
      ∀ X, M.In v X → M.close v X = Closure.close L X := by
  have inc (i j) (le : i ≤ j) := (StrongCopy.sequence step le).numeric v
  obtain ⟨L,ext⟩ := increasing (fun i => (P i).D v) inc (r.points v)
  have loc (X) (h : M.block v X) :
      Within (M.point v) X ∧ X.Nonempty ∧ Entry (J (F.level v)) X (M.code v) ∧
      (∀ Y ⊆ X, Y.Nonempty → M.block v
        ((J (F.level v)).span X (restrictCode (M.code v) X) Y)) ∧
      (∀ Y ⊆ X, L.d (Y.subtype (M.point v)) = (J (F.level v)).F
        ((J (F.level v)).span X (restrictCode (M.code v) X) Y).card) ∧
      Strong L X := by
    obtain ⟨i,hx⟩ := (r.blocks v X).mp h
    obtain ⟨a,b,c,parts,rest⟩ :=
      ((P i).valid v).extends_on (ext i) (r.codes i v) hx
    exact ⟨a,b,c,fun Y hy ne => (r.blocks _ _).mpr ⟨i,parts Y hy ne⟩,rest⟩
  refine ⟨L,ext,⟨fun X h => (loc X h).1,fun X h => (loc X h).2.1,
    fun X h => (loc X h).2.2.1,fun X h => (loc X h).2.2.2.1,
    fun X h => (loc X h).2.2.2.2.1,fun X h => (loc X h).2.2.2.2.2⟩,?_⟩
  intro X hx
  obtain ⟨i,hi⟩ := seen (fun i j le => (inc i j le).incl) (r.points v) hx
  exact (r.closure i v X hi).trans (((P i).closure v X hi).trans ((ext i).closure hi).symm)

/-- Finite strong witnesses, including all negative tests, persist in
an increasing union. A violation of a pending test would already occur
in the stage containing the proposed resolving block. -/
theorem numeric [Countable V] (ok : ∀ i, (C i).Valid F) :
    ∃ Q : Numeric F N J M, ∀ i, StrongCopy (P i) Q (D i) g := by
  choose L data using r.fibre step
  let Q : Numeric F N J M := ⟨L,fun v => (data v).2.1,fun v => (data v).2.2⟩
  refine ⟨Q,?_⟩
  intro i
  refine ⟨r.nodes i,fun v x hx => (r.points v x).mpr ⟨i,hx⟩,fun v => (data v).1 i,?_,
    r.closure i,r.codes i,r.transport i,?_,?_,r.deadlines i⟩
  · intro v X h
    rw [r.blocks]
    refine ⟨?_,fun b => ⟨i,b⟩⟩
    rintro ⟨j,b⟩
    have hj := StrongCopy.sequence step (Nat.le_max_right i j)
    have hi := StrongCopy.sequence step (Nat.le_max_left i j)
    exact (hi.blocks v X h).mp ((hj.blocks v X ((ok j).internal b)).mpr b)
  · intro v X e h
    have eq := out_congr (W := X) (fun x hx => r.transport i v x e (h x hx))
    unfold Board.plus
    rw [eq,r.closure i v _ (Board.In.out (ok i) e h)]
  · intro v X h
    constructor
    · rintro ⟨_,ne,no⟩
      exact ⟨h,ne,fun ⟨Y,b,le⟩ => no ⟨Y,(r.blocks _ _).mpr ⟨i,b⟩,le⟩⟩
    · intro p
      refine ⟨fun x hx => (r.points v x).mpr ⟨i,h x hx⟩,p.2.1,?_⟩
      rintro ⟨Y,b,sub⟩
      obtain ⟨j,bj⟩ := (r.blocks _ _).mp b
      have hj := StrongCopy.sequence step (Nat.le_max_right i j)
      have hi := StrongCopy.sequence step (Nat.le_max_left i j)
      exact ((hi.pending v X h).mpr p).2.2
        ⟨Y,(hj.blocks v Y ((ok j).internal bj)).mpr bj,sub⟩

end RawUnion
end Transfer.Tree
end

#print axioms Transfer.Predimension.Amalgam.increasing
#print axioms Transfer.Tree.RawUnion.numeric

