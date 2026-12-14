/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Simultaneous

/-!
# Amalgamation of numerical nodes

Both sides are subsets of a shared set of names. Their union may still
leave unused names. The result has precisely their union as its domain.
-/

namespace Transfer.Predimension.Amalgam
open Finset Audit.Strength
variable {V : Type} {B C P : V → Prop} {A X Y : Finset V} {N : ℕ}

def Within (B : V → Prop) (X : Finset V) := ∀ x ∈ X, B x

theorem Within.mono (h : Within B Y) (sub : X ⊆ Y) : Within B X :=
  fun x hx => h x (sub hx)

def up (X : Finset (Subtype B)) := X.map (Function.Embedding.subtype B)

theorem within_up (X : Finset (Subtype B)) : Within B (up X) :=
  fun _ hx => property_of_mem_map_subtype X hx

theorem subtype_up [DecidablePred B] (X : Finset (Subtype B)) :
    (up X).subtype B = X := by
  ext x
  rw [mem_subtype]
  exact mem_map' (Function.Embedding.subtype B)

theorem up_card (X : Finset (Subtype B)) : (up X).card = X.card := card_map _

theorem up_mono {X Y : Finset (Subtype B)} (sub : X ⊆ Y) : up X ⊆ up Y :=
  map_subset_map.mpr sub

variable [DecidablePred B] [DecidablePred C] [DecidablePred P]

theorem Within.card (h : Within B X) : (X.subtype B).card = X.card := by
  rw [card_subtype,filter_eq_self.mpr h]

theorem Within.up_eq (h : Within B X) : up (X.subtype B) = X :=
  subtype_map_of_mem h

theorem Within.eq (hx : Within B X) (hy : Within B Y) (e : X.subtype B = Y.subtype B) :
    X = Y := hx.up_eq.symm.trans ((congrArg up e).trans hy.up_eq)

omit [DecidablePred B] [DecidablePred P] in
theorem Within.down (h : Within B X) (hp : ∀ x, B x → P x) : Within P X :=
  fun x hx => hp x (h x hx)

/-- Simultaneous symbols on one side indexed by ambient vertices. -/
theorem symbols [Countable (Subtype B)] (D : Node (Subtype B) N) :
    ∃ S : V → Finset ℕ, (∀ x, (S x).card ≤ N) ∧
      ∀ X : Finset V, D.d (X.subtype B) = (X.biUnion S).card := by
  obtain ⟨s,hs,hd⟩ := D.simultaneous
  let S (x : V) := if h : B x then s ⟨x,h⟩ else ∅
  refine ⟨S,?_,?_⟩
  · intro x
    unfold S
    split
    · exact hs _
    · simp
  · intro X
    rw [hd]
    congr 1
    ext u
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨⟨x,h⟩,hx,hu⟩
      exact ⟨x,mem_subtype.mp hx,by simpa only [S,dite_eq_left h] using hu⟩
    · rintro ⟨x,hx,hu⟩
      unfold S at hu
      split at hu
      next h => exact ⟨⟨x,h⟩,mem_subtype.mpr hx,hu⟩
      next => exact (notMem_empty _ hu).elim

variable {T : Type} [DecidableEq T]

def Counts (D : Node (Subtype B) N) (S : V → Finset T) :=
  ∀ X, Within B X → D.d (X.subtype B) = (X.biUnion S).card

theorem counts_rename {D : Node (Subtype B) N} {S : V → Finset ℕ}
    (hs : ∀ X : Finset V, D.d (X.subtype B) = (X.biUnion S).card)
    {f : ℕ → T} (hf : Function.Injective f) {U : V → Finset T}
    (h : ∀ x, B x → U x = (S x).image f) : Counts D U := by
  intro X hx
  have eq : X.biUnion U = (X.biUnion S).image f := by
    rw [biUnion_image]
    ext t
    simp only [mem_biUnion]
    exact exists_congr fun x => and_congr_right fun hx' => by rw [h x (hx x hx')]
  rw [hs,eq,card_image_of_injective _ hf]

variable [DecidableEq V]

theorem Counts.side {D : Node (Subtype B) N} {S : V → Finset T}
    (h : Counts D S) (ha : Within B A) (strong : D.data.Strong (A.subtype B)) :
    Side S A B := by
  constructor
  · intro X hx
    have hg := D.growth (X.subtype B)
    rw [h X hx,Within.card hx] at hg
    exact hg
  · intro Y hy sub ne
    have hne : A.subtype B ≠ Y.subtype B := fun e => ne (ha.eq hy e)
    have inc := strong (Y.subtype B) (subtype_mono sub) hne
    change D.δ (A.subtype B) < D.δ (Y.subtype B) at inc
    have da := D.δ_add (A.subtype B)
    have dy := D.δ_add (Y.subtype B)
    rw [h A ha,ha.card] at da
    rw [h Y hy,Within.card hy] at dy
    omega

/-- The numerical table and the strong inclusion of its universe in
the larger node. -/
structure Extension (D : Node (Subtype B) N) (M : Node (Subtype P) N) : Prop where
  incl : ∀ x, B x → P x
  table : ∀ X, Within B X → M.d (X.subtype P) = D.d (X.subtype B)
  strong : (Aligned.asSpace M (fun x => B x.val)).StrongIn M.data.whole

omit [DecidableEq V] [DecidablePred P] in
theorem up_biUnion (X : Finset (Subtype P)) (S : V → Finset T) :
    (up X).biUnion S = X.biUnion (fun x => S x.val) := by
  ext t
  simp only [mem_biUnion,up,mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,ht⟩
    exact ⟨x,hx,ht⟩
  · exact fun ⟨x,hx,ht⟩ => ⟨_,⟨x,hx,rfl⟩,ht⟩

omit [DecidableEq V] [DecidablePred B] in
theorem Side.lift {S : V → Finset T} (side : Side S A B) (ha : Within P A) :
    Side (fun x : Subtype P => S x.val) (A.subtype P) (fun x => B x.val) := by
  have h (Y : Finset (Subtype P)) (hy : ∀ y ∈ Y, B y.val) : Within B (up Y) := by
    intro x hx
    obtain ⟨y,hy',rfl⟩ := mem_map.mp hx
    exact hy y hy'
  constructor
  · intro X hx
    have g := side.growth (up X) (h X hx)
    rwa [up_biUnion,up_card] at g
  · intro Y hy sub ne
    have sub' : A ⊆ up Y := by
      have hu := up_mono sub
      rwa [ha.up_eq] at hu
    have ne' : A ≠ up Y := fun e => ne (by rw [e,subtype_up])
    have g := side.strong (up Y) (h Y hy) sub' ne'
    have e : A.biUnion S = (A.subtype P).biUnion (fun x => S x.val) :=
      by rw [← up_biUnion,ha.up_eq]
    rwa [up_biUnion,up_card,e,← ha.card] at g

theorem align [Countable (Subtype B)] [Countable (Subtype C)]
    (D : Node (Subtype B) N) (F : Node (Subtype C) N)
    (cover : ∀ x, P x ↔ B x ∨ C x)
    (common : ∀ x, x ∈ A ↔ B x ∧ C x)
    (left : D.data.Strong (A.subtype B)) (right : F.data.Strong (A.subtype C))
    (agree : ∀ X ⊆ A, D.d (X.subtype B) = F.d (X.subtype C)) :
    ∃ S : V → Finset (ℕ ⊕ ℕ), (∀ x, (S x).card ≤ N) ∧ Counts D S ∧ Counts F S ∧
      Aligned (fun x : Subtype P => S x.val) (A.subtype P) (fun x => B x.val)
        (fun x => C x.val) := by
  obtain ⟨s,bs,hs⟩ := symbols D
  obtain ⟨t,bt,ht⟩ := symbols F
  have eq (X : Finset V) (hx : X ⊆ A) : (X.biUnion s).card = (X.biUnion t).card :=
    (hs X).symm.trans ((agree X hx).trans (ht X))
  obtain ⟨f,g,hf,hg,fg,commonToken⟩ := Patterns.align eq
  let S := fun x => if B x then (s x).image f else (t x).image g
  have hB (x) (hx : B x) : S x = (s x).image f := ite_eq_left hx
  have hC (x) (hx : C x) : S x = (t x).image g := by
    by_cases bx : B x
    · exact (hB x bx).trans (fg x ((common x).mpr ⟨bx,hx⟩)).symm
    exact ite_eq_right bx
  have fullB := counts_rename hs hf hB
  have fullC := counts_rename ht hg hC
  have a : Within B A := fun x hx => ((common x).mp hx).1
  have b : Within C A := fun x hx => ((common x).mp hx).2
  have p : Within P A := a.down (fun x hx => (cover x).mpr (Or.inl hx))

  refine ⟨S,?_,fullB,fullC,?_,?_,?_,(fullB.side a left).lift p,(fullC.side b right).lift p⟩
  · intro x
    by_cases bx : B x
    · rw [hB x bx]
      exact card_image_le.trans (bs x)
    simp only [S,ite_eq_right bx]
    exact card_image_le.trans (bt x)
  · exact fun x => (cover _).mp x.property
  · exact fun x => mem_subtype.trans (common x.val)
  · intro x y z hx hy hzx hzy
    rw [hB _ hx] at hzx
    rw [hC _ hy] at hzy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hzx
    obtain ⟨v,_,e⟩ := mem_image.mp hzy
    obtain ⟨w,hw,hv⟩ := mem_biUnion.mp (commonToken u v e.symm)
    refine mem_biUnion.mpr ⟨⟨w,p _ hw⟩,mem_subtype.mpr hw,?_⟩
    change f u ∈ S w
    rw [hC _ (b _ hw)]
    exact mem_image.mpr ⟨v,hv,e⟩

/-- Strong amalgamation of the numerical data over a finite table. -/
theorem amalgamate [Countable (Subtype B)] [Countable (Subtype C)]
    (D : Node (Subtype B) N) (F : Node (Subtype C) N)
    (cover : ∀ x, P x ↔ B x ∨ C x)
    (common : ∀ x, x ∈ A ↔ B x ∧ C x)
    (left : D.data.Strong (A.subtype B)) (right : F.data.Strong (A.subtype C))
    (agree : ∀ X ⊆ A, D.d (X.subtype B) = F.d (X.subtype C)) :
    ∃ M : Node (Subtype P) N, Extension D M ∧ Extension F M := by
  obtain ⟨S,bd,dl,dr,h⟩ := align D F cover common left right agree
  have bound := fun x : Subtype P => bd x.val
  obtain ⟨sl,sr⟩ := h.both_strong bound
  have incL := fun x (hx : B x) => (cover x).mpr (Or.inl hx)
  have incR := fun x (hx : C x) => (cover x).mpr (Or.inr hx)
  have value (X : Finset V) (hx : Within P X) :
      (h.node bound).d (X.subtype P) = (X.biUnion S).card := by
    change ((X.subtype P).biUnion (fun x => S x.val)).card = _
    rw [← up_biUnion, hx.up_eq]
  exact ⟨h.node bound,
    ⟨incL,fun X hx => (value X (hx.down incL)).trans (dl X hx).symm,sl⟩,
    ⟨incR,fun X hx => (value X (hx.down incR)).trans (dr X hx).symm,sr⟩⟩

#print axioms amalgamate

/-- Numerical strength of a finite set in a side. -/
def Strong (D : Node (Subtype B) N) (X : Finset V) :=
  D.data.Strong (X.subtype B)

theorem strong_iff (D : Node (Subtype B) N) (hx : Within B X) :
    Strong D X ↔ ∀ Y, Within B Y → X ⊆ Y → X ≠ Y →
      D.δ (X.subtype B) < D.δ (Y.subtype B) := by
  constructor
  · intro hs Y hy sub ne
    exact hs _ (subtype_mono sub) (fun e => ne (hx.eq hy e))
  · intro hs Y sub ne
    have sub' : X ⊆ up Y := by
      have h : up (X.subtype B) ⊆ up Y := up_mono sub
      rwa [hx.up_eq] at h
    have h := hs _ (within_up Y) sub' (fun e => ne (by rw [e,subtype_up]))
    rwa [subtype_up] at h

namespace Extension
variable {D : Node (Subtype B) N} {M : Node (Subtype P) N}
  (h : Extension D M)
include h

theorem delta (hx : Within B X) : M.δ (X.subtype P) = D.δ (X.subtype B) := by
  unfold Node.δ
  rw [h.table _ hx,hx.card,(hx.down h.incl).card]

theorem drop (hy : Within P Y) (ne : Y.filter B ≠ Y) :
    M.δ ((Y.filter B).subtype P) < M.δ (Y.subtype P) := by
  have eq : (Y.subtype P).filter (fun x => B x.val) = (Y.filter B).subtype P := by
    ext x
    simp only [mem_filter,mem_subtype]
  have hy' : Within P (Y.filter B) := hy.mono (filter_subset _ _)
  have neq : (Y.subtype P).filter (fun x => B x.val) ≠ Y.subtype P := by
    rw [eq]
    exact fun e => ne (hy'.eq hy e)
  rw [← eq]
  exact h.strong.2 _ rfl neq

theorem strong_iff_within (hx : Within B X) : Strong M X ↔ Strong D X := by
  rw [strong_iff M (hx.down h.incl),strong_iff D hx]
  constructor
  · intro hm Y hy sub ne
    rw [← h.delta hx,← h.delta hy]
    exact hm Y (hy.down h.incl) sub ne
  · intro hd Y hy sub ne
    have hY : Within B (Y.filter B) := fun _ h => (mem_filter.mp h).2
    have hsub : X ⊆ Y.filter B := fun x hx' => mem_filter.mpr ⟨sub hx',hx x hx'⟩
    by_cases cover : Y.filter B = Y
    · rw [cover] at hY
      rw [h.delta hx,h.delta hY]
      exact hd Y hY sub ne
    apply lt_of_le_of_lt _ (h.drop hy cover)
    by_cases e : X = Y.filter B
    · rw [e]
    rw [h.delta hx,h.delta hY]
    exact (hd _ hY hsub e).le

end Extension

namespace Closure

/-- Ambient names of the least strong superset, ignoring all outside points. -/
noncomputable def close (D : Node (Subtype B) N) (X : Finset V) : Finset V :=
  up (D.data.exists_closure (X.subtype B)).choose

variable (D : Node (Subtype B) N)

theorem within (X : Finset V) : Within B (close D X) := within_up _

theorem closes (X : Finset V) :
    D.data.IsClosure (X.subtype B) ((close D X).subtype B) := by
  rw [close,subtype_up]
  exact (D.data.exists_closure _).choose_spec.1

theorem strong (X : Finset V) : Strong D (close D X) := (closes D X).2.1

theorem extensive (hx : Within B X) : X ⊆ close D X := by
  have h := up_mono (show X.subtype B ⊆ (close D X).subtype B from (closes D X).1)
  rwa [hx.up_eq,(within D X).up_eq] at h

theorem minimal (hy : Within B Y) (sub : X ⊆ Y) (hs : Strong D Y) : close D X ⊆ Y := by
  have h := (closes D X).2.2 (D.data.principal (Y.subtype B))
    ((D.data.strong_iff _).mp hs) (D.data.meet_eq.mpr (subtype_mono sub))
  have eu := up_mono (show (close D X).subtype B ⊆ Y.subtype B from D.data.meet_eq.mp h)
  rwa [(within D X).up_eq,hy.up_eq] at eu

theorem mono (hy : Within B Y) (sub : X ⊆ Y) : close D X ⊆ close D Y :=
  minimal D (within _ _) (sub.trans (extensive D hy)) (strong _ _)

theorem of_strong (hx : Within B X) (hs : Strong D X) : close D X = X :=
  Subset.antisymm (minimal D hx Subset.rfl hs) (extensive D hx)

@[simp] theorem empty : close D ∅ = ∅ := by
  apply of_strong D (fun x hx => (notMem_empty _ hx).elim)
  unfold Strong
  rw [show (∅ : Finset V).subtype B = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ h => notMem_empty _ (mem_subtype.mp h)]
  exact D.empty_strong

end Closure

open Closure

namespace Extension
variable {D : Node (Subtype B) N} {M : Node (Subtype P) N}
  (h : Extension D M)
include h

theorem closure (hx : Within B X) : close M X = close D X := by
  have hD := within D X
  have sub : close M X ⊆ close D X :=
    minimal M (hD.down h.incl) (extensive D hx)
      ((h.strong_iff_within hD).mpr (Closure.strong D X))
  have hM := hD.mono sub
  exact Subset.antisymm sub
    (minimal D hM (extensive M (hx.down h.incl))
      ((h.strong_iff_within hM).mp (Closure.strong M X)))

end Extension

#print axioms Extension.closure

/-! ## Closed parts of blocks -/

/-- Nonempty principal ideals in a block are blocks. In this formulation,
the closure operation is the already constructed least strong superset.
The canonical table verifies that this agrees with diagram closure. -/
structure BlockRules (D : Node (Subtype B) N) (block : Finset V → Prop) : Prop where
  internal : ∀ X, block X → Within B X
  nonempty : ∀ X, block X → X.Nonempty
  strong : ∀ X, block X → Strong D X
  parts : ∀ X, block X → ∀ Y ⊆ X, Y.Nonempty → block (close D Y)

namespace BlockRules

variable {D : Node (Subtype B) N} {block : Finset V → Prop}
  (r : BlockRules D block)
include r

theorem cut (hx : block X) (ha : Within B A) (hs : Strong D A)
    (ne : (X ∩ A).Nonempty) : block (X ∩ A) := by
  have hb := r.internal X hx
  have subX : X ∩ A ⊆ X := inter_subset_left
  have subA : X ∩ A ⊆ A := inter_subset_right
  have e : close D (X ∩ A) = X ∩ A := Subset.antisymm
    (subset_inter (minimal D hb subX (r.strong X hx)) (minimal D ha subA hs))
    (extensive D (hb.mono subX))
  rw [← e]
  exact r.parts X hx _ subX ne

theorem inside (hy : block Y) (sub : X ⊆ Y) : close D X ⊆ Y :=
  minimal D (r.internal Y hy) sub (r.strong Y hy)

theorem intersection (hx : block X) (hy : block Y) (ne : (X ∩ Y).Nonempty) :
    block (X ∩ Y) :=
  r.cut hx (r.internal Y hy) (r.strong Y hy) ne

/-- Restriction of a block to the other side of an amalgam. -/
theorem cross {other : Finset V → Prop}
    (common : ∀ x, x ∈ A ↔ B x ∧ C x)
    (hs : Strong D A) (agree : ∀ X ⊆ A, block X ↔ other X)
    (hx : block X) (ne : (X.filter C).Nonempty) : other (X.filter C) := by
  have eq : X.filter C = X ∩ A := by
    ext x
    rw [mem_filter,mem_inter,common]
    exact ⟨fun h => ⟨h.1,r.internal _ hx x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq] at ne ⊢
  exact (agree _ inter_subset_right).mp
    (r.cut hx (fun x h => ((common x).mp h).1) hs ne)

/-- A resolved subset in a strong subspace is resolved in the induced
structure. The least containing block is already inside the subspace. -/
theorem resolution (ha : Within B A) (hs : Strong D A) (hx : X.Nonempty)
    (sub : X ⊆ A) (resolved : ∃ Y, block Y ∧ X ⊆ Y) :
    block (close D X) ∧ X ⊆ close D X ∧ close D X ⊆ A ∧
      ∀ Y, block Y → X ⊆ Y → close D X ⊆ Y := by
  obtain ⟨Y,hy,hxy⟩ := resolved
  exact ⟨r.parts Y hy X hxy hx,extensive D (ha.mono sub),minimal D ha sub hs,
    fun _ h h' => r.inside h h'⟩

end BlockRules

universe u

abbrev TupleCode (V : Type) (K : ℕ → Type u) := ∀ n, (Fin (n+1) → V) → K n

variable {K : ℕ → Type u}

/-- Restriction to a block is literal restriction of the tuple table.
Consequently induced decorations agree on nested blocks and on intersections. -/
def restrictCode (code : TupleCode V K) (X : Finset V) : TupleCode (↥X) K :=
  fun n f => code n (Subtype.val ∘ f)

structure Diagrams (V : Type) (K : ℕ → Type u) where
  allowed : ∀ X : Finset V, TupleCode (↥X) K → Prop
  span : ∀ X : Finset V, TupleCode (↥X) K → Finset V → Finset V
  F : ℕ → ℕ

variable {J : Diagrams V K}

/-- Data on a single block. The closure function appearing here is
computed from the finite diagram alone. -/
structure Entry (J : Diagrams V K) (X : Finset V) (code : TupleCode V K) : Prop where
  allowed : J.allowed X (restrictCode code X)
  empty : J.span X (restrictCode code X) ∅ = ∅
  inside : ∀ Y ⊆ X, J.span X (restrictCode code X) Y ⊆ X
  extensive : ∀ Y ⊆ X, Y ⊆ J.span X (restrictCode code X) Y
  intermediate : ∀ Y ⊆ X, ∀ Z, Y ⊆ Z → Z ⊆ J.span X (restrictCode code X) Y →
    J.span X (restrictCode code X) Z = J.span X (restrictCode code X) Y

/-- The four local conditions, with numerical representation and growth
carried by D. The subset of principal span zero is the empty set. -/
structure Decorated (J : Diagrams V K) (D : Node (Subtype B) N)
    (block : Finset V → Prop) (code : TupleCode V K) : Prop where
  internal : ∀ X, block X → Within B X
  nonempty : ∀ X, block X → X.Nonempty
  entry : ∀ X, block X → Entry J X code
  parts : ∀ X, block X → ∀ Y ⊆ X, Y.Nonempty → block (J.span X (restrictCode code X) Y)
  canonical : ∀ X, block X → ∀ Y ⊆ X, D.d (Y.subtype B) =
    J.F (J.span X (restrictCode code X) Y).card
  strong : ∀ X, block X → Strong D X

namespace Decorated
variable {D : Node (Subtype B) N} {M : Node (Subtype P) N} {L : Node (Subtype C) N}
  {b d : Finset V → Prop} {s t z : TupleCode V K}
  (r : Decorated J D b s)
include r

/-- Strong closure and closure calculated in any containing diagram agree. -/
theorem closure (hx : b X) (sub : Y ⊆ X) :
    close D Y = J.span X (restrictCode s X) Y := by
  let Z := J.span X (restrictCode s X) Y
  have en := r.entry X hx
  have hZ : Z ⊆ X := en.inside Y sub
  have hy : Y ⊆ Z := en.extensive Y sub
  have hz : Within B Z := (r.internal X hx).mono hZ
  rcases Y.eq_empty_or_nonempty with he|ne
  · rw [he,Closure.empty,en.empty]
  have strongZ := r.strong Z (r.parts X hx Y sub ne)
  have hc : D.data.IsClosure (Y.subtype B) (Z.subtype B) := by
    apply D.data.canonical_closure (subtype_mono hy) strongZ
    intro W hyw hwz
    have hy' : Y ⊆ up W := by
      have h := up_mono (show Y.subtype B ⊆ W from hyw)
      rwa [((r.internal X hx).mono sub).up_eq] at h
    have hz' : up W ⊆ Z := by
      have h := up_mono (show W ⊆ Z.subtype B from hwz)
      rwa [hz.up_eq] at h
    have e := r.canonical X hx (up W) (hz'.trans hZ)
    rw [subtype_up,en.intermediate Y sub _ hy' hz'] at e
    change D.δ W + W.card = D.δ (Z.subtype B) + (Z.subtype B).card
    rw [D.δ_add,D.δ_add,e,r.canonical X hx Z hZ,en.intermediate Y sub Z hy Subset.rfl]
  exact (within D Y).eq hz (D.data.unique_closure (closes D Y) hc)

theorem rules : BlockRules D b where
  internal := r.internal
  nonempty := r.nonempty
  strong := r.strong
  parts X hx Y h ne := by rw [r.closure hx h]; exact r.parts X hx Y h ne

theorem code_eq (h : ∀ n (x : Fin (n+1) → V), (∀ i, B (x i)) → z n x = s n x)
    (hx : b X) : restrictCode z X = restrictCode s X := by
  funext n x
  exact h n _ (fun i => r.internal X hx _ (x i).property)

omit r [DecidablePred B] in
theorem restrict_iff (g : Decorated J L d t)
    (common : ∀ x, x ∈ A ↔ B x ∧ C x) (agree : ∀ X ⊆ A, b X ↔ d X)
    (hb : Within B X) : (b X ∨ d X) ↔ b X := by
  refine ⟨fun h => h.elim id ?_,Or.inl⟩
  intro hd
  exact (agree X (fun x hx => (common _).mpr ⟨hb _ hx,g.internal _ hd _ hx⟩)).mpr hd

theorem extends_on (ext : Extension D M)
    (code : ∀ n (x : Fin (n+1) → V), (∀ i, B (x i)) → z n x = s n x) (hx : b X) :
    Within P X ∧ X.Nonempty ∧ Entry J X z ∧
      (∀ Y ⊆ X, Y.Nonempty → b (J.span X (restrictCode z X) Y)) ∧
      (∀ Y ⊆ X, M.d (Y.subtype P) = J.F (J.span X (restrictCode z X) Y).card) ∧
      Strong M X := by
  have hv := r.internal X hx
  have eq := r.code_eq code hx
  have en := r.entry X hx
  refine ⟨hv.down ext.incl,r.nonempty X hx,?_,?_,?_,
    (ext.strong_iff_within hv).mpr (r.strong X hx)⟩
  · constructor <;> simp only [eq]
    · exact en.allowed
    · exact en.empty
    · exact en.inside
    · exact en.extensive
    · exact en.intermediate
  · rw [eq]
    exact r.parts X hx
  · intro Y hy
    rw [eq,ext.table _ (hv.mono hy)]
    exact r.canonical X hx Y hy

/-- Any choice of tuple table agreeing on the two sides works. -/
theorem merge (g : Decorated J L d t) (left : Extension D M) (right : Extension L M)
    {m : Finset V → Prop} (union : ∀ X, m X ↔ b X ∨ d X)
    (onB : ∀ n (x : Fin (n+1) → V), (∀ i, B (x i)) → z n x = s n x)
    (onC : ∀ n (x : Fin (n+1) → V), (∀ i, C (x i)) → z n x = t n x) :
    Decorated J M m z := by
  have data : ∀ X, m X →
      Within P X ∧ X.Nonempty ∧ Entry J X z ∧
      (∀ Y ⊆ X, Y.Nonempty → m (J.span X (restrictCode z X) Y)) ∧
      (∀ Y ⊆ X, M.d (Y.subtype P) = J.F (J.span X (restrictCode z X) Y).card) ∧
      Strong M X := by
    intro X hx
    rcases (union X).mp hx with hb|hd
    · obtain ⟨u,v,w,parts,rest⟩ := r.extends_on left onB hb
      exact ⟨u,v,w,fun Y hy ne => (union _).mpr (Or.inl (parts Y hy ne)),rest⟩
    · obtain ⟨u,v,w,parts,rest⟩ := g.extends_on right onC hd
      exact ⟨u,v,w,fun Y hy ne => (union _).mpr (Or.inr (parts Y hy ne)),rest⟩
  exact ⟨fun X h => (data X h).1,fun X h => (data X h).2.1,
    fun X h => (data X h).2.2.1,fun X h => (data X h).2.2.2.1,
    fun X h => (data X h).2.2.2.2.1,fun X h => (data X h).2.2.2.2.2⟩

/-- Strong amalgamation with precisely the old blocks and no new
decoration on any common tuple. The agreement on marks over A is
used to prove that neither side acquires any additional block. -/
theorem amalgamate [Countable (Subtype B)] [Countable (Subtype C)]
    (g : Decorated J L d t)
    (cover : ∀ x, P x ↔ B x ∨ C x)
    (common : ∀ x, x ∈ A ↔ B x ∧ C x)
    (left : Strong D A) (right : Strong L A)
    (agree : ∀ X ⊆ A, D.d (X.subtype B) = L.d (X.subtype C))
    (marks : ∀ X ⊆ A, b X ↔ d X)
    (codes : ∀ n (x : Fin (n+1) → V), (∀ i, x i ∈ A) → s n x = t n x) :
    ∃ (M : Node (Subtype P) N) (z : TupleCode V K),
      Extension D M ∧ Extension L M ∧
      Decorated J M (fun X => b X ∨ d X) z ∧
      (∀ X, Within B X → ((b X ∨ d X) ↔ b X) ∧ close M X = close D X) ∧
      (∀ X, Within C X → ((b X ∨ d X) ↔ d X) ∧ close M X = close L X) ∧
      (∀ n (x : Fin (n+1) → V), (∀ i, B (x i)) → z n x = s n x) ∧
      (∀ n (x : Fin (n+1) → V), (∀ i, C (x i)) → z n x = t n x) := by
  classical
  obtain ⟨M,hD,hL⟩ := Amalgam.amalgamate D L cover common left right agree
  let z : TupleCode V K := fun n x => if ∀ i, B (x i) then s n x else t n x
  have hb : ∀ n (x : Fin (n+1) → V), (∀ i, B (x i)) → z n x = s n x :=
    fun _ _ h => ite_eq_left h
  have hd : ∀ n (x : Fin (n+1) → V), (∀ i, C (x i)) → z n x = t n x := by
    intro n x h
    by_cases h' : ∀ i, B (x i)
    · exact (hb n x h').trans (codes _ _ (fun i => (common _).mpr ⟨h' i,h i⟩))
    exact ite_eq_right h'

  refine ⟨M,z,hD,hL,r.merge g hD hL (fun _ => Iff.rfl) hb hd,?_,?_,hb,hd⟩
  · intro X h
    exact ⟨restrict_iff g common marks h, hD.closure h⟩
  · intro X h
    exact ⟨or_comm.trans (restrict_iff r (fun x => (common x).trans and_comm)
      (fun Y hy => (marks Y hy).symm) h), hL.closure h⟩

end Decorated
end Transfer.Predimension.Amalgam

#print axioms Transfer.Predimension.Amalgam.Decorated.amalgamate
#print axioms Transfer.Predimension.Amalgam.BlockRules.cross

