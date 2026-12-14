-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gc07a484e1bf61
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import VaughtConjecture.Label.Cap
import Mathlib.ModelTheory.Basic
import Mathlib.Logic.Equiv.Fintype
import InfinitaryLogic.Lomega1omega.CountableIndex
import InfinitaryLogic.Lomega1omega.FiniteQuantification


-- VaughtConjecture.Stage.Bountiful
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Scheme.Transport
-- import VaughtConjecture.Stage.Scheme

/-!
# Bountifulness of face restrictions

Roadmap, Layer 1 (bountifulness; restriction and pullback; countable stage types and exact
partial face maps); semantic contract, item 3 (capping is not stage reduction; bountifulness is a
statement about cap balls of lawful labellings, cap by cap); the expositions, §2.

Bountifulness of the rows of a scheme on `n` points (`CellScheme.Rows.IsBountiful` of
`Scheme.rows`) passes to its restriction along every embedding `f : Fin m ↪ Fin n`
(`Scheme.isBountiful_comap`).  The restriction pulls the rows back along the cells visible
through `f` and then reindexes them in increasing order, so this is the pullback of bountifulness
along an embedding of ground sets (`CellScheme.Rows.IsBountiful.comap`) followed by its transport
along an equivalence of cells (`CellScheme.Rows.IsBountiful.reindex`).  No condition on `f` is
needed: in particular the statement holds whether or not the range of `f` is a closed face, and
so whether or not the corresponding face map of stage types is defined.

Capped lifting between two pairs (`CellScheme.Rows.CappedLift`) needs no bountifulness at all:
the restricted rows lift capped between two pairs exactly when the rows lift capped between their
images (`Scheme.cappedLift_comap_iff`), since the cell map of the restriction sends the cells
below a pair onto the cells below its image (`Scheme.image_cellMap_below`).

## References

Bountifulness is [Kni26, Definition 2.5.14]; face restriction is the restriction to a face of the
plan of [Kni26, Definition 3.1.2], and that this restriction is again bountiful is clause 3 of
[Kni26, Proposition 2.6.3].
-/

universe u

namespace VaughtConjecture.Scheme

variable {n m : ℕ} (f : Fin m ↪ Fin n)

/-- The restriction of a scheme with bountiful rows has bountiful rows. -/
theorem isBountiful_comap {S : Scheme.{u} n} (hS : S.rows.IsBountiful) :
    (S.comap f).rows.IsBountiful :=
  (hS.comap f).reindex (S.cellEquiv f)

/-- The restricted rows lift capped from `X` to `Y` exactly when the rows lift capped between the
images of `X` and `Y`.  No bountifulness is assumed. -/
theorem cappedLift_comap_iff (S : Scheme.{u} n) (f : Fin m ↪ Fin n) {X Y : Finset (Fin m) × ℕ}
    (h : X ≤ Y) :
    (S.comap f).rows.CappedLift h ↔
      S.rows.CappedLift (X := Prod.map (Finset.map f) id X) (Y := Prod.map (Finset.map f) id Y)
        ⟨Finset.map_subset_map.mpr h.1, h.2⟩ :=
  CellScheme.Rows.cappedLift_comap_iff (S.isLowerEmbedding_comap f) (S.image_cellMap_below f X)
    (S.image_cellMap_below f Y) rfl

/-- Special case: the restriction of a scheme with the bottom rows has bountiful rows, through
`isBountiful_comap` rather than by recomputing the restricted rows. -/
private theorem isBountiful_comap_of_rows_eq_bot {S : Scheme.{u} n}
    (hS : S.rows = CellScheme.Rows.bot S.toCellScheme) : (S.comap f).rows.IsBountiful :=
  isBountiful_comap f (hS ▸ CellScheme.Rows.isBountiful_bot)

/-- Special case: the restriction of a scheme with the bottom rows has the bottom rows. -/
private theorem comap_rows_of_rows_eq_bot {S : Scheme.{u} n}
    (hS : S.rows = CellScheme.Rows.bot S.toCellScheme) :
    (S.comap f).rows = CellScheme.Rows.bot (S.comap f).toCellScheme := by
  ext s t
  simp [hS]

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Stage.Basic
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.Scheme

/-!
# Stage types, exact partial face maps, and stage reduction

Roadmap, Library conventions (a stage type owns its scheme and label section; face restriction,
stage reduction, and capped observation are different operations) and Layer 1 (countable stage
types and exact partial face maps, preserving undefined faces; stage-reduction coherence);
semantic contract, items 3–4 (a tuple's partial type is exact under face maps; absence of a face
is mathematical information); the expositions, §1.

A **stage type** `t : StageType α n` at stage `α` on `n` points is a scheme on `n` points
(`Scheme n`) together with a label section `t.label` of its cells, subject to the laws: the scheme
is well formed with coded rows, the section is lawful for the rows (`CellScheme.Rows.IsLawful`),
and every label occurs at stage `α` (`Label.AtStage α`: bottom, an ordinal below `α`, or the
formal top).

**Face maps.**  For an embedding `f : Fin m ↪ Fin n`, the face map
`restrictFace f : StageType α n → Option (StageType α m)` is defined exactly when the image of `f`
is a closed face of the type, and then returns the restriction `t.comap f hf` (the restricted
scheme of `Scheme.comap` with the labels of the visible cells); otherwise it is `none`, and this
`none` is part of the data of the type.  The laws are those of an exact partial chart system:

* `restrictFace_refl`: the identity face is defined and returns the type;
* `restrictFace_trans`: if `restrictFace f t = some u` then
  `restrictFace g u = restrictFace (g.trans f) t`, *including definedness*; nothing is claimed when
  the intermediate face is invisible, and indeed a subface of an invisible face may be visible
  (`VaughtConjecture.Stage.Examples`).
  A composite through an invisible face whose range is that whole face stays undefined
  (`restrictFace_trans_eq_none`).

The faces of a stage type form a plan on all of its points (`isPlan`), and the hull of a set in
a restriction is the preimage of the hull of its image (`hull_comap`).  The grades of the cells of
a stage type on `n` points are at most `n` (`grade_le`).

Reindexing along a bijection `e : Fin m ≃ Fin n` is total (`StageType.reindex`); it is the face
map along `e` (`restrictFace_equiv`) and commutes with all face maps (`restrictFace_reindex`,
`map_reindex_restrictFace`).

A cell of full grade `n` of a stage type on `n` points has full scope: its graded index is
`(univ, n)` (`gradedIndex_eq_univ_of_grade_eq`).

**Stage types on no points.**  A stage type on no points has no cells (`card_eq_zero`) and only
the empty face (`faces_eq_of_zero`), so there is exactly one at each stage (`eq_of_zero`); the
empty face of every stage type is closed (`isSome_restrictFace_of_zero`).  Likewise, the first
point of a stage type on two points spans a closed face, singletons being closed in a plan
(`exists_restrictFace_castSuccEmb_of_two`).

**Stage reduction.**  At a stage `β` that is zero or a limit (`Order.IsSuccPrelimit β`), the
reduction `t.reduce hβ : StageType β n` keeps the scheme and rows and applies `Label.reduce β`
to the section.  The reduced section is lawful (`CellScheme.Rows.IsLawful.reduce`, in
`VaughtConjecture.Scheme.Row`): the order and availability laws need only that reduction
preserves self-visibility and is monotone, while locality uses the reduction rule
`Label.TransformsTo.reduce` [Kni26, §3.1], which holds because stage reduction to a stage that is
zero or a limit commutes with visibility replacement.
At a successor stage `γ + 1` this fails: visibility replacement changes the finite part of an
ordinal label and can move a label below `γ + 1` to one at or above it, so reduction and the
transformation relation do not commute, and the reduction of a lawful section need not be lawful:
the section of a stage type at stage `3` on two points, with labels `1` and `2`, reduces at stage
`2` to a section that is not lawful (`VaughtConjecture.Stage.Examples`).  Stage types are
therefore reduced only to stages that are zero or limits, as in [Kni26, §3.1].  Reductions
compose (`reduce_reduce`), reduction to the stage of the type is the identity (`reduce_self`), and
reduction commutes with face maps (`restrictFace_reduce`) and reindexing (`reindex_reduce`).  In
particular, if `q` restricts along `f` to `p`, a stage type reducing to `q` restricts along `f` to
a stage type reducing to `p` (`exists_restrictFace_reduce_eq`).
Reduction to a stage at least the stage of the type changes no label (`reduce_label_of_le`) and
only relabels the stage: `t.reduce hβ = t.castLE hαβ` (`reduce_eq_castLE`), where `t.castLE hαβ`
reads a stage type at stage `α` as one at the larger stage `β`, with the same scheme and labels;
relabelling is invisible to reduction (`reduce_castLE`).

**Stage types from lawful sections.**  At a stage `α` that is zero or a limit, a well-formed
scheme with coded rows and a lawful section `ρ` give the stage type `ofIsLawful` with the
reduction of `ρ` as labels; if `ρ` extends the labels of `p` along a closed face, its face there
is `p` (`restrictFace_ofIsLawful`).  Stage reduction is `ofIsLawful` applied to the labels of a
type (`reduce_eq_ofIsLawful`).

## References

Stage types are [Kni26, Definition 3.1.1], stage reduction is [Kni26, Definition 3.1.2], and the
face maps are the horizontal restrictions of [Kni26, Definitions 3.1.2 and 3.1.5] (the
restriction to a face of the plan, and its transport along a one-to-one map).
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### Stage types -/

/-- A **stage type** at stage `α` on `n` points [Kni26, §3.1]: a scheme on `n` points with a label
section of its cells; the scheme is well formed with coded rows, the section is lawful, and every
label occurs at stage `α`. -/
structure StageType (α : Ordinal.{u}) (n : ℕ) extends Scheme.{u} n where
  /-- The label of each cell. -/
  label : Fin card → Label.{u}
  /-- The scheme is well formed. -/
  isWellFormed : toScheme.IsWellFormed
  /-- The rows are coded. -/
  isCoded : toScheme.IsCoded
  /-- The label section is lawful for the rows. -/
  isLawful : rows.IsLawful label
  /-- Every label occurs at stage `α`. -/
  atStage (d : Fin card) : AtStage α (label d)

namespace StageType

variable {α β γ : Ordinal.{u}} {n m k : ℕ}

/-- **Extensionality** for stage types: equal schemes and equal labels at cells with equal
positions. -/
@[ext (iff := false)] theorem ext {t u : StageType.{u} α n} (h : t.toScheme = u.toScheme)
    (hl : ∀ (i : Fin t.card) (j : Fin u.card), (i : ℕ) = j → t.label i = u.label j) : t = u := by
  obtain ⟨S, p, _, _, _, _⟩ := t
  obtain ⟨S', p', _, _, _, _⟩ := u
  obtain rfl : S = S' := h
  obtain rfl : p = p' := funext fun i ↦ hl i i rfl
  rfl

/-- Equal stage types have equal labels at cells with equal positions. -/
theorem label_congr {t t' : StageType.{u} α n} (h : t = t') {i : Fin t.card} {j : Fin t'.card}
    (hij : (i : ℕ) = j) : t.label i = t'.label j := by
  subst h
  rw [Fin.ext hij]

/-- The whole ground set is a face of a stage type. -/
theorem univ_mem_faces (t : StageType.{u} α n) : (univ : Finset (Fin n)) ∈ t.toCellScheme.faces :=
  t.isWellFormed.univ_mem_faces

/-- The faces of a stage type form a plan on all of its points. -/
theorem isPlan (t : StageType.{u} α n) : Geometry.IsPlan univ t.toCellScheme.faces :=
  t.isWellFormed.isPlan

/-- The grades of the cells of a stage type on `n` points are at most `n`. -/
theorem grade_le (t : StageType.{u} α n) (d : Fin t.card) : t.toCellScheme.grade d ≤ n :=
  (t.isWellFormed.isWellFormed.grade_le_card d).trans ((card_le_univ _).trans_eq
    (Fintype.card_fin n))

/-! ### Restriction to a closed face -/

variable (t : StageType.{u} α n) (f : Fin m ↪ Fin n) (g : Fin k ↪ Fin m)

/-- The **restriction** of a stage type to the closed face spanned by `f`: the restricted scheme
and the labels of the visible cells. -/
noncomputable def comap (hf : univ.map f ∈ t.toCellScheme.faces) : StageType.{u} α m where
  toScheme := t.toScheme.comap f
  label i := t.label (t.cellMap f i)
  isWellFormed := t.isWellFormed.comap f hf
  isCoded := t.isCoded.comap f
  isLawful := t.isLawful.comap (t.isLowerEmbedding_comap f)
  atStage _ := t.atStage _

/-- The scheme of a restriction is the restricted scheme. -/
@[simp] theorem comap_toScheme (hf : univ.map f ∈ t.toCellScheme.faces) :
    (t.comap f hf).toScheme = t.toScheme.comap f := rfl

/-- The labels of a restriction are the labels of the visible cells. -/
@[simp] theorem comap_label (hf : univ.map f ∈ t.toCellScheme.faces)
    (i : Fin (t.comap f hf).card) : (t.comap f hf).label i = t.label (t.cellMap f i) := rfl

/-- Restriction along the identity is the identity. -/
@[simp] theorem comap_refl
    (hf : univ.map (Function.Embedding.refl (Fin n)) ∈ t.toCellScheme.faces) :
    t.comap (Function.Embedding.refl (Fin n)) hf = t := by
  refine ext (t.toScheme.comap_refl) fun i j h ↦ ?_
  simp only [comap_label]
  congr 1
  exact (t.cellMap_eq_of_strictMono _ strictMono_id (fun d ↦ by
    simp [Function.Embedding.coe_refl]) h.symm).symm

/-- A face spanned by `g` is closed in the restriction to the face spanned by `f` exactly when the
face spanned by the composite is closed in the type. -/
theorem map_univ_mem_comap_faces_iff (hf : univ.map f ∈ t.toCellScheme.faces) :
    univ.map g ∈ (t.comap f hf).toCellScheme.faces ↔
      univ.map (g.trans f) ∈ t.toCellScheme.faces := by
  simp [map_map]

/-- Two restrictions compose to the restriction along the composite. -/
@[simp] theorem comap_comap (hf : univ.map f ∈ t.toCellScheme.faces)
    (hg : univ.map g ∈ (t.comap f hf).toCellScheme.faces) :
    (t.comap f hf).comap g hg =
      t.comap (g.trans f) ((t.map_univ_mem_comap_faces_iff f g hf).mp hg) := by
  refine ext (t.toScheme.comap_comap f g) fun i j h ↦ ?_
  simp only [comap_label]
  congr 1
  exact t.cellMap_eq_of_strictMono _
    ((t.cellMap f).strictMono.comp ((t.toScheme.comap f).cellMap g).strictMono)
    (t.mem_range_cellMap_comp_iff f g) h

/-- **Hulls in a restriction.**  The hull of a set of points in the restriction of a stage type to
a closed face is the preimage of the hull of its image (`Geometry.hull_preimage`). -/
theorem hull_comap (hf : univ.map f ∈ t.toCellScheme.faces) (G : Finset (Fin m)) :
    Geometry.hull univ (t.comap f hf).toCellScheme.faces G =
      (Geometry.hull univ t.toCellScheme.faces (G.map f)).preimage f f.injective.injOn := by
  have hfaces : (t.comap f hf).toCellScheme.faces =
      t.toCellScheme.faces.preimage (Finset.map f) (map_injective f).injOn := by
    ext C
    simp
  rw [hfaces, ← Geometry.hull_preimage t.isPlan.infClosed (by rwa [preimage_univ]) (by simp),
    preimage_univ]

/-! ### Exact partial face maps -/

/-- The **face map** along `f : Fin m ↪ Fin n` [Kni26, §3.1]: the restriction of a
stage type to the face spanned by `f` when that face is closed, and `none` when it is not. -/
noncomputable def restrictFace (f : Fin m ↪ Fin n) (t : StageType.{u} α n) :
    Option (StageType.{u} α m) :=
  if hf : univ.map f ∈ t.toCellScheme.faces then some (t.comap f hf) else none

/-- The face map at a closed face is the restriction. -/
theorem restrictFace_of_mem (hf : univ.map f ∈ t.toCellScheme.faces) :
    restrictFace f t = some (t.comap f hf) := by
  simp [restrictFace, hf]

/-- The face map at a face that is not closed is undefined. -/
theorem restrictFace_of_notMem (hf : univ.map f ∉ t.toCellScheme.faces) :
    restrictFace f t = none := by
  simp [restrictFace, hf]

/-- The face map is defined exactly at the closed faces. -/
@[simp] theorem isSome_restrictFace_iff :
    (restrictFace f t).isSome ↔ univ.map f ∈ t.toCellScheme.faces := by
  by_cases hf : univ.map f ∈ t.toCellScheme.faces
  · simp [restrictFace_of_mem t f hf, hf]
  · simp [restrictFace_of_notMem t f hf, hf]

/-- The face map is undefined exactly at the faces that are not closed. -/
@[simp] theorem restrictFace_eq_none_iff :
    restrictFace f t = none ↔ univ.map f ∉ t.toCellScheme.faces := by
  rw [← isSome_restrictFace_iff, Option.not_isSome_iff_eq_none]

/-- The value of the face map, when defined, is the restriction. -/
theorem restrictFace_eq_some_iff {u : StageType.{u} α m} :
    restrictFace f t = some u ↔ ∃ hf : univ.map f ∈ t.toCellScheme.faces, t.comap f hf = u := by
  by_cases hf : univ.map f ∈ t.toCellScheme.faces
  · simp [restrictFace_of_mem t f hf, hf]
  · simp [restrictFace_of_notMem t f hf, hf]

variable {N : ℕ} in
/-- A face along an embedding carries the labels and grades of its cells, at their positions. -/
theorem exists_cellMap_of_restrictFace_eq {Q : StageType.{u} α N} {g : Fin k ↪ Fin N}
    {P : StageType.{u} α k} (h : restrictFace g Q = some P) (i : Fin P.card) :
    ∃ j : Fin (Q.toScheme.comap g).card, (j : ℕ) = i ∧ Q.label (Q.cellMap g j) = P.label i ∧
      Q.toCellScheme.grade (Q.cellMap g j) = P.toCellScheme.grade i := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff Q g).mp h
  exact ⟨i, rfl, rfl, rfl⟩

/-- Definedness of the face map depends only on the face. -/
theorem isSome_restrictFace_congr {f' : Fin k ↪ Fin n} (h : univ.map f = univ.map f') :
    (restrictFace f t).isSome ↔ (restrictFace f' t).isSome := by
  simp [h]

/-- **Identity law**: the face map along the identity is defined and returns the type. -/
@[simp] theorem restrictFace_refl : restrictFace (Function.Embedding.refl (Fin n)) t = some t := by
  have hf : univ.map (Function.Embedding.refl (Fin n)) ∈ t.toCellScheme.faces := by
    simpa using t.univ_mem_faces
  rw [restrictFace_of_mem t _ hf, comap_refl]

/-- **Guarded composition law**: if the face map along `f` is defined with value `u`, then the
face map along `g` at `u` is the face map along the composite, including definedness. -/
theorem restrictFace_trans {u : StageType.{u} α m} (hu : restrictFace f t = some u) :
    restrictFace g u = restrictFace (g.trans f) t := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp hu
  have hiff := t.map_univ_mem_comap_faces_iff f g hf
  by_cases hgf : univ.map (g.trans f) ∈ t.toCellScheme.faces
  · rw [restrictFace_of_mem _ g (hiff.mpr hgf), restrictFace_of_mem t _ hgf, comap_comap]
  · rw [restrictFace_of_notMem _ g (mt hiff.mp hgf), restrictFace_of_notMem t _ hgf]

/-- The guarded composition law in `Option.bind` form: face maps along `f` and then `g` compose to
the face map along the composite whenever the first is defined, and to `none` otherwise. -/
theorem bind_restrictFace :
    (restrictFace f t).bind (restrictFace g) =
      if univ.map f ∈ t.toCellScheme.faces then restrictFace (g.trans f) t else none := by
  by_cases hf : univ.map f ∈ t.toCellScheme.faces
  · simp only [hf, ↓reduceIte, restrictFace_of_mem t f hf, Option.bind_some]
    exact restrictFace_trans t f g (restrictFace_of_mem t f hf)
  · simp only [hf, ↓reduceIte, restrictFace_of_notMem t f hf, Option.bind_none]

/-- A composite through an undefined face that covers the whole face is undefined. -/
theorem restrictFace_trans_eq_none (hf : restrictFace f t = none)
    (hg : Function.Surjective g) : restrictFace (g.trans f) t = none := by
  have h : univ.map (g.trans f) = univ.map f := by
    rw [← map_map, map_univ_of_surjective hg]
  rw [restrictFace_eq_none_iff, h]
  exact (restrictFace_eq_none_iff t f).mp hf

/-! ### Cells of full grade -/

/-- **Full grade means full scope**: a cell of grade `n` of a stage type on `n` points has graded
index `(univ, n)`, since its grade is at most the size of its scope. -/
theorem gradedIndex_eq_univ_of_grade_eq (t : StageType.{u} α n) {d : Fin t.card}
    (h : t.toCellScheme.grade d = n) : t.toCellScheme.gradedIndex d = (univ, n) := by
  refine Prod.ext (eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)) h
  rw [Fintype.card_fin]
  exact h.ge.trans (t.isWellFormed.isWellFormed.grade_le_card d)

/-! ### Stage types on no points -/

/-- A stage type on no points has no cells: a cell would have a positive grade at most the size of
its scope, which is empty. -/
theorem card_eq_zero (t : StageType.{u} α 0) : t.card = 0 := by
  by_contra h
  have d : Fin t.card := ⟨0, Nat.pos_of_ne_zero h⟩
  have hle := t.isWellFormed.isWellFormed.grade_le_card d
  have hpos := t.isWellFormed.isWellFormed.grade_pos d
  have hs : t.toCellScheme.scope d = ∅ := eq_empty_of_isEmpty _
  rw [hs, card_empty] at hle
  omega

/-- The faces of a stage type on no points: only the empty face. -/
theorem faces_eq_of_zero (t : StageType.{u} α 0) : t.toCellScheme.faces = {∅} := by
  ext C
  simp only [mem_singleton]
  refine ⟨fun _ ↦ eq_empty_of_isEmpty C, ?_⟩
  rintro rfl
  exact t.isWellFormed.isWellFormed.isPlan.empty_mem

/-- **There is only one stage type on no points** at each stage. -/
theorem eq_of_zero (t t' : StageType.{u} α 0) : t = t' := by
  have hc := t.card_eq_zero
  have hc' := t'.card_eq_zero
  refine ext (Scheme.ext (hc.trans hc'.symm) (by rw [t.isWellFormed.ground_eq,
    t'.isWellFormed.ground_eq]) (by rw [t.faces_eq_of_zero, t'.faces_eq_of_zero])
    (fun i ↦ (hc ▸ i).elim0) (fun i ↦ (hc ▸ i).elim0) (fun s ↦ (hc ▸ s).elim0))
    fun i ↦ (hc ▸ i).elim0

/-- The empty face of a stage type is defined. -/
theorem isSome_restrictFace_of_zero (t : StageType.{u} α n) (e : Fin 0 ↪ Fin n) :
    (restrictFace e t).isSome := by
  rw [isSome_restrictFace_iff, univ_eq_empty, map_empty]
  exact t.isWellFormed.isWellFormed.isPlan.empty_mem

/-- The first point of a two-point type spans a closed face: singletons are closed in a plan. -/
theorem exists_restrictFace_castSuccEmb_of_two (t : StageType.{u} α 2) :
    ∃ p, restrictFace (Fin.castSuccEmb : Fin 1 ↪ Fin 2) t = some p := by
  refine Option.isSome_iff_exists.mp ((isSome_restrictFace_iff _ _).mpr ?_)
  rw [show univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) = {0} by decide]
  exact t.isPlan.singleton_mem (mem_univ 0)

/-! ### Reindexing along bijections -/

/-- **Reindexing** a stage type along a bijection `e : Fin m ≃ Fin n` of points: the face map
along `e`, which is always defined. -/
noncomputable def reindex (e : Fin m ≃ Fin n) : StageType.{u} α m :=
  t.comap e.toEmbedding (by simpa [map_univ_equiv] using t.univ_mem_faces)

/-- The scheme of a reindexed stage type is the restricted scheme. -/
@[simp] theorem reindex_toScheme (e : Fin m ≃ Fin n) :
    (t.reindex e).toScheme = t.toScheme.comap e.toEmbedding := rfl

/-- The labels of a reindexed stage type are the labels of the corresponding cells. -/
@[simp] theorem reindex_label (e : Fin m ≃ Fin n) (i : Fin (t.reindex e).card) :
    (t.reindex e).label i = t.label (t.cellMap e.toEmbedding i) := rfl

/-- The face map along a bijection is reindexing. -/
@[simp] theorem restrictFace_equiv (e : Fin m ≃ Fin n) :
    restrictFace e.toEmbedding t = some (t.reindex e) :=
  restrictFace_of_mem _ _ _

/-- The face map after reindexing is the face map along the composite. -/
theorem restrictFace_reindex (e : Fin m ≃ Fin n) :
    restrictFace g (t.reindex e) = restrictFace (g.trans e.toEmbedding) t :=
  restrictFace_trans t _ g (t.restrictFace_equiv e)

/-- Reindexing after the face map is the face map along the composite. -/
theorem map_reindex_restrictFace (e : Fin k ≃ Fin m) :
    (restrictFace f t).map (reindex · e) = restrictFace (e.toEmbedding.trans f) t := by
  cases hu : restrictFace f t with
  | none =>
    exact (restrictFace_trans_eq_none t f e.toEmbedding hu e.surjective).symm
  | some u =>
    rw [Option.map_some, ← restrictFace_trans t f _ hu, restrictFace_equiv]

/-- Reindexing along the identity is the identity. -/
@[simp] theorem reindex_refl : t.reindex (Equiv.refl (Fin n)) = t :=
  t.comap_refl _

/-- Reindexing twice is reindexing along the composite. -/
@[simp] theorem reindex_reindex (e : Fin m ≃ Fin n) (e' : Fin k ≃ Fin m) :
    (t.reindex e).reindex e' = t.reindex (e'.trans e) := by
  have h := t.restrictFace_reindex e'.toEmbedding e
  rw [restrictFace_equiv, ← Equiv.trans_toEmbedding, restrictFace_equiv] at h
  exact Option.some_injective _ h

section ReindexRows

variable {k : ℕ}

/-- **Rows under reindexing**: the row of a cell of `t.reindex σ` at a cell is the row of the
corresponding cells of `t`. -/
theorem rowAt_reindex (t : StageType.{u} α k) (σ : Equiv.Perm (Fin k))
    (i j : Fin (t.reindex σ).card) :
    (t.reindex σ).rowAt i j =
      t.rowAt (t.toScheme.cellMap σ.toEmbedding i) (t.toScheme.cellMap σ.toEmbedding j) := by
  have hle := t.toScheme.isLowerEmbedding_comap σ.toEmbedding
  change (t.toScheme.comap σ.toEmbedding).rowAt i j = t.rowAt _ _
  unfold Scheme.rowAt
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hle.le_iff j i).mpr h1) h2
  · exact absurd ((hle.le_iff j i).mp h2) h1
  · rfl

/-- **Below under reindexing**: a cell of `t.reindex σ` lies below another exactly when the
corresponding cells of `t` do. -/
theorem mem_below_reindex_iff (t : StageType.{u} α k) (σ : Equiv.Perm (Fin k))
    (i j : Fin (t.reindex σ).card) :
    j ∈ (t.reindex σ).toCellScheme.below ((t.reindex σ).toCellScheme.gradedIndex i) ↔
      t.toScheme.cellMap σ.toEmbedding j ∈
        t.toCellScheme.below (t.toCellScheme.gradedIndex (t.toScheme.cellMap σ.toEmbedding i)) :=
  ((t.toScheme.isLowerEmbedding_comap σ.toEmbedding).le_iff j i).symm

end ReindexRows

/-! ### Stage reduction -/

/-- **Stage reduction** of a stage type to a stage `β` that is zero or a limit [Kni26, §3.1]: the
same scheme and rows, with every label reduced to stage `β`. -/
noncomputable def reduce (hβ : Order.IsSuccPrelimit β) : StageType.{u} β n where
  toScheme := t.toScheme
  label := Label.reduce β ∘ t.label
  isWellFormed := t.isWellFormed
  isCoded := t.isCoded
  isLawful := t.isLawful.reduce hβ
  atStage _ := atStage_reduce β _

/-- Stage reduction keeps the scheme. -/
@[simp] theorem reduce_toScheme (hβ : Order.IsSuccPrelimit β) :
    (t.reduce hβ).toScheme = t.toScheme := rfl

/-- Stage reduction reduces each label. -/
@[simp] theorem reduce_label (hβ : Order.IsSuccPrelimit β) (d : Fin t.card) :
    (t.reduce hβ).label d = Label.reduce β (t.label d) := rfl

/-- **Coherence of stage reduction**: reducing to `β` and then to a lower stage `γ` is reducing
to `γ`. -/
theorem reduce_reduce (hβ : Order.IsSuccPrelimit β) (hγ : Order.IsSuccPrelimit γ) (hγβ : γ ≤ β) :
    (t.reduce hβ).reduce hγ = t.reduce hγ :=
  ext rfl fun i j h ↦ by
    rw [Fin.ext h]
    exact reduce_reduce_of_le hγβ _

/-- Reduction to the stage of the type is the identity. -/
@[simp] theorem reduce_self (hα : Order.IsSuccPrelimit α) : t.reduce hα = t :=
  ext rfl fun i j h ↦ by
    rw [Fin.ext h]
    exact (t.atStage _).reduce_eq

/-- Reduction to a stage at least the stage of the type does not change the labels. -/
theorem reduce_label_of_le (hβ : Order.IsSuccPrelimit β) (hαβ : α ≤ β) (d : Fin t.card) :
    (t.reduce hβ).label d = t.label d :=
  ((t.atStage d).mono hαβ).reduce_eq

/-- A stage type at stage `α` read at a larger stage `β`: the same scheme and labels, each of
which occurs at stage `β`. -/
def castLE (h : α ≤ β) : StageType.{u} β n :=
  { t with atStage := fun d ↦ (t.atStage d).mono h }

/-- Relabelling the stage keeps the scheme. -/
@[simp] theorem castLE_toScheme (h : α ≤ β) : (t.castLE h).toScheme = t.toScheme := rfl

/-- Relabelling the stage keeps the labels. -/
@[simp] theorem castLE_label (h : α ≤ β) (d : Fin t.card) : (t.castLE h).label d = t.label d :=
  rfl

/-- Relabelling to the same stage is the identity. -/
@[simp] theorem castLE_refl : t.castLE le_rfl = t := rfl

/-- Relabelling twice is relabelling once. -/
@[simp] theorem castLE_castLE (h : α ≤ β) (h' : β ≤ γ) :
    (t.castLE h).castLE h' = t.castLE (h.trans h') :=
  rfl

/-- **Reduction to a larger stage only relabels the stage**: for `α ≤ β`, the reduction of a
stage type at stage `α` to `β` is the type itself, read at stage `β`. -/
theorem reduce_eq_castLE (hβ : Order.IsSuccPrelimit β) (h : α ≤ β) :
    t.reduce hβ = t.castLE h :=
  ext rfl fun i j hij ↦ by
    rw [Fin.ext hij]
    exact t.reduce_label_of_le hβ h j

/-- Reduction does not see the stage at which a type is read. -/
@[simp] theorem reduce_castLE (h : α ≤ β) (hγ : Order.IsSuccPrelimit γ) :
    (t.castLE h).reduce hγ = t.reduce hγ :=
  rfl

/-- Stage reduction commutes with restriction to a closed face. -/
theorem comap_reduce (hβ : Order.IsSuccPrelimit β) (hf : univ.map f ∈ t.toCellScheme.faces) :
    (t.reduce hβ).comap f hf = (t.comap f hf).reduce hβ := rfl

/-- **Stage reduction commutes with face maps**, including definedness. -/
theorem restrictFace_reduce (hβ : Order.IsSuccPrelimit β) :
    restrictFace f (t.reduce hβ) = (restrictFace f t).map (reduce · hβ) := by
  by_cases hf : univ.map f ∈ t.toCellScheme.faces
  · rw [restrictFace_of_mem (t.reduce hβ) f hf, restrictFace_of_mem t f hf, Option.map_some,
      comap_reduce]
  · rw [restrictFace_of_notMem (t.reduce hβ) f hf, restrictFace_of_notMem t f hf,
      Option.map_none]

/-- The face along `f` of a stage type at `α` reducing to `q` reduces to the face of `q`: if `q`
restricts to `p` along `f` and `Q` reduces to `q`, then `Q` restricts along `f` to a stage type
reducing to `p`. -/
theorem exists_restrictFace_reduce_eq {α β : Ordinal.{u}} {k m : ℕ} {q : StageType.{u} β m}
    {f : Fin k ↪ Fin m} {p : StageType.{u} β k} {hβ : Order.IsSuccPrelimit β}
    (hfp : restrictFace f q = some p) {Q : StageType.{u} α m}
    (hQ : Q.reduce hβ = q) : ∃ P, restrictFace f Q = some P ∧ P.reduce hβ = p := by
  have h := restrictFace_reduce Q f hβ
  rw [hQ, hfp] at h
  exact Option.map_eq_some_iff.mp h.symm

/-- Stage reduction commutes with reindexing. -/
theorem reindex_reduce (hβ : Order.IsSuccPrelimit β) (e : Fin m ≃ Fin n) :
    (t.reduce hβ).reindex e = (t.reindex e).reduce hβ := rfl

/-! ### Stage types from lawful sections -/

/-- The stage type at a zero-or-limit stage `α` on a well-formed scheme with coded rows, with the
stage reduction of a lawful section `ρ` as labels. -/
noncomputable def ofIsLawful (hα : Order.IsSuccPrelimit α) (S : Scheme.{u} n)
    (hw : S.IsWellFormed) (hc : S.IsCoded) (ρ : Fin S.card → Label.{u})
    (hρ : S.rows.IsLawful ρ) : StageType.{u} α n where
  toScheme := S
  label := Label.reduce α ∘ ρ
  isWellFormed := hw
  isCoded := hc
  isLawful := hρ.reduce hα
  atStage _ := atStage_reduce α _

section OfIsLawful

variable (hα : Order.IsSuccPrelimit α) (S : Scheme.{u} n) (hw : S.IsWellFormed) (hc : S.IsCoded)
  (ρ : Fin S.card → Label.{u}) (hρ : S.rows.IsLawful ρ)

/-- The scheme of `ofIsLawful` is the given scheme. -/
@[simp] theorem ofIsLawful_toScheme : (ofIsLawful hα S hw hc ρ hρ).toScheme = S := rfl

/-- The labels of `ofIsLawful` are the reduced labels of the section. -/
@[simp] theorem ofIsLawful_label (d : Fin S.card) :
    (ofIsLawful hα S hw hc ρ hρ).label d = Label.reduce α (ρ d) := rfl

variable {S hw hc ρ hρ}

/-- A stage type built from a lawful section extending the labels of `p` along a closed face has
the face `p` there. -/
theorem restrictFace_ofIsLawful {f : Fin m ↪ Fin n} (hf : univ.map f ∈ S.toCellScheme.faces)
    {p : StageType.{u} α m} (hp : S.comap f = p.toScheme)
    (hext : ∀ (i : Fin (S.comap f).card) (j : Fin p.card), (i : ℕ) = j →
      ρ (S.cellMap f i) = p.label j) :
    restrictFace f (ofIsLawful hα S hw hc ρ hρ) = some p := by
  rw [restrictFace_of_mem _ f hf]
  refine congrArg some (ext hp fun i j hij ↦ ?_)
  exact (congrArg (Label.reduce α) (hext i j hij)).trans (p.atStage j).reduce_eq

end OfIsLawful

/-- **Stage reduction through `ofIsLawful`**: the stage reduction of a type is `ofIsLawful`
applied to its own labels. -/
theorem reduce_eq_ofIsLawful (hβ : Order.IsSuccPrelimit β) (t : StageType.{u} α n) :
    t.reduce hβ = ofIsLawful hβ t.toScheme t.isWellFormed t.isCoded t.label t.isLawful :=
  rfl

/-! ### Cells visible through a face -/

/-- **Labels of a face type transport to the cells visible through it.** -/
theorem label_of_restrictFace {n m : ℕ} {Am : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {t : StageType.{u} α m} (hf : StageType.restrictFace f Am = some t)
    (P : ℕ → Label.{u} → Prop) (hP : ∀ i, P (t.toCellScheme.grade i) (t.label i))
    {d : Fin Am.card} (hd : (Am.toCellScheme.scope d : Set (Fin n)) ⊆ Set.range f) :
    P (Am.toCellScheme.grade d) (Am.label d) := by
  obtain ⟨hf', rfl⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  obtain ⟨i, rfl⟩ : d ∈ Set.range (Am.cellMap f) := by
    rw [Scheme.range_cellMap]; exact Scheme.mem_visibleCells.mpr hd
  exact hP i

/-- **Rows of a face type transport to the cells visible through it.** -/
theorem row_of_restrictFace {n m : ℕ} {Am : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {t : StageType.{u} α m} (hf : StageType.restrictFace f Am = some t)
    (P : ℕ → ℕ → Label.{u} → Prop)
    (hP : ∀ s (i : t.toCellScheme.below (t.toCellScheme.gradedIndex s)),
      P (t.toCellScheme.grade s) (t.toCellScheme.grade i) (t.rows.row s i))
    {s : Fin Am.card} (hs : (Am.toCellScheme.scope s : Set (Fin n)) ⊆ Set.range f)
    (i : Am.toCellScheme.below (Am.toCellScheme.gradedIndex s)) :
    P (Am.toCellScheme.grade s) (Am.toCellScheme.grade i) (Am.rows.row s i) := by
  obtain ⟨hf', rfl⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  obtain ⟨s', rfl⟩ : s ∈ Set.range (Am.cellMap f) := by
    rw [Scheme.range_cellMap]; exact Scheme.mem_visibleCells.mpr hs
  obtain ⟨i', hi'⟩ : i.1 ∈ Set.range (Am.cellMap f) := by
    rw [Scheme.range_cellMap]
    exact Scheme.mem_visibleCells.mpr ((coe_subset.mpr i.2.1).trans hs)
  have hmem : i' ∈ (Am.toScheme.comap f).toCellScheme.below
      ((Am.toScheme.comap f).toCellScheme.gradedIndex s') := by
    refine ((Am.toScheme.isLowerEmbedding_comap f).le_iff i' s').mp ?_
    rw [hi']; exact i.2
  have h := hP s' ⟨i', hmem⟩
  have hrow : (Am.comap f hf').rows.row s' ⟨i', hmem⟩ = Am.rows.row (Am.cellMap f s') i :=
    Am.rows.row_congr rfl hi'
  have hgr : (Am.comap f hf').toCellScheme.grade i' = Am.toCellScheme.grade i.1 := by
    rw [← hi']; rfl
  rw [hrow, hgr] at h
  exact h

/-- **Cells of grade `k` visible through a face whose type has one cell at each graded index of
grade `k` are determined by their graded indices.** -/
theorem eq_of_gradedIndex_eq_of_restrictFace_of_grade {n m k : ℕ} {Am : StageType.{u} α n}
    {f : Fin m ↪ Fin n} {t : StageType.{u} α m} (hf : StageType.restrictFace f Am = some t)
    (ht : ∀ i i', t.toCellScheme.gradedIndex i = t.toCellScheme.gradedIndex i' →
      t.toCellScheme.grade i = k → i = i')
    {z z' : Fin Am.card}
    (hz : (Am.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f)
    (hz' : (Am.toCellScheme.scope z' : Set (Fin n)) ⊆ Set.range f)
    (hzk : Am.toCellScheme.grade z = k)
    (h : Am.toCellScheme.gradedIndex z = Am.toCellScheme.gradedIndex z') : z = z' := by
  obtain ⟨hf', rfl⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  obtain ⟨i, rfl⟩ : z ∈ Set.range (Am.cellMap f) := by
    rw [Scheme.range_cellMap]; exact Scheme.mem_visibleCells.mpr hz
  obtain ⟨i', rfl⟩ : z' ∈ Set.range (Am.cellMap f) := by
    rw [Scheme.range_cellMap]; exact Scheme.mem_visibleCells.mpr hz'
  have hk : (Am.comap f hf').toCellScheme.grade i = k :=
    (congrArg Prod.snd (Am.toScheme.map_comap_gradedIndex f i)).trans hzk
  rw [← Am.toScheme.map_comap_gradedIndex f i, ← Am.toScheme.map_comap_gradedIndex f i'] at h
  have hinj : Function.Injective (Prod.map (Finset.map f) (id : ℕ → ℕ)) :=
    (Finset.map_injective f).prodMap Function.injective_id
  exact congrArg _ (ht i i' (hinj h) hk)

/-- **Cells visible through a face whose type has one cell at each graded index have distinct
graded indices.** -/
theorem eq_of_gradedIndex_eq_of_restrictFace {n m : ℕ} {Am : StageType.{u} α n}
    {f : Fin m ↪ Fin n} {t : StageType.{u} α m} (hf : StageType.restrictFace f Am = some t)
    (ht : Function.Injective t.toCellScheme.gradedIndex) {z z' : Fin Am.card}
    (hz : (Am.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f)
    (hz' : (Am.toCellScheme.scope z' : Set (Fin n)) ⊆ Set.range f)
    (h : Am.toCellScheme.gradedIndex z = Am.toCellScheme.gradedIndex z') : z = z' :=
  eq_of_gradedIndex_eq_of_restrictFace_of_grade hf (fun _ _ hii' _ ↦ ht hii') hz hz' rfl h

end StageType

/-! ### The cells of a face of a stage type -/

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ} {D : StageType.{u} α n} {f : Fin m ↪ Fin n}
  {t : StageType.{u} α m}

/-- The scheme of a face is the restriction of the scheme. -/
theorem comap_toScheme_of_restrictFace (h : restrictFace f D = some t) :
    D.toScheme.comap f = t.toScheme := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp h
  rfl

/-- The cell of `D` at a cell of its face `t` along `f`. -/
noncomputable def faceCell (h : restrictFace f D = some t) (i : Fin t.card) : Fin D.card :=
  D.toScheme.faceCell f (comap_toScheme_of_restrictFace h) i

/-- The label of a cell of a face is its label in the face. -/
@[simp] theorem label_faceCell (h : restrictFace f D = some t) (i : Fin t.card) :
    D.label (faceCell h i) = t.label i := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp h
  rfl

/-- The grade of a cell of a face is its grade in the face. -/
@[simp] theorem grade_faceCell (h : restrictFace f D = some t) (i : Fin t.card) :
    D.toCellScheme.grade (faceCell h i) = t.toCellScheme.grade i :=
  D.toScheme.grade_faceCell _ i

/-- The scope of a cell of a face is the image of its scope in the face. -/
theorem scope_faceCell (h : restrictFace f D = some t) (i : Fin t.card) :
    D.toCellScheme.scope (faceCell h i) = (t.toCellScheme.scope i).map f :=
  D.toScheme.scope_faceCell _ i

/-- **The rows of a face are the rows of its cells.** -/
theorem rowAt_faceCell (h : restrictFace f D = some t) (i j : Fin t.card) :
    D.toScheme.rowAt (faceCell h i) (faceCell h j) = t.toScheme.rowAt i j := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp h
  have hmem : faceCell h j ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex (faceCell h i)) ↔
      j ∈ (D.comap f hf).toCellScheme.below ((D.comap f hf).toCellScheme.gradedIndex i) := by
    rw [CellScheme.mem_below, CellScheme.mem_below]
    simp only [CellScheme.gradedIndex, Prod.mk_le_mk, scope_faceCell, grade_faceCell,
      map_subset_map]
  by_cases hj : j ∈ (D.comap f hf).toCellScheme.below ((D.comap f hf).toCellScheme.gradedIndex i)
  · rw [Scheme.rowAt_of_mem (hmem.mpr hj), Scheme.rowAt_of_mem hj]
    rfl
  · rw [Scheme.rowAt_of_notMem (fun h' ↦ hj (hmem.mp h')), Scheme.rowAt_of_notMem hj]

/-- **Faces depend on the labels of the visible cells only**: two stage types on one scheme whose
labels agree at the cells visible through `f` have the same face along `f`. -/
theorem restrictFace_congr_label {t s : StageType.{u} α n} (hS : t.toScheme = s.toScheme)
    (hl : ∀ (i : Fin t.card) (j : Fin s.card), (i : ℕ) = j → i ∈ t.toScheme.visibleCells f →
      t.label i = s.label j) :
    restrictFace f t = restrictFace f s := by
  obtain ⟨S, p, _, _, _, _⟩ := t
  obtain ⟨S', p', _, _, _, _⟩ := s
  obtain rfl : S = S' := hS
  by_cases hf : univ.map f ∈ S.toCellScheme.faces
  · rw [restrictFace_of_mem _ f hf, restrictFace_of_mem _ f hf]
    refine congrArg some (ext rfl fun i j hij ↦ ?_)
    simp only [comap_label]
    obtain rfl : i = j := Fin.ext hij
    exact hl _ _ rfl (S.cellMap_mem f i)
  · rw [restrictFace_of_notMem _ f hf, restrictFace_of_notMem _ f hf]

/-- **Lawful sections restrict to a face.** -/
theorem isLawful_comp_faceCell (h : restrictFace f D = some t) {a : Fin D.card → Label.{u}}
    (ha : D.rows.IsLawful a) : t.rows.IsLawful fun i ↦ a (faceCell h i) := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp h
  exact ha.comap (D.toScheme.isLowerEmbedding_comap f)

/-- **Every cell visible through `f` is a cell of the face along `f`.** -/
theorem exists_faceCell_eq (h : restrictFace f D = some t) {i : Fin D.card}
    (hi : i ∈ D.visibleCells f) : ∃ y, faceCell h y = i :=
  D.toScheme.exists_faceCell_eq _ hi

/-- A cell of the face along the first points avoids the last point. -/
theorem last_notMem_scope_faceCell {D : StageType.{u} α (k + 1)} {t' : StageType.{u} α k}
    (h₁ : restrictFace Fin.castSuccEmb D = some t') (z : Fin t'.card) :
    Fin.last k ∉ D.toCellScheme.scope (faceCell h₁ z) := by
  rw [scope_faceCell, mem_map]
  rintro ⟨y, -, hy⟩
  exact (Fin.castSucc_lt_last y).ne hy

/-- A cell avoiding the last point is a cell of the face along the first points. -/
theorem exists_faceCell_eq_of_last_notMem {D : StageType.{u} α (k + 1)} {t' : StageType.{u} α k}
    (h₁ : restrictFace Fin.castSuccEmb D = some t') {s : Fin D.card}
    (hs : Fin.last k ∉ D.toCellScheme.scope s) : ∃ z, faceCell h₁ z = s :=
  D.toScheme.exists_faceCell_eq _ (Scheme.mem_visibleCells.mpr fun _ hx ↦
    Fin.exists_castSucc_eq.mpr fun hxl ↦ hs (hxl ▸ hx))

/-! ### The row of a cell at its finite part -/

section FinitePart

open Ordinal

/-- **The cap row reads a reference cell at its finite part**: in a stage type `T`, let `b` be a
cell (the cap) and `a` a cell below its graded index labelled `μ + i` (`μ` zero or a limit), with
`i` below the grade of `b` and `μ + i` below the label of `b`.  Then the row of `b` reads `a` at
`ω · c + i` for some ordinal `c`. -/
theorem exists_row_eq_omega0_mul_add (T : StageType.{u} α n) {a b : Fin T.card}
    (ha : a ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex b)) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) {i : ℕ} (hi : i < T.toCellScheme.grade b)
    (hTa : T.label a = ((μ + i : Ordinal.{u}) : Label.{u}))
    (hab : ((μ + i : Ordinal.{u}) : Label.{u}) < T.label b) :
    ∃ c : Ordinal.{u}, T.rows.row b ⟨a, ha⟩ = ((ω * c + i : Ordinal.{u}) : Label.{u}) :=
  (T.isLawful.locality b).exists_eq_omega0_mul_add (a := ⟨a, ha⟩)
    (b := ⟨b, T.toCellScheme.mem_below_gradedIndex b⟩) hμ ha.2 hi (by
      -- the labelling of locality at `b` is `d ↦ min (T.label d) (T.label b)`
      change min (T.label a) (T.label b) = _
      rw [min_eq_left (hTa ▸ hab).le, hTa]) (by
      -- the same labelling, at `b`
      change _ < min (T.label b) (T.label b)
      rwa [min_self])

/-- **The cap row has one code per block**: two cells below the cap `b` labelled `μ + i` and
`μ + i'` in one block, both below the label of `b` with `i, i'` below its grade, are read by the
row of `b` in one block `ω · c`. -/
theorem eq_of_row_eq_omega0_mul_add (T : StageType.{u} α n) {a a' b : Fin T.card}
    (ha : a ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex b))
    (ha' : a' ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex b)) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) {i i' : ℕ} {c c' : Ordinal.{u}}
    (hi : i < T.toCellScheme.grade b) (hi' : i' < T.toCellScheme.grade b)
    (hTa : T.label a = ((μ + i : Ordinal.{u}) : Label.{u}))
    (hTa' : T.label a' = ((μ + i' : Ordinal.{u}) : Label.{u}))
    (hab : ((μ + i : Ordinal.{u}) : Label.{u}) < T.label b)
    (ha'b : ((μ + i' : Ordinal.{u}) : Label.{u}) < T.label b)
    (hra : T.rows.row b ⟨a, ha⟩ = ((ω * c + i : Ordinal.{u}) : Label.{u}))
    (hra' : T.rows.row b ⟨a', ha'⟩ = ((ω * c' + i' : Ordinal.{u}) : Label.{u})) : c = c' := by
  have hq (x : Fin T.card) (hx : x ∈ T.toCellScheme.below (T.toCellScheme.gradedIndex b))
      {o : Ordinal.{u}} (hx' : T.label x = (o : Label.{u})) (hxb : (o : Label.{u}) < T.label b) :
      (fun d : T.toCellScheme.below (T.toCellScheme.gradedIndex b) ↦
        min (T.label d) (T.label b)) ⟨x, hx⟩ = (o : Label.{u}) := by
    -- the labelling of locality at `b`, at `x`
    change min (T.label x) (T.label b) = _
    rw [min_eq_left (hx' ▸ hxb).le, hx']
  have hqb {o : Ordinal.{u}} (h : (o : Label.{u}) < T.label b) :
      (o : Label.{u}) < (fun d : T.toCellScheme.below (T.toCellScheme.gradedIndex b) ↦
        min (T.label d) (T.label b)) ⟨b, T.toCellScheme.mem_below_gradedIndex b⟩ := by
    -- the labelling of locality at `b`, at `b`
    change _ < min (T.label b) (T.label b)
    rwa [min_self]
  exact (T.isLawful.locality b).eq_of_eq_omega0_mul_add (a := ⟨a, ha⟩) (a' := ⟨a', ha'⟩)
    (b := ⟨b, T.toCellScheme.mem_below_gradedIndex b⟩) hμ ha.2 ha'.2 hi hi' (hq a ha hTa hab)
    (hq a' ha' hTa' ha'b) (hqb hab) (hqb ha'b) hra hra'

end FinitePart

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Stage.Countable
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.SetTheory.Cardinal.Aleph
-- import Mathlib.SetTheory.Cardinal.Ordinal
-- import VaughtConjecture.Stage.Basic

/-!
# Countably many stage types

Roadmap, Layer 1 (countable stage types; the countability results needed for the language and the
requests); the expositions, §1 ("for countable `α`, there are only countably many stage types of
each finite arity").

A stage type at stage `α` on `n` points is determined by finite data: the number `k` of its cells,
its cell scheme on `Fin k` and `Fin n` (a ground set, a finite family of faces, and a scope and a
grade for each cell), finitely many row values, and finitely many labels.  The cell schemes with
finitely many cells over a countable ground type form a countable type (`CellScheme.countable`);
the row values are coded, hence lie in the countable set of labels below `ω ^ 2`
(`Label.countable_setOf_lt_omega0_sq`); and the labels occur at stage `α`, hence lie in a
countable set as soon as there are countably many ordinals below `α`
(`Label.countable_setOf_atStage`).  Therefore:

* `StageType.countable`: for `α` with `(Set.Iio α).Countable` (equivalently `α < ω₁`,
  `StageType.countable_of_lt_omega_one`), there are countably many stage types on `n` points;
* `StageType.countable_sigma`: the same holds for the stage types of all finite arities together,
  the relation symbols of the language at stage `α`;
* the ordinals below `ω` form a countable type (`countable_Iio_omega0_coe`).

No bound on the rows other than the coding is used.  The countability of cell schemes is in
`VaughtConjecture.Scheme.Cell`, and that of the labels in `VaughtConjecture.Label.Basic`.

## References

This is [Kni26, Proposition 3.1.4].
-/

universe u

namespace VaughtConjecture

open Cardinal Ordinal

namespace StageType

variable {α : Ordinal.{u}}

/-- **Countably many stage types** [Kni26, §3.1]: if there are countably many ordinals below the
stage `α`, then there are countably many stage types at stage `α` on `n` points. -/
theorem countable (hα : (Set.Iio α).Countable) (n : ℕ) : Countable (StageType.{u} α n) := by
  let V := {x : Label.{u} | x < ((ω ^ 2 : Ordinal.{u}) : Label.{u})}
  let W := {x : Label.{u} | Label.AtStage α x}
  have : Countable V := Label.countable_setOf_lt_omega0_sq.to_subtype
  have : Countable W := (Label.countable_setOf_atStage hα).to_subtype
  let F : StageType.{u} α n → Σ k : ℕ, Σ D : CellScheme (Fin k) (Fin n),
      ((s : Fin k) → D.below (D.gradedIndex s) → V) × (Fin k → W) :=
    fun t ↦ ⟨t.card, t.toCellScheme, fun s d ↦ ⟨t.rows.row s d, t.isCoded s d⟩,
      fun d ↦ ⟨t.label d, t.atStage d⟩⟩
  refine Function.Injective.countable (f := F) ?_
  rintro ⟨⟨k, D, R⟩, p, _, _, _, _⟩ ⟨⟨k', D', R'⟩, p', _, _, _, _⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
  obtain ⟨hR, hp⟩ := Prod.mk.inj (eq_of_heq h)
  obtain rfl : R = R' := CellScheme.Rows.ext
    (funext fun s ↦ funext fun d ↦ congrArg Subtype.val (congrFun (congrFun hR s) d))
  obtain rfl : p = p' := funext fun d ↦ congrArg Subtype.val (congrFun hp d)
  rfl

/-- There are countably many stage types on `n` points at a countable stage `α < ω₁`. -/
theorem countable_of_lt_omega_one (hα : α < ω₁) (n : ℕ) : Countable (StageType.{u} α n) :=
  countable (countable_Iio_of_lt_omega_one hα) n

/-- If there are countably many ordinals below the stage `α`, then there are countably many
stage types at stage `α` of all finite arities together. -/
theorem countable_sigma (hα : (Set.Iio α).Countable) : Countable (Σ n, StageType.{u} α n) :=
  have := countable hα
  inferInstance

end StageType

/-- The ordinals below `ω` form a countable type. -/
instance countable_Iio_omega0_coe : Countable (Set.Iio (ω : Ordinal.{u})) :=
  (Cardinal.countable_Iio_of_lt_omega_one omega0_lt_omega_one).to_subtype

end VaughtConjecture

end

-- VaughtConjecture.Stage.Legal
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Label.Cap
-- import VaughtConjecture.Stage.Bountiful
-- import VaughtConjecture.Stage.Countable

/-!
# Legal schemes and legal stage types

Roadmap, Layer 1 (countable stage types and exact partial face maps; stage-reduction coherence;
bountifulness); semantic contract, items 3–4; the expositions, §1–2.

A stage type (`StageType α n`) is the unrestricted structure: a well-formed scheme with coded rows
and a lawful label section at stage `α`.  Nothing forces its rows to be consistent, bountiful, or
complete.  The types of [Kni26, Definition 3.1.1] are built over a domain with its semantics
([Kni26, Definition 2.6.1]), whose semantics is coded, consistent, bountiful, and complete; this
is **legality**.  Definition 2.6.1 also asks that `⟨B,j⟩`, `P↾B`, `D⟨B,j⟩`, and `E⟨B,j⟩` be
recoverable from a cell; here that holds by representation (the rows are a field of the scheme),
and `Scheme.IsCoded` is only the range normalization of [Kni26, Lemma 2.5.13].

* `Scheme.IsLegal S`: the scheme is well formed, its rows are coded (`Scheme.IsCoded`),
  consistent (`CellScheme.Rows.IsConsistent`), and bountiful (`CellScheme.Rows.IsBountiful`), and
  it is complete (`CellScheme.IsComplete`).  Legality passes to the restriction to a closed face
  (`IsLegal.comap`) and to reindexing along a bijection of points (`IsLegal.reindex`).
* `StageType.IsLegal t`: the scheme of `t` is legal.  Since a stage type is already well formed
  with coded rows, this is consistency, bountifulness, and completeness (`StageType.isLegal_iff`).
  Legal stage types are closed under the face maps where defined (`IsLegal.restrictFace`),
  reindexing (`IsLegal.reindex`), and stage reduction (`isLegal_reduce_iff`); at a stage with
  countably many ordinals below it there are countably many of them on `n` points
  (`countable_setOf_isLegal`, from `StageType.countable`), the faithful form of
  [Kni26, Proposition 3.1.4].

**Reduction and the stage.**  `StageType.reduce` takes no bound relating the target stage `β` to
the stage `α` of the type.  For `β ≤ α` it is the reduction of [Kni26, Definition 3.1.2], whose
content is `StageType.reduce_label` with `Label.reduce_of_lt` (a label below `β` is kept) and
`Label.reduce_eq_top_iff` (a label at or above `β` becomes the formal top).  For `α ≤ β` it
changes no label (`StageType.reduce_label_of_le`) and only relabels the stage:
`t.reduce hβ = t.castLE hαβ` (`StageType.reduce_eq_castLE`, in `VaughtConjecture.Stage.Basic`),
where `castLE` reads a stage type at stage `α` as one at the larger stage `β`.  Relabelling is
invisible to reduction (`StageType.reduce_castLE`) and to legality (`isLegal_castLE_iff`).

**Lifting across a defined face.**  The restricted rows lift capped
(`CellScheme.Rows.CappedLift`) between two pairs exactly when the rows lift capped between their
images (`Scheme.cappedLift_comap_iff`, in `VaughtConjecture.Stage.Bountiful`).  In particular a
type whose face along `f` is defined and bountiful lifts capped between the images of the graded
faces of that face, with no assumption on its rows outside the face
(`StageType.cappedLift_of_restrictFace`).

**Extending lawful labels from a closed face.**  By bountifulness, a lawful section of the
restriction of a legal scheme to a closed face whose capped observation at a self-visible cap
agrees with that of a lawful section `Q` of the scheme extends to a lawful section with the
capped observation of `Q` (`Scheme.IsLegal.exists_isLawful_extend`).  At the cap `⊥` the labels
of a stage type on the face extend (`StageType.exists_isLawful_extend_label`); and if the face of
a legal `q'` at stage `β` is the reduction of `p`, the labels of `p` extend to a lawful section
with the capped observation of `q'` at a self-visible cap `c ≤ β`
(`StageType.exists_isLawful_lift`).

## References

Types are [Kni26, Definition 3.1.1], over the domains with their semantics of
[Kni26, Definition 2.6.1]; coding, consistency, bountifulness, and completeness of a semantics are
[Kni26, Lemma 2.5.13 and Definitions 2.5.12, 2.5.14, and 2.5.15]; stage reduction and the
restriction to a face of the plan are [Kni26, Definition 3.1.2], the preservation of the
laws under restriction is [Kni26, Lemma 2.5.5 and Proposition 2.6.3], and the countability of
the type spaces is [Kni26, Proposition 3.1.4].
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### Legal schemes -/

namespace Scheme

variable {n m : ℕ} (S : Scheme.{u} n) (f : Fin m ↪ Fin n)

/-- A scheme on `n` points is **legal**: it is well formed, and its rows are coded, consistent,
and bountiful, and it is complete; that is, it is a domain with a semantics as required for the
types of [Kni26, Definition 3.1.1].  The recoverability of `⟨B,j⟩`, `P↾B`, `D⟨B,j⟩`, and
`E⟨B,j⟩` from a cell in [Kni26, Definition 2.6.1] holds by representation (the rows are a field of
the scheme); `IsCoded` is only the range normalization of [Kni26, Lemma 2.5.13]. -/
structure IsLegal : Prop where
  /-- The scheme is well formed. -/
  isWellFormed : S.IsWellFormed
  /-- The rows are coded. -/
  isCoded : S.IsCoded
  /-- The rows are consistent. -/
  isConsistent : S.rows.IsConsistent
  /-- The rows are bountiful. -/
  isBountiful : S.rows.IsBountiful
  /-- Every graded face is the graded index of a cell. -/
  isComplete : S.toCellScheme.IsComplete

variable {S}

/-- **Restriction to a closed face** of a legal scheme is legal. -/
theorem IsLegal.comap (hS : S.IsLegal) (hf : univ.map f ∈ S.toCellScheme.faces) :
    (S.comap f).IsLegal where
  isWellFormed := hS.isWellFormed.comap f hf
  isCoded := hS.isCoded.comap f
  isConsistent := isConsistent_comap f hS.isConsistent
  isBountiful := isBountiful_comap f hS.isBountiful
  isComplete := isComplete_comap f hS.isComplete

/-- **Reindexing** a legal scheme along a bijection of points gives a legal scheme. -/
theorem IsLegal.reindex (hS : S.IsLegal) (e : Fin m ≃ Fin n) :
    (S.comap e.toEmbedding).IsLegal :=
  hS.comap _ (by simpa [map_univ_equiv] using hS.isWellFormed.univ_mem_faces)

end Scheme

/-! ### Legal stage types -/

namespace StageType

variable {α β γ : Ordinal.{u}} {n m : ℕ} (t : StageType.{u} α n) (f : Fin m ↪ Fin n)

/-- A stage type is **legal** when its scheme is legal: its rows are consistent and bountiful and
its scheme is complete [Kni26, Definition 3.1.1].  A `StageType` alone is the unrestricted
structure. -/
def IsLegal : Prop := t.toScheme.IsLegal

variable {t}

/-- A stage type is legal exactly when its rows are consistent and bountiful and its scheme is
complete; well-formedness and coding are part of every stage type. -/
theorem isLegal_iff :
    t.IsLegal ↔ t.rows.IsConsistent ∧ t.rows.IsBountiful ∧ t.toCellScheme.IsComplete :=
  ⟨fun h ↦ ⟨h.isConsistent, h.isBountiful, h.isComplete⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨t.isWellFormed, t.isCoded, h₁, h₂, h₃⟩⟩

/-- The restriction of a legal stage type to a closed face is legal. -/
theorem IsLegal.comap (ht : t.IsLegal) (hf : univ.map f ∈ t.toCellScheme.faces) :
    (t.comap f hf).IsLegal :=
  Scheme.IsLegal.comap f ht hf

/-- **Face maps preserve legality**: a defined face of a legal stage type is legal. -/
theorem IsLegal.restrictFace (ht : t.IsLegal) {u : StageType.{u} α m}
    (hu : restrictFace f t = some u) : u.IsLegal := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp hu
  exact ht.comap f hf

/-- Reindexing a legal stage type along a bijection of points gives a legal stage type. -/
theorem IsLegal.reindex (ht : t.IsLegal) (e : Fin m ≃ Fin n) : (t.reindex e).IsLegal :=
  ht.comap _ _

/-- **Stage reduction preserves legality**: reduction keeps the scheme. -/
@[simp] theorem isLegal_reduce_iff (hβ : Order.IsSuccPrelimit β) :
    (t.reduce hβ).IsLegal ↔ t.IsLegal :=
  Iff.rfl

/-- Stage reduction of a legal stage type is legal. -/
theorem IsLegal.reduce (ht : t.IsLegal) (hβ : Order.IsSuccPrelimit β) : (t.reduce hβ).IsLegal :=
  ht

/-- **Countably many legal stage types**: if there are countably many ordinals below the stage
`α`, there are countably many legal stage types at stage `α` on `n` points.  This is the faithful
form of [Kni26, Proposition 3.1.4]: the type space at stage `α` on `n` points is the set of legal
stage types. -/
theorem countable_setOf_isLegal (hα : (Set.Iio α).Countable) (n : ℕ) :
    {t : StageType.{u} α n | t.IsLegal}.Countable :=
  have := StageType.countable hα n
  Set.to_countable _

/-! ### Relabelling the stage -/

variable (t)

/-- Relabelling the stage does not change legality. -/
@[simp] theorem isLegal_castLE_iff (h : α ≤ β) : (t.castLE h).IsLegal ↔ t.IsLegal :=
  Iff.rfl

/-! ### Capped lifting across a defined face -/

/-- **Lifting across a defined face.**  If the face map of `t` along `f` is defined with
bountiful rows, then the rows of `t` lift capped between the images of any two graded faces
`X ≤ Y` of that face.  Nothing is assumed about the rows of `t` outside the face. -/
theorem cappedLift_of_restrictFace {u : StageType.{u} α m} (hu : restrictFace f t = some u)
    (hb : u.rows.IsBountiful) {X Y : Finset (Fin m) × ℕ} (hX : X ∈ u.toCellScheme.gradedFaces)
    (hY : Y ∈ u.toCellScheme.gradedFaces) (h : X ≤ Y) :
    t.rows.CappedLift (X := Prod.map (Finset.map f) id X) (Y := Prod.map (Finset.map f) id Y)
      ⟨map_subset_map.mpr h.1, h.2⟩ := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp hu
  exact (t.toScheme.cappedLift_comap_iff f h).mp (hb.cappedLift hX hY h)

end StageType

/-! ### Extending lawful labels from a closed face -/

namespace Scheme

variable {n m : ℕ} {S : Scheme.{u} n} {f : Fin m ↪ Fin n}

/-- **Extension from a closed face.**  Let `S` be legal and let the range of `f` be a closed face.
A lawful section `ℓ` of the restriction along `f` whose capped observation at a cap `c`
self-visible at `n` agrees with that of a lawful section `Q` of `S` on the face extends to a
lawful section of `S` with the capped observation of `Q` everywhere.  This is bountifulness of `S`
from the pair of the face to the pair `(univ, n)`, or the bottom end when `m = 0`. -/
theorem IsLegal.exists_isLawful_extend (hS : S.IsLegal) (hf : univ.map f ∈ S.toCellScheme.faces)
    {c : Label.{u}} (hc : IsSelfVisible n c) {ℓ : Fin (S.comap f).card → Label.{u}}
    (hℓ : (S.comap f).rows.IsLawful ℓ) {Q : Fin S.card → Label.{u}} (hQ : S.rows.IsLawful Q)
    (hQℓ : ∀ i, min (Q (S.cellMap f i)) c = min (ℓ i) c) :
    ∃ r : Fin S.card → Label.{u}, S.rows.IsLawful r ∧ (∀ d, min (r d) c = min (Q d) c) ∧
      ∀ i, r (S.cellMap f i) = ℓ i := by
  have hφ := S.isLowerEmbedding_comap f
  set X' : Finset (Fin m) × ℕ := (univ, m)
  set X : Finset (Fin n) × ℕ := (univ.map f, m)
  set Y : Finset (Fin n) × ℕ := (univ, n)
  have hX : S.cellMap f '' (S.comap f).toCellScheme.below X' = S.toCellScheme.below X :=
    S.image_cellMap_below f X'
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding f
  have hXY : X ≤ Y := ⟨subset_univ _, hmn⟩
  have allE (i : Fin (S.comap f).card) : i ∈ (S.comap f).toCellScheme.below X' :=
    ⟨subset_univ _, ((hS.isWellFormed.comap f hf).isWellFormed.grade_le_card i).trans
      (by simpa using card_le_univ ((S.comap f).toCellScheme.scope i))⟩
  have allD (d : Fin S.card) : d ∈ S.toCellScheme.below Y :=
    ⟨subset_univ _, (hS.isWellFormed.isWellFormed.grade_le_card d).trans
      (by simpa using card_le_univ (S.toCellScheme.scope d))⟩
  have hl : S.rows.CappedLift hXY := by
    by_cases hm : m = 0
    · exact hS.isWellFormed.isWellFormed.cappedLift S.rows (Or.inl hm) hXY
    · exact hS.isBountiful.cappedLift ⟨hf, Nat.pos_of_ne_zero hm, by simp [X]⟩
        ⟨hS.isWellFormed.univ_mem_faces, show 0 < n by omega, by simp [Y]⟩ hXY
  set e := hφ.belowEquiv hX
  have he (i : Fin (S.comap f).card) : (e ⟨i, allE i⟩ : Fin S.card) = S.cellMap f i := rfl
  have hp : S.rows.IsLawfulBelow X fun d ↦ ℓ (e.symm d).1 := by
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ hX).mp ?_
    have h : ((fun d ↦ ℓ (e.symm d).1) ∘ e) = fun t ↦ ℓ t.1 := funext fun t ↦ by simp
    rw [h]
    exact hℓ.isLawfulBelow X'
  obtain ⟨q, hq, hqc, hqr⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp hl c hc _
    (fun d ↦ Q d.1) hp (hQ.isLawfulBelow Y) fun d ↦ by
      conv_lhs => rw [show (d : Fin S.card) = S.cellMap f (e.symm d).1 by
        rw [← he, Subtype.coe_eta, e.apply_symm_apply]]
      exact hQℓ _
  refine ⟨fun d ↦ q ⟨d, allD d⟩, hq.isLawful allD, fun d ↦ hqc _, fun i ↦ ?_⟩
  have := hqr ⟨S.cellMap f i, he i ▸ (e ⟨i, allE i⟩).2⟩
  simpa [show e.symm ⟨S.cellMap f i, _⟩ = ⟨i, allE i⟩ from
    e.symm_apply_eq.mpr (Subtype.ext (he i).symm)] using this

end Scheme

namespace StageType

variable {α β : Ordinal.{u}} {n m : ℕ}

section Extend

variable {f : Fin m ↪ Fin n} {S : Scheme.{u} n} {p : StageType.{u} α m}

/-- **Extension of the labels of a face**: if `S` is legal, the range of `f` is a closed face, and
the face of `S` there is the scheme of `p`, then the labels of `p` extend to a lawful section of
`S` (bountifulness at the cap `⊥`). -/
theorem exists_isLawful_extend_label (hS : S.IsLegal) (hf : univ.map f ∈ S.toCellScheme.faces)
    (hp : S.comap f = p.toScheme) : ∃ ρ : Fin S.card → Label.{u}, S.rows.IsLawful ρ ∧
      ∀ (i : Fin (S.comap f).card) (j : Fin p.card), (i : ℕ) = j →
        ρ (S.cellMap f i) = p.label j := by
  obtain ⟨P, ℓ, _, _, hℓ, _⟩ := p
  subst hp
  obtain ⟨ρ, hρ, -, hext⟩ := hS.exists_isLawful_extend hf (isSelfVisible_bot n) hℓ
    CellScheme.Rows.isLawful_const_bot fun _ ↦ by simp
  exact ⟨ρ, hρ, fun i j hij ↦ by rw [hext, Fin.ext hij]⟩

end Extend

section Lift

variable {f : Fin m ↪ Fin n} {p : StageType.{u} α m} {q' : StageType.{u} β n} {c : Label.{u}}

/-- **Lifting a face across stage reduction.**  If a legal `q'` at stage `β` has, along `f`, the
face `p.reduce hβ`, then for a cap `c ≤ β` self-visible at `n` there is a lawful section of the
scheme of `q'` with the capped observation of `q'` at `c` that extends the labels of `p` along
`f`. -/
theorem exists_isLawful_lift (hβ : Order.IsSuccPrelimit β) (hq' : q'.IsLegal)
    (hface : restrictFace f q' = some (p.reduce hβ)) (hc : IsSelfVisible n c)
    (hcβ : c ≤ β) : ∃ ρ : Fin q'.card → Label.{u}, q'.rows.IsLawful ρ ∧
      (∀ d, min (ρ d) c = min (q'.label d) c) ∧
      ∀ (i : Fin (q'.toScheme.comap f).card) (j : Fin p.card), (i : ℕ) = j →
        ρ (q'.cellMap f i) = p.label j := by
  obtain ⟨hf, heq⟩ := (restrictFace_eq_some_iff _ _).mp hface
  obtain ⟨P, ℓ, hw, hcod, hℓ, hat⟩ := p
  have hP : q'.toScheme.comap f = P := congrArg toScheme heq
  subst hP
  obtain ⟨ρ, hρ, hρc, hext⟩ := Scheme.IsLegal.exists_isLawful_extend hq' hf hc hℓ q'.isLawful
    fun i ↦ (congrArg (min · c) (label_congr heq (i := i) (j := i) rfl)).trans
      (min_reduce_of_le hcβ _)
  exact ⟨ρ, hρ, hρc, fun i j hij ↦ by rw [hext, Fin.ext hij]⟩

end Lift

end StageType

/-! ### Lawful sections of a face of a stage type -/

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ} {D : StageType.{u} α n} {f : Fin m ↪ Fin n}
  {t : StageType.{u} α m}

/-- **Lawful sections of a face extend**: every lawful section of the rows of a face of a legal
stage type extends to a lawful section of its rows (bountifulness at the cap `⊥`,
`Scheme.IsLegal.exists_isLawful_extend`).  It concerns all lawful sections of the face, not only
its labels. -/
theorem exists_isLawful_extend_of_restrictFace (hD : D.IsLegal) (h : restrictFace f D = some t)
    {a : Fin t.card → Label.{u}} (ha : t.rows.IsLawful a) :
    ∃ a' : Fin D.card → Label.{u}, D.rows.IsLawful a' ∧ ∀ i, a' (faceCell h i) = a i := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp h
  obtain ⟨r, hr, -, hext⟩ := Scheme.IsLegal.exists_isLawful_extend hD hf (isSelfVisible_bot n)
    ha D.isLawful fun _ ↦ by simp
  exact ⟨r, hr, fun i ↦ hext i⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Language.Basic
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.ModelTheory.Basic
-- import VaughtConjecture.Stage.Legal

/-!
# The language of legal stage types at the base stage

Roadmap, Layer 2 (the base-stage relational language, with one relation symbol for each legal
stage type, and no function symbols; symbol countability); semantic contract, item 1 (the language
is relational, with one relation for each base-stage finite type).

The **base language** (`baseLanguage`) is the relational language with one `n`-ary relation
symbol `P_p` for each legal stage type `p` at stage `ω` on `n` points, and no function symbols.
Its `n`-ary relation symbols are the legal stage types themselves (`baseLanguage.Relations n` is
the subtype `{p : StageType ω n // p.IsLegal}`); `baseLanguage.type p` is the stage type of the
symbol `p`, and `baseLanguage.symbol` makes a symbol of a legal stage type.  Two structures of the
base language are equal when the same relations hold of the same tuples
(`baseLanguage.structure_ext`, the case of `Structure.ext_of_isRelational`, which holds for every
relational language).

The language is countable: there are countably many stage types at stage `ω` on `n` points
(`StageType.countable_of_lt_omega_one`, as `ω < ω₁`), hence countably many relation symbols of
each arity, and countably many of all arities together.

**Universe level.**  The language is `Language.{0, u + 1}`: its relation symbols are stage types,
whose labels are ordinals of `Ordinal.{u}`.  The coded structure spaces of the infinitary-logic
library apply to it through the `SmallVocabulary` transport.  At `u = 0` it is `Language.{0, 1}`,
which the roadmap's `HasThinAlephOneSpectrum`,
`SmallVocabulary.isThinOnNatModels_of_countable_sentence_splits`, and
`exists_sentence_of_countable_of_presentation` accept; the unprefixed
`Sentenceω.isThinOnNatModels_of_countable_sentence_splits` would need a language in
`Language.{0, 0}`.

## References

This is the language `L` of [Kni26, Definition 3.3.1], whose countability is
[Kni26, Proposition 3.1.4] at `ω`, for R. W. Knight, *A counterexample to Vaught's Conjecture
using generalised Stone spaces* (draft, 20 February 2026).
-/

universe u

/-- **Extensionality** for structures of a relational language: with no function symbols, two
structures on the same carrier are equal when the same relations hold of the same tuples. -/
theorem FirstOrder.Language.Structure.ext_of_isRelational {L : FirstOrder.Language}
    [L.IsRelational] {M : Type*} {s t : L.Structure M}
    (h : ∀ ⦃n : ℕ⦄ (r : L.Relations n) (xs : Fin n → M),
      @Structure.RelMap L M s n r xs ↔ @Structure.RelMap L M t n r xs) : s = t :=
  Structure.ext (funext fun _ ↦ funext fun f ↦ isEmptyElim f)
    (funext fun _ ↦ funext fun r ↦ funext fun xs ↦ propext (h r xs))

namespace VaughtConjecture

open FirstOrder Language Ordinal

/-- The **base language** [Kni26, Definition 3.3.1]: the relational language with one `n`-ary
relation symbol for each legal stage type at stage `ω` on `n` points, and no function symbols. -/
def baseLanguage : Language.{0, u + 1} where
  Functions _ := Empty
  Relations n := {p : StageType.{u} ω n // p.IsLegal}

namespace baseLanguage

variable {n : ℕ}

/-- The stage type of a relation symbol. -/
def type (p : baseLanguage.{u}.Relations n) : StageType.{u} ω n :=
  Subtype.val (p : {p : StageType.{u} ω n // p.IsLegal})

/-- The stage type of a relation symbol is legal. -/
theorem isLegal_type (p : baseLanguage.{u}.Relations n) : (type p).IsLegal :=
  Subtype.property (p : {p : StageType.{u} ω n // p.IsLegal})

/-- The relation symbol of a legal stage type. -/
def symbol (p : StageType.{u} ω n) (hp : p.IsLegal) : baseLanguage.{u}.Relations n :=
  (⟨p, hp⟩ : {p : StageType.{u} ω n // p.IsLegal})

/-- The stage type of the symbol of `p` is `p`. -/
@[simp] theorem type_symbol (p : StageType.{u} ω n) (hp : p.IsLegal) : type (symbol p hp) = p :=
  rfl

/-- The symbol of the stage type of a relation symbol is the relation symbol. -/
@[simp] theorem symbol_type (p : baseLanguage.{u}.Relations n) :
    symbol (type p) (isLegal_type p) = p :=
  rfl

/-- A relation symbol is determined by its stage type. -/
theorem type_injective : Function.Injective (type : baseLanguage.{u}.Relations n → _) :=
  Subtype.val_injective

/-- Two relation symbols are equal exactly when their stage types are. -/
@[simp] theorem type_inj {p q : baseLanguage.{u}.Relations n} : type p = type q ↔ p = q :=
  type_injective.eq_iff

/-- The base language is relational. -/
instance isRelational : IsRelational baseLanguage.{u} :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- **Extensionality** for structures of the base language: with no function symbols, two
structures are equal when the same relations hold of the same tuples. -/
theorem structure_ext {M : Type*} {s t : baseLanguage.{u}.Structure M}
    (h : ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M),
      @Structure.RelMap _ M s n p xs ↔ @Structure.RelMap _ M t n p xs) : s = t :=
  Structure.ext_of_isRelational h

/-- **Countably many relation symbols of each arity** [Kni26, Proposition 3.1.4]: there are
countably many legal stage types at stage `ω` on `n` points. -/
instance countable_relations (n : ℕ) : Countable (baseLanguage.{u}.Relations n) :=
  have := StageType.countable_of_lt_omega_one (α := (ω : Ordinal.{u})) omega0_lt_omega_one n
  Subtype.countable

/-- **The base language is countable**: countably many relation symbols of all arities
together. -/
instance countable_sigma_relations : Countable (Σ n, baseLanguage.{u}.Relations n) :=
  inferInstance

end baseLanguage

end VaughtConjecture

end

-- VaughtConjecture.Realization.Families
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Stage.Legal

/-!
# The four extension families

Roadmap, Layer 2 (the four unchanged extension families); semantic contract, item 5 (the
general-family, bottom-pattern, uniformity, and high-arity-dominance clauses demand some
suitable coface, not every prescribed one).

The **cofaces** of a stage type `p` on `n` points (`StageType.cofaces p`) are the legal stage types
`q` on `n + 1` points whose face along the initial segment `Fin.castSuccEmb : Fin n ↪ Fin (n + 1)`
is defined and equal to `p`.  The existential-closure clause of a model asks, over an occurrence of
type `p`, for a new point whose extended tuple has a type in one of four families of stage types
on `n + 1` points, each intersected with the cofaces of `p`:

* **generalized saturation** (`saturationFamily S`): the types with scheme `S`;
* **bottom pattern** (`bottomPatternFamily S ρ`): the types with scheme `S` which, on the cells of
  grade at most `n`, are bottom exactly where the labelling `ρ` of the cells of `S` is bottom;
* **uniformity** (`uniformityFamily γ`): the types with a label in `[γ, γ + ω)` (a block when `γ`
  is zero or a limit);
* **high-arity dominance** (`dominanceFamily γ`): the types with a label above `γ` at a cell of
  grade `n + 1` (the arity of a cell is its grade).

**Side conditions.**  In the source, generalized saturation ranges over the legal schemes `S` on
`n + 1` points whose face along the initial segment is the scheme of `p`, and the bottom pattern
additionally over the lawful sections `ρ` of `S` (with no stage bound) that extend the labels of
`p`.  At a stage that is zero or a limit these side conditions are exactly the nonemptiness of
`cofaces p ∩ saturationFamily S` (`nonempty_cofaces_inter_saturationFamily_iff`), and a
bottom-pattern instance is nonempty exactly when its family is that of a section satisfying the
side conditions (`nonempty_cofaces_inter_bottomPatternFamily_iff`: the labels of any member are
such a section).  The side conditions make both families nonempty, as in [Kni26, Lemma 4.4.4]:

* a lawful section extending `p` reduces to a coface with the same bottom pattern
  (`ofIsLawful_mem_cofaces`, `nonempty_cofaces_inter_bottomPatternFamily`);
* bountifulness of `S` extends the labels of `p` to a lawful section of `S`, at the cap `⊥`
  (`exists_isLawful_extend_label`, `nonempty_cofaces_inter_saturationFamily`).

The corresponding nonemptiness of the uniformity and dominance instances at limit stages
([Kni26, Lemmas 4.4.2 and 4.4.3], by amalgamation through [Kni26, Corollary 4.3.22], with
[Kni26, Lemma 4.2.2] for the seed) is not proved here; it is in
`VaughtConjecture.Extension.FamilyCofaces`, under the coatom extension property (uniformity) and
its form with apex (dominance).  The three lemmas together give [Kni26, Lemma 4.4.1].  The
uniformity and dominance instances, with the amalgam of a legal stage type and a legal stage type
on one point over the empty face, are bundled as the statement `HasNonemptyCofaceInstances α` used
by the cap-to-model theorem and by the empty-root case of receiving.

**Receiving.**  The receiving family of a stage type `d` at a cutoff `c` (`receivingFamily d c`)
consists of the stage types on the scheme of `d` with the observation of `d` at `c`; it contains
`d` (`self_mem_receivingFamily`), and membership is transitive (`mem_receivingFamily_trans`),
passes to lower cutoffs (`mem_receivingFamily_of_le`), and reindexes
(`reindex_mem_receivingFamily`); faces of its members are members of the receiving families of the
faces (`exists_restrictFace_mem_receivingFamily`), and a stage type on the scheme of `d` that
equals `d` at every cell not labelled the formal top and exceeds `γ` at every other cell is in the
receiving family of `d` at the cutoff `γ` (`mem_receivingFamily_of_capped`).  **Repair**: if the
face of a legal `D` along `f` is `p'`, and `p` agrees with `p'` at a cap `c ≤ α` self-visible at
the arity of `D`, then at a zero-or-limit stage `α` some legal `d` has face `p` along `f` literally
and agrees with `D` at `c` (`exists_restrictFace_eq_mem_receivingFamily`): bountifulness of the
scheme of `D` extends the labels of `p` to a lawful section with the observation of `D` at `c`
(`exists_isLawful_extend_of_mem_receivingFamily`).  The bottom-pattern family of a labelling
depends on the labelling only through which of its values are bottom
(`bottomPatternFamily_congr`).

**Transport.**  Along a bijection `e` of the `n + 1` points that maps the initial segment to itself
by `σ`, cofaces of `p` reindex to cofaces of `p.reindex σ` (`reindex_mem_cofaces`), and the
families reindex with their parameters; the uniformity and dominance families are invariant under
every reindexing (`reindex_mem_uniformityFamily_iff`, `reindex_mem_dominanceFamily_iff`).  A
bijection fixing the initial segment pointwise is the identity, so the literal invariance under
such bijections says nothing.  Dominance families shrink as `γ` grows (`dominanceFamily_anti`);
the blocks `[γ, γ + ω)` of distinct `γ` that are zero or limits are disjoint, though membership in
a uniformity family is existential over the cells, so this alone does not compare the uniformity
families for distinct such `γ`.  Every bottom-pattern family lies in the saturation family of
its scheme (`bottomPatternFamily_subset_saturationFamily`).

**Reduction.**  Stage reduction to `β` sends cofaces to cofaces (`reduce_mem_cofaces`), preserves
the saturation, bottom-pattern, and dominance families, and preserves the uniformity family for
`γ < β` when `β` is zero or a limit (`reduce_mem_uniformityFamily`).  Stage reduction is itself the
construction `ofIsLawful` applied to the labels of a type (`reduce_eq_ofIsLawful`).  Read
backwards, a type is in a bottom-pattern family exactly when its reduction is
(`reduce_mem_bottomPatternFamily_iff`), and a type whose reduction to `β` is in the uniformity or
dominance family of `γ < β` is in it (`mem_uniformityFamily_of_reduce`,
`mem_dominanceFamily_of_reduce`).  In the other direction, a coface at `β` of the reduction of `p`
lifts to a coface of `p` at a zero-or-limit stage `α ≥ β` with the same scheme and the same capped
observation at any cap `c ≤ β` that is self-visible at the top grade (`exists_isLawful_lift`,
`ofIsLawful_mem_cofaces_of_lift`): bountifulness of the coface's scheme lifts the labels of `p`
against the labels of the coface, and the result is reduced to stage `α`.  This lifting is used in
the reduction of the guarded generalized-saturation and bottom-pattern clauses of a model.

**No lower bound at full grade.**  Relabelling every cell of full grade `⊥` (`botTopGrade`) keeps
a type in its saturation and bottom-pattern families and among the cofaces of its face, so every
nonempty instance of either family has a member labelled `⊥` at every cell of full grade
(`exists_mem_cofaces_inter_saturationFamily_label_eq_bot`,
`exists_mem_cofaces_inter_bottomPatternFamily_label_eq_bot`), hence a member in no dominance
family (`exists_mem_cofaces_inter_saturationFamily_not_mem_dominanceFamily`).  **Availability from
the face**: in a legal coface `q` of `p`, every cell of `p` has a cell of `q` of full scope and the
same grade labelled at least as high (`exists_le_label_of_restrictFace`).

## References

The cofaces and the four families are the sets `U ⊆ (S^α ι_{n,n+1})⁻¹(p)` of clause 4 of
[Kni26, Definition 3.2.1]: (a)i generalized saturation, (a)ii the bottom pattern, (b) uniformity,
and (c) high-arity dominance.  That every instance is nonempty is [Kni26, Lemma 4.4.1], proved
there through [Kni26, Lemmas 4.4.2–4.4.4]; bountifulness is [Kni26, Definition 2.5.14] and the
stage reduction of types is [Kni26, Definition 3.1.2], for R. W. Knight, *A counterexample to
Vaught's Conjecture using generalised Stone spaces* (draft, 20 February 2026).
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α β γ : Ordinal.{u}} {n m : ℕ}

/-! ### Cofaces and the four families -/

/-- The **cofaces** of a stage type `p` on `n` points [Kni26, Definition 3.2.1]: the legal stage
types on `n + 1` points whose face along the initial segment is `p`. -/
def cofaces (p : StageType.{u} α n) : Set (StageType.{u} α (n + 1)) :=
  {q | q.IsLegal ∧ restrictFace Fin.castSuccEmb q = some p}

/-- **Generalized saturation** [Kni26, Definition 3.2.1, clause 4(a)i]: the stage types on
`n + 1` points with scheme `S`. -/
def saturationFamily (S : Scheme.{u} (n + 1)) : Set (StageType.{u} α (n + 1)) :=
  {q | q.toScheme = S}

/-- The **bottom pattern** [Kni26, Definition 3.2.1, clause 4(a)ii]: the stage types on `n + 1`
points with scheme `S` whose labels on the cells of grade at most `n` are bottom exactly where
the labelling `ρ` of the cells of `S` is bottom. -/
def bottomPatternFamily (S : Scheme.{u} (n + 1)) (ρ : Fin S.card → Label.{u}) :
    Set (StageType.{u} α (n + 1)) :=
  {q | q.toScheme = S ∧ ∀ (i : Fin q.card) (j : Fin S.card), (i : ℕ) = j →
    q.toCellScheme.grade i ≤ n → (q.label i = ⊥ ↔ ρ j = ⊥)}

/-- **Uniformity** [Kni26, Definition 3.2.1, clause 4(b)]: the stage types on `n + 1` points with
a label in `[γ, γ + ω)`.  The clause of a model uses it for every `γ` that is zero or a limit and
below the stage, where the interval is a block. -/
def uniformityFamily (γ : Ordinal.{u}) : Set (StageType.{u} α (n + 1)) :=
  {q | ∃ d, (γ : Label.{u}) ≤ q.label d ∧ q.label d < ((γ + Ordinal.omega0 : Ordinal.{u}) : Label)}

/-- **High-arity dominance** [Kni26, Definition 3.2.1, clause 4(c)]: the stage types on `n + 1`
points with a label above `γ` at a cell of grade `n + 1`.  The clause of a model uses it for
`γ` below the stage. -/
def dominanceFamily (γ : Ordinal.{u}) : Set (StageType.{u} α (n + 1)) :=
  {q | ∃ d, q.toCellScheme.grade d = n + 1 ∧ (γ : Label.{u}) < q.label d}

variable {p : StageType.{u} α n} {q : StageType.{u} α (n + 1)} {S : Scheme.{u} (n + 1)}
  {ρ : Fin S.card → Label.{u}}

/-- Membership in the cofaces: legality and the face along the initial segment. -/
@[simp] theorem mem_cofaces :
    q ∈ p.cofaces ↔ q.IsLegal ∧ restrictFace Fin.castSuccEmb q = some p :=
  Iff.rfl

/-- Membership in the saturation family: the scheme. -/
@[simp] theorem mem_saturationFamily : q ∈ saturationFamily S ↔ q.toScheme = S := Iff.rfl

/-- Membership in the bottom-pattern family: the scheme and the bottom pattern on the cells of
grade at most `n`. -/
theorem mem_bottomPatternFamily : q ∈ bottomPatternFamily S ρ ↔ q.toScheme = S ∧
    ∀ (i : Fin q.card) (j : Fin S.card), (i : ℕ) = j → q.toCellScheme.grade i ≤ n →
      (q.label i = ⊥ ↔ ρ j = ⊥) :=
  Iff.rfl

/-- Membership in the uniformity family: a label in `[γ, γ + ω)`. -/
theorem mem_uniformityFamily : q ∈ uniformityFamily γ ↔
    ∃ d, (γ : Label.{u}) ≤ q.label d ∧ q.label d < ((γ + Ordinal.omega0 : Ordinal.{u}) : Label) :=
  Iff.rfl

/-- Membership in the dominance family: a label above `γ` at a cell of grade `n + 1`. -/
theorem mem_dominanceFamily :
    q ∈ dominanceFamily γ ↔ ∃ d, q.toCellScheme.grade d = n + 1 ∧ (γ : Label.{u}) < q.label d :=
  Iff.rfl

/-- The type whose cofaces are taken is legal. -/
theorem IsLegal.of_mem_cofaces (hq : q ∈ p.cofaces) : p.IsLegal :=
  hq.1.restrictFace _ hq.2

/-- A coface of `p` restricts along the initial segment to the scheme of `p`. -/
theorem comap_toScheme_of_mem_cofaces (hq : q ∈ p.cofaces) :
    q.toScheme.comap Fin.castSuccEmb = p.toScheme := by
  obtain ⟨hf, h⟩ := (restrictFace_eq_some_iff _ _).mp hq.2
  exact congrArg toScheme h

/-- The initial segment is a closed face of every coface. -/
theorem castSucc_mem_faces_of_mem_cofaces (hq : q ∈ p.cofaces) :
    univ.map Fin.castSuccEmb ∈ q.toCellScheme.faces :=
  (isSome_restrictFace_iff _ _).mp (by rw [hq.2]; rfl)

/-- Every bottom-pattern family lies in the saturation family of its scheme. -/
theorem bottomPatternFamily_subset_saturationFamily :
    bottomPatternFamily S ρ ⊆ (saturationFamily S : Set (StageType.{u} α (n + 1))) :=
  fun _ h ↦ h.1

/-- The bottom-pattern family of a labelling depends only on which of its values are bottom. -/
theorem bottomPatternFamily_congr {S : Scheme.{u} (n + 1)} {ρ ρ' : Fin S.card → Label.{u}}
    (h : ∀ j, ρ j = ⊥ ↔ ρ' j = ⊥) :
    (bottomPatternFamily S ρ : Set (StageType.{u} α (n + 1))) = bottomPatternFamily S ρ' := by
  ext q
  simp only [mem_bottomPatternFamily, h]

/-- Dominance families shrink as `γ` grows. -/
theorem dominanceFamily_anti {γ γ' : Ordinal.{u}} (h : γ ≤ γ') :
    (dominanceFamily γ' : Set (StageType.{u} α (n + 1))) ⊆ dominanceFamily γ :=
  fun _ ⟨d, hg, hd⟩ ↦ ⟨d, hg, lt_of_le_of_lt (by simpa using h) hd⟩

/-! ### The receiving family -/

/-- The **receiving family** of a stage type `d` at a cutoff `c`: the stage types on the scheme of
`d` with the observation of `d` at `c`. -/
def receivingFamily (d : StageType.{u} α n) (c : Label.{u}) : Set (StageType.{u} α n) :=
  {q | q.toScheme = d.toScheme ∧
    ∀ (i : Fin q.card) (j : Fin d.card), (i : ℕ) = j → min (q.label i) c = min (d.label j) c}

/-- Membership in the receiving family: the scheme and the observation at the cutoff. -/
theorem mem_receivingFamily {d q : StageType.{u} α n} {c : Label.{u}} :
    q ∈ receivingFamily d c ↔ q.toScheme = d.toScheme ∧
      ∀ (i : Fin q.card) (j : Fin d.card), (i : ℕ) = j → min (q.label i) c = min (d.label j) c :=
  Iff.rfl

/-- A stage type is in each of its receiving families. -/
theorem self_mem_receivingFamily (d : StageType.{u} α n) (c : Label.{u}) :
    d ∈ receivingFamily d c :=
  ⟨rfl, fun _ _ h ↦ by rw [Fin.ext h]⟩

/-- Agreement at a cap gives agreement at every lower cap. -/
theorem mem_receivingFamily_of_le {D q : StageType.{u} α n} {c c' : Label.{u}}
    (hq : q ∈ receivingFamily D c') (h : c ≤ c') : q ∈ receivingFamily D c :=
  ⟨hq.1, fun i j hij ↦ by
    simpa only [min_assoc, min_eq_right h] using congrArg (min · c) (hq.2 i j hij)⟩

/-- Receiving families at one cutoff compose: agreement at `c` is transitive. -/
theorem mem_receivingFamily_trans {D d q : StageType.{u} α n} {c : Label.{u}}
    (hq : q ∈ receivingFamily d c) (hd : d ∈ receivingFamily D c) : q ∈ receivingFamily D c := by
  refine ⟨hq.1.trans hd.1, fun i j hij ↦ ?_⟩
  have hk : (i : ℕ) < d.card := i.2.trans_eq (congrArg Scheme.card hq.1)
  exact (hq.2 i ⟨i, hk⟩ rfl).trans (hd.2 ⟨i, hk⟩ j hij)

/-- Receiving families reindex: along a bijection `e` of points, a member of the receiving family
of `D` reindexes to a member of the receiving family of `D.reindex e`. -/
theorem reindex_mem_receivingFamily {D q : StageType.{u} α n} {c : Label.{u}} (e : Fin m ≃ Fin n)
    (hq : q ∈ receivingFamily D c) : q.reindex e ∈ receivingFamily (D.reindex e) c := by
  obtain ⟨hS, hl⟩ := hq
  obtain ⟨S, ℓ, _, _, _, _⟩ := q
  obtain ⟨S', ℓ', _, _, _, _⟩ := D
  obtain rfl : S = S' := hS
  refine ⟨rfl, fun i j hij ↦ ?_⟩
  obtain rfl := Fin.ext hij
  exact hl _ _ rfl

/-- **Faces of members of a receiving family**: if `Q` is in the receiving family of `D` at `c`,
then along every face at which `D` restricts to `d`, `Q` restricts to a member of the receiving
family of `d` at `c`. -/
theorem exists_restrictFace_mem_receivingFamily {D Q : StageType.{u} α n} {c : Label.{u}}
    (hQ : Q ∈ receivingFamily D c) {f : Fin m ↪ Fin n} {d : StageType.{u} α m}
    (hd : restrictFace f D = some d) :
    ∃ q, restrictFace f Q = some q ∧ q ∈ receivingFamily d c := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff D f).mp hd
  obtain ⟨hS, hl⟩ := hQ
  obtain ⟨S, ℓ, _, _, _, _⟩ := Q
  obtain ⟨S', ℓ', _, _, _, _⟩ := D
  obtain rfl : S = S' := hS
  refine ⟨_, restrictFace_of_mem _ f (by exact hf), rfl, fun i j hij ↦ ?_⟩
  obtain rfl : i = j := Fin.ext hij
  exact hl _ _ rfl

/-- **Capped agreement gives receiving**: a stage type on the scheme of `D` that equals `D` at
every cell where `D` is not the formal top and exceeds `γ` at every cell where `D` is the formal
top is in the receiving family of `D` at the cutoff `γ`. -/
theorem mem_receivingFamily_of_capped {D Q : StageType.{u} α n} {γ : Ordinal.{u}}
    (hS : Q.toScheme = D.toScheme)
    (h : ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
      (D.label j ≠ ⊤ → Q.label i = D.label j) ∧ (D.label j = ⊤ → (γ : Label.{u}) < Q.label i)) :
    Q ∈ receivingFamily D γ := by
  refine ⟨hS, fun i j hij ↦ ?_⟩
  by_cases hD : D.label j = ⊤
  · rw [hD, min_eq_right ((h i j hij).2 hD).le, min_eq_right le_top]
  · rw [(h i j hij).1 hD]

/-! ### Repairing a donor to a received face

A **received face** is a stage type `p` that agrees at a cap with the face `p'` of a donor `D`
along `f`, as the type of a tuple received for that face does; the repair replaces `D` by a legal
`d` whose face along `f` is `p` literally. -/

section Repair

/-- **Repairing a donor to a received face.**  If the face of a legal `D` along `f` is `p'`, and
`p` agrees with `p'` at a cap `c` self-visible at `n`, the labels of `p` extend along `f` to a
lawful section of the scheme of `D` with the observation of `D` at `c`.  This is bountifulness of
the scheme of `D` (`Scheme.IsLegal.exists_isLawful_extend`); when `p = p'` it is
`exists_isLawful_lift` at the stage of `D`. -/
theorem exists_isLawful_extend_of_mem_receivingFamily {f : Fin m ↪ Fin n}
    {D : StageType.{u} α n} {p' p : StageType.{u} α m} (hD : D.IsLegal)
    (hface : restrictFace f D = some p') {c : Label.{u}} (hc : IsSelfVisible n c)
    (hp : p ∈ receivingFamily p' c) :
    ∃ ρ : Fin D.card → Label.{u}, D.rows.IsLawful ρ ∧ (∀ d, min (ρ d) c = min (D.label d) c) ∧
      ∀ (i : Fin (D.toScheme.comap f).card) (j : Fin p.card), (i : ℕ) = j →
        ρ (D.cellMap f i) = p.label j := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff _ _).mp hface
  obtain ⟨hpS, hpl⟩ := hp
  obtain ⟨P, ℓ, hw, hcod, hℓ, hat⟩ := p
  obtain rfl : P = D.toScheme.comap f := hpS
  obtain ⟨ρ, hρ, hρc, hext⟩ := Scheme.IsLegal.exists_isLawful_extend hD hf hc hℓ D.isLawful
    fun i ↦ (hpl i i rfl).symm
  exact ⟨ρ, hρ, hρc, fun i j hij ↦ by rw [hext, Fin.ext hij]⟩

/-- **The repaired donor**: at a zero-or-limit stage, a legal `D` whose face along `f` agrees
with `p` at a cap `c ≤ α` self-visible at `n` is replaced by a legal `d` whose face along `f` is
`p` literally and which agrees with `D` at `c`.  The labels of `d` are the stage reduction of the
section of `exists_isLawful_extend_of_mem_receivingFamily`; reduction may raise a label at or
above `α` to the formal top, which does not change the observation at `c`. -/
theorem exists_restrictFace_eq_mem_receivingFamily (hα : Order.IsSuccPrelimit α)
    {f : Fin m ↪ Fin n} {D : StageType.{u} α n} {p' p : StageType.{u} α m} (hD : D.IsLegal)
    (hface : restrictFace f D = some p') {c : Label.{u}} (hc : IsSelfVisible n c) (hcα : c ≤ α)
    (hp : p ∈ receivingFamily p' c) :
    ∃ d : StageType.{u} α n, d.IsLegal ∧ restrictFace f d = some p ∧ d ∈ receivingFamily D c := by
  obtain ⟨ρ, hρ, hρc, hext⟩ := exists_isLawful_extend_of_mem_receivingFamily hD hface hc hp
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff _ _).mp hface
  refine ⟨ofIsLawful hα D.toScheme D.isWellFormed D.isCoded ρ hρ, hD,
    restrictFace_ofIsLawful hα hf hp.1.symm hext, rfl, fun i j hij ↦ ?_⟩
  obtain rfl := Fin.ext hij
  exact (min_reduce_of_le hcα (ρ i)).trans (hρc i)

end Repair

/-! ### Reindexing -/

section Reindex

variable (e : Fin (n + 1) ≃ Fin (n + 1))

/-- Reindexing along a bijection of the points keeps every cell: the cell map is surjective. -/
theorem surjective_cellMap_equiv (t : StageType.{u} α (n + 1)) :
    Function.Surjective (t.cellMap e.toEmbedding) :=
  t.toScheme.surjective_cellMap_equiv e

/-- **Cofaces reindex**: along a bijection `e` of the `n + 1` points mapping the initial segment
to itself by `σ`, a coface of `p` reindexes to a coface of `p.reindex σ`. -/
theorem reindex_mem_cofaces {σ : Fin n ≃ Fin n}
    (he : ∀ i, e (Fin.castSucc i) = Fin.castSucc (σ i)) (hq : q ∈ p.cofaces) :
    q.reindex e ∈ (p.reindex σ).cofaces := by
  refine ⟨hq.1.reindex e, ?_⟩
  have hcomp : Fin.castSuccEmb.trans e.toEmbedding = σ.toEmbedding.trans Fin.castSuccEmb :=
    Function.Embedding.ext fun i ↦ by simpa using he i
  rw [restrictFace_reindex, hcomp, ← map_reindex_restrictFace, hq.2, Option.map_some]

/-- The saturation family reindexes with its scheme. -/
theorem reindex_mem_saturationFamily (hq : q ∈ saturationFamily S) :
    q.reindex e ∈ saturationFamily (S.comap e.toEmbedding) := by
  subst hq
  rfl

/-- The bottom-pattern family reindexes with its scheme and pattern. -/
theorem reindex_mem_bottomPatternFamily (hq : q ∈ bottomPatternFamily S ρ) :
    q.reindex e ∈ bottomPatternFamily (S.comap e.toEmbedding) (ρ ∘ S.cellMap e.toEmbedding) := by
  obtain ⟨rfl, hq⟩ := hq
  refine ⟨rfl, fun i j hij hg ↦ ?_⟩
  obtain rfl := Fin.ext hij
  exact hq _ _ rfl hg

/-- The uniformity family is invariant under reindexing. -/
@[simp] theorem reindex_mem_uniformityFamily_iff :
    q.reindex e ∈ uniformityFamily γ ↔ q ∈ uniformityFamily γ := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨_, hd⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := surjective_cellMap_equiv e q d
  exact ⟨i, hd⟩

/-- The dominance family is invariant under reindexing. -/
@[simp] theorem reindex_mem_dominanceFamily_iff :
    q.reindex e ∈ dominanceFamily γ ↔ q ∈ dominanceFamily γ := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨_, hd⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := surjective_cellMap_equiv e q d
  exact ⟨i, hd⟩

end Reindex

/-! ### Stage reduction of the families -/

section Reduce

variable (hβ : Order.IsSuccPrelimit β)

/-- Stage reduction sends cofaces of `p` to cofaces of the reduction of `p`. -/
theorem reduce_mem_cofaces (hq : q ∈ p.cofaces) : q.reduce hβ ∈ (p.reduce hβ).cofaces :=
  ⟨hq.1.reduce hβ, by rw [restrictFace_reduce, hq.2, Option.map_some]⟩

/-- Stage reduction keeps the saturation family. -/
theorem reduce_mem_saturationFamily (hq : q ∈ saturationFamily S) :
    q.reduce hβ ∈ saturationFamily S :=
  hq

/-- Stage reduction keeps the bottom-pattern family. -/
theorem reduce_mem_bottomPatternFamily (hq : q ∈ bottomPatternFamily S ρ) :
    q.reduce hβ ∈ bottomPatternFamily S ρ :=
  ⟨hq.1, fun i j hij hg ↦ reduce_eq_bot_iff.trans (hq.2 i j hij hg)⟩

/-- Stage reduction to a stage `β` that is zero or a limit keeps the uniformity family for
`γ < β`: the interval `[γ, γ + ω)` lies below `β`. -/
theorem reduce_mem_uniformityFamily (hγ : γ < β) (hq : q ∈ uniformityFamily γ) :
    q.reduce hβ ∈ uniformityFamily γ := by
  obtain ⟨d, hγd, hdγ⟩ := hq
  have hlt : q.label d < β :=
    hdγ.trans_le (by exact_mod_cast Ordinal.add_omega0_le_of_isSuccPrelimit hβ hγ)
  exact ⟨d, by simpa [reduce_of_lt hlt] using hγd, by simpa [reduce_of_lt hlt] using hdγ⟩

/-- Stage reduction keeps the dominance family: it never lowers a label. -/
theorem reduce_mem_dominanceFamily (hq : q ∈ dominanceFamily γ) :
    q.reduce hβ ∈ dominanceFamily γ := by
  obtain ⟨d, hg, hd⟩ := hq
  exact ⟨d, hg, hd.trans_le (le_reduce β _)⟩

end Reduce

/-! ### Stage reduction of the families, read backwards

Conversely, membership of a stage reduction in a family gives membership of the type, for the
bottom-pattern family at every stage and for the uniformity and dominance families of `γ < β`. -/

section ReduceBackwards

/-- A type is in a bottom-pattern family exactly when its stage reduction is: reduction keeps
the scheme and the bottom labels. -/
theorem reduce_mem_bottomPatternFamily_iff (hβ : Order.IsSuccPrelimit β)
    {S : Scheme.{u} (n + 1)} {ρ : Fin S.card → Label.{u}} :
    q.reduce hβ ∈ bottomPatternFamily S ρ ↔ q ∈ bottomPatternFamily S ρ :=
  ⟨fun h ↦ ⟨h.1, fun i j hij hg ↦ reduce_eq_bot_iff.symm.trans (h.2 i j hij hg)⟩,
    reduce_mem_bottomPatternFamily hβ⟩

/-- A type whose stage reduction to `β` is in the uniformity family of `γ < β` is in it: the
interval `[γ, γ + ω)` lies below `β`, where reduction changes no label. -/
theorem mem_uniformityFamily_of_reduce (hβ : Order.IsSuccPrelimit β) (hγ : γ < β)
    (h : q.reduce hβ ∈ uniformityFamily γ) : q ∈ uniformityFamily γ := by
  obtain ⟨d, hγd, hdγ⟩ := h
  -- the labels of `q.reduce hβ` are, by definition, the reductions of the labels of `q`
  change (γ : Label.{u}) ≤ Label.reduce β (q.label d) at hγd
  change Label.reduce β (q.label d) < ((γ + Ordinal.omega0 : Ordinal.{u}) : Label.{u}) at hdγ
  have hlt : Label.reduce β (q.label d) < β :=
    hdγ.trans_le (by exact_mod_cast Ordinal.add_omega0_le_of_isSuccPrelimit hβ hγ)
  rw [reduce_lt_iff] at hlt
  rw [reduce_of_lt hlt] at hγd hdγ
  exact ⟨d, hγd, hdγ⟩

/-- A type whose stage reduction to `β` is in the dominance family of `γ < β` is in it: a label
that reduction raises to the formal top is at least `β`, hence above `γ`. -/
theorem mem_dominanceFamily_of_reduce (hβ : Order.IsSuccPrelimit β) (hγ : γ < β)
    (h : q.reduce hβ ∈ dominanceFamily γ) : q ∈ dominanceFamily γ := by
  obtain ⟨d, hg, hd⟩ := h
  -- the labels of `q.reduce hβ` are, by definition, the reductions of the labels of `q`
  change (γ : Label.{u}) < Label.reduce β (q.label d) at hd
  refine ⟨d, hg, ?_⟩
  by_cases hlt : q.label d < β
  · rwa [reduce_of_lt hlt] at hd
  · exact (show (γ : Label.{u}) < β by exact_mod_cast hγ).trans_le (not_lt.mp hlt)

end ReduceBackwards

/-! ### The side conditions give nonempty families -/

section Nonempty

variable {S : Scheme.{u} (n + 1)} {p : StageType.{u} α n}

/-- A lawful section of a legal scheme extending the labels of `p` along the initial segment
gives, at a zero-or-limit stage, a coface of `p`. -/
theorem ofIsLawful_mem_cofaces (hα : Order.IsSuccPrelimit α) (hS : S.IsLegal)
    (hf : univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces)
    (hp : S.comap Fin.castSuccEmb = p.toScheme) {ρ : Fin S.card → Label.{u}}
    (hρ : S.rows.IsLawful ρ)
    (hext : ∀ (i : Fin (S.comap Fin.castSuccEmb).card) (j : Fin p.card), (i : ℕ) = j →
      ρ (S.cellMap Fin.castSuccEmb i) = p.label j) :
    ofIsLawful hα S hS.isWellFormed hS.isCoded ρ hρ ∈ p.cofaces :=
  ⟨hS, restrictFace_ofIsLawful hα hf hp hext⟩

/-- **Nonempty bottom-pattern families** [Kni26, Lemma 4.4.4], the instance of [Kni26, Lemma 4.4.1]
for [Kni26, Definition 3.2.1, clause 4(a)ii]: at a stage that is zero or a limit, for a legal
scheme `S` extending the scheme of `p` and a lawful section `ρ` of `S` extending the labels of `p`
(with no stage bound), some coface of `p` has the bottom pattern of `ρ`. -/
theorem nonempty_cofaces_inter_bottomPatternFamily (hα : Order.IsSuccPrelimit α) (hS : S.IsLegal)
    (hf : univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces)
    (hp : S.comap Fin.castSuccEmb = p.toScheme) {ρ : Fin S.card → Label.{u}}
    (hρ : S.rows.IsLawful ρ)
    (hext : ∀ (i : Fin (S.comap Fin.castSuccEmb).card) (j : Fin p.card), (i : ℕ) = j →
      ρ (S.cellMap Fin.castSuccEmb i) = p.label j) :
    (p.cofaces ∩ bottomPatternFamily S ρ).Nonempty :=
  ⟨_, ofIsLawful_mem_cofaces hα hS hf hp hρ hext, rfl, fun i j hij _ ↦ by
    rw [Fin.ext hij]
    simp⟩

/-- **Nonempty saturation families**, the instance of [Kni26, Lemma 4.4.1] for
[Kni26, Definition 3.2.1, clause 4(a)i]: at a stage that is zero or a limit, for a legal scheme
`S` on `n + 1` points whose face along the initial segment is the scheme of `p`, some coface of
`p` has scheme `S`.  As in [Kni26, Lemma 4.4.4], applied to a lawful section of `S` extending the
labels of `p`, which bountifulness provides. -/
theorem nonempty_cofaces_inter_saturationFamily (hα : Order.IsSuccPrelimit α) (hS : S.IsLegal)
    (hf : univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces)
    (hp : S.comap Fin.castSuccEmb = p.toScheme) :
    (p.cofaces ∩ saturationFamily S).Nonempty := by
  obtain ⟨ρ, hρ, hext⟩ := exists_isLawful_extend_label hS hf hp
  obtain ⟨q, hq, hqS, -⟩ := nonempty_cofaces_inter_bottomPatternFamily hα hS hf hp hρ hext
  exact ⟨q, hq, hqS⟩

/-- **The side conditions of generalized saturation**: at a stage that is zero or a limit, some
coface of `p` has scheme `S` exactly when `S` is legal, the initial segment is a closed face of
`S`, and the face of `S` there is the scheme of `p`. -/
theorem nonempty_cofaces_inter_saturationFamily_iff (hα : Order.IsSuccPrelimit α) :
    (p.cofaces ∩ saturationFamily S).Nonempty ↔ S.IsLegal ∧
      univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces ∧ S.comap Fin.castSuccEmb = p.toScheme := by
  refine ⟨fun ⟨q, hq, hS⟩ ↦ ?_, fun ⟨hS, hf, hp⟩ ↦
    nonempty_cofaces_inter_saturationFamily hα hS hf hp⟩
  subst hS
  exact ⟨hq.1, castSucc_mem_faces_of_mem_cofaces hq, comap_toScheme_of_mem_cofaces hq⟩

/-- **The side conditions of the bottom pattern**: at a stage that is zero or a limit, some coface
of `p` has the bottom pattern of `ρ` on `S` exactly when `S` satisfies the side conditions of
generalized saturation and the family is that of a lawful section of `S` extending the labels of
`p`.  Forward, the labels of any member are such a section. -/
theorem nonempty_cofaces_inter_bottomPatternFamily_iff (hα : Order.IsSuccPrelimit α)
    {ρ : Fin S.card → Label.{u}} :
    (p.cofaces ∩ bottomPatternFamily S ρ).Nonempty ↔ S.IsLegal ∧
      univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces ∧ S.comap Fin.castSuccEmb = p.toScheme ∧
      ∃ ρ' : Fin S.card → Label.{u}, S.rows.IsLawful ρ' ∧
        (∀ (i : Fin (S.comap Fin.castSuccEmb).card) (j : Fin p.card), (i : ℕ) = j →
          ρ' (S.cellMap Fin.castSuccEmb i) = p.label j) ∧
        (bottomPatternFamily S ρ' : Set (StageType.{u} α (n + 1))) = bottomPatternFamily S ρ := by
  refine ⟨fun ⟨q, hq, hS, hpat⟩ ↦ ?_, fun ⟨hS, hf, hp, ρ', hρ', hext, he⟩ ↦
    he ▸ nonempty_cofaces_inter_bottomPatternFamily hα hS hf hp hρ' hext⟩
  subst hS
  obtain ⟨hf, hqp⟩ := (restrictFace_eq_some_iff _ _).mp hq.2
  refine ⟨hq.1, hf, comap_toScheme_of_mem_cofaces hq, q.label, q.isLawful,
    fun i j hij ↦ label_congr hqp hij, Set.ext fun r ↦ ?_⟩
  have hgr {s t : Scheme.{u} (n + 1)} (h : s = t) {i : Fin s.card} {j : Fin t.card}
      (hij : (i : ℕ) = j) : s.toCellScheme.grade i = t.toCellScheme.grade j := by
    subst h
    rw [Fin.ext hij]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij hg ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij hg ↦ ?_⟩⟩
  · rw [h2 i j hij hg, ← hpat j j rfl (hgr h1 hij ▸ hg)]
  · rw [h2 i j hij hg, hpat j j rfl (hgr h1 hij ▸ hg)]

end Nonempty

/-! ### Lifting cofaces along stage reduction -/

section Lift

/-- The lift of a coface of `p.reduce hβ`, at a zero-or-limit stage `α`, is a coface of `p`. -/
theorem ofIsLawful_mem_cofaces_of_lift (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccPrelimit β)
    {p : StageType.{u} α n} {q' : StageType.{u} β (n + 1)} (hq' : q' ∈ (p.reduce hβ).cofaces)
    {ρ : Fin q'.card → Label.{u}} (hρ : q'.rows.IsLawful ρ)
    (hext : ∀ (i : Fin (q'.toScheme.comap Fin.castSuccEmb).card) (j : Fin p.card), (i : ℕ) = j →
      ρ (q'.cellMap Fin.castSuccEmb i) = p.label j) :
    ofIsLawful hα q'.toScheme q'.isWellFormed q'.isCoded ρ hρ ∈ p.cofaces :=
  ofIsLawful_mem_cofaces hα hq'.1 (castSucc_mem_faces_of_mem_cofaces hq')
    (comap_toScheme_of_mem_cofaces hq') hρ hext

end Lift

/-! ### Nonempty coface instances -/

variable (α) in
/-- **Nonempty coface instances** at a stage `α`: the three statements about legal stage types at
`α` used by the cap-to-model theorem at `α` and by the empty-root case of receiving.  Each follows
from the coatom extension property with apex at `α`
(`StageType.HasNonemptyCofaceInstances.of_hasApexCoatomExtensions`, in
`VaughtConjecture.Extension.FamilyCofaces`). -/
structure HasNonemptyCofaceInstances : Prop where
  /-- **The amalgam over the empty face**: a legal stage type `P` on `n` points and a legal stage
  type `d` on one point are the faces, along the first `n` points and along the last point, of
  one coface of `P`. -/
  exists_amalgam_empty ⦃n : ℕ⦄ (P : StageType.{u} α n) (d : StageType.{u} α 1) :
    P.IsLegal → d.IsLegal → ∃ Q ∈ P.cofaces, restrictFace (Fin.natAddEmb n) Q = some d
  /-- **Uniformity instances**: for `γ` zero or a limit below `α`, some coface of a legal stage
  type has a label in `[γ, γ + ω)`. -/
  uniformity ⦃n : ℕ⦄ (p : StageType.{u} α n) : p.IsLegal → ∀ γ : Ordinal.{u},
    Order.IsSuccPrelimit γ → γ < α → (p.cofaces ∩ uniformityFamily γ).Nonempty
  /-- **Dominance instances**: for `γ` below `α`, some coface of a legal stage type on `n` points
  has a label above `γ` at a cell of grade `n + 1`. -/
  dominance ⦃n : ℕ⦄ (p : StageType.{u} α n) : p.IsLegal → ∀ γ : Ordinal.{u}, γ < α →
    (p.cofaces ∩ dominanceFamily γ).Nonempty

/-! ### Saturation gives no lower bound on a label of full grade -/

/-- The stage type `q` with every cell of full grade relabelled `⊥`; lawful by
`CellScheme.Rows.IsLawful.capTopGrade` at the cap `⊥`. -/
noncomputable def botTopGrade (q : StageType.{u} α (n + 1)) : StageType.{u} α (n + 1) where
  toScheme := q.toScheme
  label i := if q.toCellScheme.grade i = n + 1 then ⊥ else q.label i
  isWellFormed := q.isWellFormed
  isCoded := q.isCoded
  isLawful := by
    simpa only [min_bot_right] using
      q.isLawful.capTopGrade q.grade_le (isSelfVisible_bot (n + 1))
  atStage i := by
    split_ifs
    · exact atStage_bot
    · exact q.atStage i

/-- Below full grade the labels of `botTopGrade` are those of `q`. -/
theorem botTopGrade_label_of_grade_le (q : StageType.{u} α (n + 1)) {i : Fin q.card}
    (hi : q.toCellScheme.grade i ≤ n) : q.botTopGrade.label i = q.label i := by
  -- `botTopGrade` labels by an `if` on the grade (by definition)
  change (if _ then _ else _) = _
  split_ifs with h
  · omega
  · rfl

/-- At full grade `botTopGrade` is labelled `⊥`. -/
theorem botTopGrade_label_of_grade_eq (q : StageType.{u} α (n + 1)) {i : Fin q.card}
    (hi : q.toCellScheme.grade i = n + 1) : q.botTopGrade.label i = ⊥ := by
  -- `botTopGrade` labels by an `if` on the grade (by definition)
  change (if _ then _ else _) = _
  split_ifs
  rfl

/-- Relabelling the cells of full grade `⊥` does not change the face along the initial segment. -/
theorem restrictFace_castSuccEmb_botTopGrade (q : StageType.{u} α (n + 1)) :
    restrictFace Fin.castSuccEmb q.botTopGrade = restrictFace Fin.castSuccEmb q := by
  by_cases hf : univ.map Fin.castSuccEmb ∈ q.toCellScheme.faces
  · rw [restrictFace_of_mem q.botTopGrade Fin.castSuccEmb hf, restrictFace_of_mem q _ hf]
    refine congrArg some (ext rfl fun i j hij ↦ ?_)
    have hgr : q.toCellScheme.grade (q.cellMap Fin.castSuccEmb i) ≤ n := by
      have h := congrArg Prod.snd (q.toScheme.map_comap_gradedIndex Fin.castSuccEmb i)
      exact h.symm.trans_le ((q.comap Fin.castSuccEmb hf).grade_le i)
    simp only [comap_label]
    rw [Fin.ext hij] at hgr ⊢
    exact q.botTopGrade_label_of_grade_le hgr
  · rw [restrictFace_of_notMem q.botTopGrade Fin.castSuccEmb hf, restrictFace_of_notMem q _ hf]

/-- **The bottom-pattern clause bounds no label of full grade from below**: every nonempty
instance of the bottom-pattern family among the cofaces of `p` has a member whose cells of full
grade are all labelled `⊥` (`botTopGrade`: the face and the bottom pattern below full grade are
unchanged). -/
theorem exists_mem_cofaces_inter_bottomPatternFamily_label_eq_bot {p : StageType.{u} α n}
    {S : Scheme.{u} (n + 1)} {ρ : Fin S.card → Label.{u}}
    (h : (p.cofaces ∩ bottomPatternFamily S ρ).Nonempty) :
    ∃ q ∈ p.cofaces ∩ bottomPatternFamily S ρ,
      ∀ i, q.toCellScheme.grade i = n + 1 → q.label i = ⊥ := by
  obtain ⟨q, ⟨hq, hqp⟩, hqS, hpat⟩ := h
  refine ⟨q.botTopGrade, ⟨⟨hq, (restrictFace_castSuccEmb_botTopGrade q).trans hqp⟩, hqS,
    fun i j hij hi ↦ ?_⟩, fun i ↦ q.botTopGrade_label_of_grade_eq⟩
  rw [q.botTopGrade_label_of_grade_le hi]
  exact hpat i j hij hi

/-- **The saturation clause bounds no label of full grade from below**: every nonempty instance
of generalized saturation among the cofaces of `p` has a member whose cells of full grade are all
labelled `⊥`. -/
theorem exists_mem_cofaces_inter_saturationFamily_label_eq_bot {p : StageType.{u} α n}
    {S : Scheme.{u} (n + 1)} (h : (p.cofaces ∩ saturationFamily S).Nonempty) :
    ∃ q ∈ p.cofaces ∩ saturationFamily S,
      ∀ i, q.toCellScheme.grade i = n + 1 → q.label i = ⊥ := by
  obtain ⟨q, hq, hqS⟩ := h
  exact ⟨q.botTopGrade, ⟨⟨hq.1, (restrictFace_castSuccEmb_botTopGrade q).trans hq.2⟩, hqS⟩,
    fun i ↦ q.botTopGrade_label_of_grade_eq⟩

/-- **A prescribed scheme does not meet a dominance family by force**: every nonempty instance of
generalized saturation among the cofaces of `p` has a member in no dominance family.  So no clause
of a model asks for a coface on a prescribed scheme with a label of full grade above a floor. -/
theorem exists_mem_cofaces_inter_saturationFamily_not_mem_dominanceFamily
    {p : StageType.{u} α n} {S : Scheme.{u} (n + 1)}
    (h : (p.cofaces ∩ saturationFamily S).Nonempty) :
    ∃ q ∈ p.cofaces ∩ saturationFamily S, ∀ γ : Ordinal.{u}, q ∉ dominanceFamily γ := by
  obtain ⟨q, hq, hbot⟩ := exists_mem_cofaces_inter_saturationFamily_label_eq_bot h
  refine ⟨q, hq, fun γ ⟨i, hi, hγi⟩ ↦ ?_⟩
  rw [hbot i hi] at hγi
  exact not_lt_bot hγi

/-! ### Availability from the face -/

/-- **Availability from the face**: in a legal stage type `q` on `n + 1` points whose face along
the initial segment is `p`, every cell `T` of `p` has a cell of `q` of full scope, with the grade
of `T`, labelled at least as `T`. -/
theorem exists_le_label_of_restrictFace {p : StageType.{u} α n} {q : StageType.{u} α (n + 1)}
    (hq : q.IsLegal) (h : restrictFace Fin.castSuccEmb q = some p) (T : Fin p.card) :
    ∃ G : Fin q.card, q.toCellScheme.gradedIndex G = (univ, p.toCellScheme.grade T) ∧
      p.label T ≤ q.label G := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff _ _).mp h
  have hgi := q.toScheme.map_comap_gradedIndex Fin.castSuccEmb T
  have hgr : q.toCellScheme.grade (q.cellMap Fin.castSuccEmb T) =
      (q.comap Fin.castSuccEmb hf).toCellScheme.grade T := (congrArg Prod.snd hgi).symm
  obtain ⟨t, ht⟩ := hq.isComplete (univ, (q.comap Fin.castSuccEmb hf).toCellScheme.grade T)
    ⟨q.univ_mem_faces, (q.comap Fin.castSuccEmb hf).isWellFormed.isWellFormed.grade_pos T,
      ((q.comap Fin.castSuccEmb hf).grade_le T).trans (by simp)⟩
  obtain ⟨G, hG, hle⟩ := q.isLawful.availability (q.cellMap Fin.castSuccEmb T) t
    (by rw [show q.toCellScheme.scope t = univ from congrArg Prod.fst ht]; exact subset_univ _)
    (by rw [hgr, show q.toCellScheme.grade t = _ from congrArg Prod.snd ht])
  exact ⟨G, hG.trans ht, hle⟩

/-! ### Cofaces under relabelling -/

section Relabel

variable {k : ℕ}

/-- **Cofaces relabel**: a coface `D''` of `t'.reindex σ` gives the coface `D''.reindex τ⁻¹` of
`t'`, for the extension `τ` of `σ` fixing the new point. -/
theorem reindex_extendPerm_symm_mem_cofaces {t' : StageType.{u} α k} {σ : Equiv.Perm (Fin k)}
    {D'' : StageType.{u} α (k + 1)} (hD'' : D'' ∈ (t'.reindex σ).cofaces) :
    D''.reindex (extendPerm σ).symm ∈ t'.cofaces := by
  refine ⟨hD''.1.reindex _, ?_⟩
  rw [restrictFace_reindex, castSuccEmb_trans_extendPerm_symm,
    ← restrictFace_trans D'' _ _ hD''.2, restrictFace_equiv, reindex_reindex,
    Equiv.symm_trans_self, reindex_refl]

end Relabel

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Realization.Basic
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Logic.Equiv.Fintype
-- import VaughtConjecture.Stage.Basic

/-!
# Realizations: exact partial evaluation, consistency, and covering

Roadmap, Library conventions (raw data separate from their laws; an occurrence owns its literal
tuple and evaluated type) and Layer 2 (realizations with exact partial evaluation, consistency,
and covering); semantic contract, items 4–5 (a tuple's partial type is exact under face maps;
absence of a face is mathematical information; the original exact consistency and covering
clauses); the expositions, §1.

A **realization** `R : Realization α M` at stage `α` on a carrier `M` assigns to every injective
finite tuple `t : Fin n ↪ M` an optional stage type `R.eval t : Option (StageType α n)`.  It is
raw data.  Its two structural laws are separate propositions:

* **exact consistency** (`Realization.IsConsistent`): for every tuple `t` with an actual type
  `R.eval t = some p` and every `f : Fin m ↪ Fin n`, the face tuple `f.trans t` has exactly the
  partial restriction, `R.eval (f.trans t) = restrictFace f p`.  This includes the `none` case:
  an invisible face of a typed tuple is untyped.  The law is conditional on an actual parent; it
  says nothing about the subtuples of an untyped tuple, which may or may not be typed.
* **covering** (`Realization.IsCovering`): every injective finite tuple is a face
  `f.trans u` of a typed tuple `u`.

An **occurrence** (`Realization.Occurrence`) is a typed tuple together with its type.  Under
consistency every visible face of an occurrence is an occurrence with its literal face tuple
(`Realization.eval_face`, `Realization.Occurrence.face`), and reindexing a tuple along a
bijection of coordinates reindexes its type, including definedness
(`Realization.eval_equiv_trans`, `Realization.Occurrence.reindex`).  Under consistency, covering
is equivalent to the form of the source, with the given tuple as an *initial segment* of a typed
tuple (`Realization.IsCovering.exists_castAdd`, `Realization.isCovering_iff_exists_castAdd`).

## References

Realizations are the models of [Kni26, Definition 3.2.1] without the existential-closure clause:
consistency is its clause 2 and covering its clause 3, for R. W. Knight, *A counterexample to
Vaught's Conjecture using generalised Stone spaces* (draft, 20 February 2026).
-/

universe u v

namespace VaughtConjecture

open Finset

/-- A **realization** at stage `α` on the carrier `M`: an optional stage type for every injective
finite tuple.  This is raw data; the laws are `Realization.IsConsistent` and
`Realization.IsCovering`. -/
structure Realization (α : Ordinal.{u}) (M : Type v) where
  /-- The partial evaluation: the type of an injective tuple, if it has one. -/
  eval {n : ℕ} : (Fin n ↪ M) → Option (StageType.{u} α n)

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {m n k : ℕ} (R : Realization.{u, v} α M)

/-- **Extensionality** for realizations: equal evaluations at every tuple. -/
@[ext] theorem ext {R R' : Realization.{u, v} α M}
    (h : ∀ {n : ℕ} (t : Fin n ↪ M), R.eval t = R'.eval t) : R = R' := by
  obtain ⟨e⟩ := R
  obtain ⟨e'⟩ := R'
  congr
  funext n t
  exact h t

/-- **Exact consistency** [Kni26, §3.2]: every face of a typed tuple has exactly the partial
restriction of its type, including `none` at an invisible face.  Nothing is required of the faces
of an untyped tuple. -/
def IsConsistent : Prop :=
  ∀ ⦃m n : ℕ⦄ (t : Fin n ↪ M) (p : StageType.{u} α n) (f : Fin m ↪ Fin n),
    R.eval t = some p → R.eval (f.trans t) = StageType.restrictFace f p

/-- **Covering** [Kni26, §3.2]: every injective finite tuple is a face of a typed tuple. -/
def IsCovering : Prop :=
  ∀ ⦃n : ℕ⦄ (t : Fin n ↪ M),
    ∃ (m : ℕ) (u : Fin m ↪ M) (f : Fin n ↪ Fin m), f.trans u = t ∧ (R.eval u).isSome

/-! ### Occurrences -/

/-- An **occurrence** in a realization: a typed tuple with its type. -/
structure Occurrence where
  /-- The number of points. -/
  arity : ℕ
  /-- The literal tuple. -/
  tuple : Fin arity ↪ M
  /-- The evaluated type. -/
  type : StageType.{u} α arity
  /-- The type is the evaluation of the tuple. -/
  eval_tuple : R.eval tuple = some type

attribute [simp] Occurrence.eval_tuple

variable {R}

/-- **Faces of an occurrence**: under consistency, the face of an occurrence along `f` has
exactly the partial restriction of its type. -/
theorem eval_face (hR : R.IsConsistent) (x : R.Occurrence) (f : Fin m ↪ Fin x.arity) :
    R.eval (f.trans x.tuple) = StageType.restrictFace f x.type :=
  hR _ _ f x.eval_tuple

/-- A face of an occurrence is typed exactly when it is a closed face of its type. -/
theorem isSome_eval_face_iff (hR : R.IsConsistent) (x : R.Occurrence) (f : Fin m ↪ Fin x.arity) :
    (R.eval (f.trans x.tuple)).isSome ↔ univ.map f ∈ x.type.toCellScheme.faces := by
  rw [eval_face hR, StageType.isSome_restrictFace_iff]

/-- A typed face of a typed tuple determines the restriction of the parent type. -/
theorem restrictFace_eq_of_eval (hR : R.IsConsistent) {t : Fin n ↪ M} {p : StageType.{u} α n}
    (ht : R.eval t = some p) (f : Fin m ↪ Fin n) {q : StageType.{u} α m}
    (hq : R.eval (f.trans t) = some q) : StageType.restrictFace f p = some q :=
  (hR t p f ht).symm.trans hq

namespace Occurrence

section LiteralFace

variable (hR : R.IsConsistent) {x y : R.Occurrence} {f : Fin x.arity ↪ Fin y.arity}
include hR

/-- **Literal faces**: if the tuple of `x` is the face of the tuple of `y` along `f`, the type of
`y` restricts along `f` to the type of `x`. -/
theorem restrictFace_eq_some_of_trans_eq (hf : f.trans y.tuple = x.tuple) :
    StageType.restrictFace f y.type = some x.type := by
  rw [← eval_face hR, hf, x.eval_tuple]

/-- **Literal faces keep labels and grades**: every cell of the type of a literal face has a cell
of the type of the larger occurrence with the same label and the same grade. -/
theorem exists_label_grade_eq_of_trans_eq (hf : f.trans y.tuple = x.tuple)
    (j : Fin x.type.card) : ∃ z : Fin y.type.card, y.type.label z = x.type.label j ∧
      y.type.toCellScheme.grade z = x.type.toCellScheme.grade j := by
  obtain ⟨_, -, hl, hg⟩ :=
    StageType.exists_cellMap_of_restrictFace_eq (restrictFace_eq_some_of_trans_eq hR hf) j
  exact ⟨_, hl, hg⟩

/-- Every label of a literal face is a label of the larger occurrence (the labels of
`exists_label_grade_eq_of_trans_eq`). -/
theorem exists_label_eq_of_trans_eq (hf : f.trans y.tuple = x.tuple) (j : Fin x.type.card) :
    ∃ z : Fin y.type.card, y.type.label z = x.type.label j :=
  (exists_label_grade_eq_of_trans_eq hR hf j).imp fun _ ↦ And.left

end LiteralFace

/-- The **face** of an occurrence along a closed face `f` of its type: the literal face tuple with
the restricted type. -/
noncomputable def face (hR : R.IsConsistent) (x : R.Occurrence) (f : Fin m ↪ Fin x.arity)
    (hf : univ.map f ∈ x.type.toCellScheme.faces) : R.Occurrence where
  arity := m
  tuple := f.trans x.tuple
  type := x.type.comap f hf
  eval_tuple := by rw [eval_face hR, StageType.restrictFace_of_mem _ _ hf]

/-- The tuple of a face is the literal face tuple. -/
@[simp] theorem face_tuple (hR : R.IsConsistent) (x : R.Occurrence) (f : Fin m ↪ Fin x.arity)
    (hf : univ.map f ∈ x.type.toCellScheme.faces) : (x.face hR f hf).tuple = f.trans x.tuple :=
  rfl

/-- The type of a face is the restriction of the type. -/
@[simp] theorem face_type (hR : R.IsConsistent) (x : R.Occurrence) (f : Fin m ↪ Fin x.arity)
    (hf : univ.map f ∈ x.type.toCellScheme.faces) : (x.face hR f hf).type = x.type.comap f hf :=
  rfl

end Occurrence

/-! ### Reindexing along bijections of coordinates -/

/-- **Reindexing a typed tuple**: along a bijection `e` of coordinates, the reindexed tuple has
the reindexed type. -/
theorem eval_equiv_trans_of_eval (hR : R.IsConsistent) {t : Fin n ↪ M} {p : StageType.{u} α n}
    (ht : R.eval t = some p) (e : Fin m ≃ Fin n) :
    R.eval (e.toEmbedding.trans t) = some (p.reindex e) := by
  rw [hR t p _ ht, StageType.restrictFace_equiv]

/-- **Permutation invariance of evaluation**: reindexing a tuple along a bijection of
coordinates reindexes its evaluation; in particular it is typed exactly when the original tuple
is. -/
theorem eval_equiv_trans (hR : R.IsConsistent) (t : Fin n ↪ M) (e : Fin m ≃ Fin n) :
    R.eval (e.toEmbedding.trans t) = (R.eval t).map (StageType.reindex · e) := by
  cases ht : R.eval t with
  | some p => exact eval_equiv_trans_of_eval hR ht e
  | none =>
    cases hs : R.eval (e.toEmbedding.trans t) with
    | none => rfl
    | some q =>
      have h := eval_equiv_trans_of_eval hR hs e.symm
      rw [← Function.Embedding.trans_assoc, ← Equiv.trans_toEmbedding, Equiv.symm_trans_self,
        Equiv.refl_toEmbedding, Function.Embedding.refl_trans, ht] at h
      exact absurd h (Option.some_ne_none _).symm

/-- A tuple reindexed along a bijection of coordinates is typed exactly when the original tuple
is. -/
@[simp] theorem isSome_eval_equiv_trans (hR : R.IsConsistent) (t : Fin n ↪ M)
    (e : Fin m ≃ Fin n) : (R.eval (e.toEmbedding.trans t)).isSome = (R.eval t).isSome := by
  rw [eval_equiv_trans hR, Option.isSome_map]

/-- The **reindexing** of an occurrence along a bijection of coordinates. -/
noncomputable def Occurrence.reindex (hR : R.IsConsistent) (x : R.Occurrence)
    (e : Fin m ≃ Fin x.arity) : R.Occurrence where
  arity := m
  tuple := e.toEmbedding.trans x.tuple
  type := x.type.reindex e
  eval_tuple := eval_equiv_trans_of_eval hR x.eval_tuple e

/-- The tuple of a reindexed occurrence is the reindexed tuple. -/
@[simp] theorem Occurrence.reindex_tuple (hR : R.IsConsistent) (x : R.Occurrence)
    (e : Fin m ≃ Fin x.arity) : (x.reindex hR e).tuple = e.toEmbedding.trans x.tuple :=
  rfl

/-- The type of a reindexed occurrence is the reindexed type. -/
@[simp] theorem Occurrence.reindex_type (hR : R.IsConsistent) (x : R.Occurrence)
    (e : Fin m ≃ Fin x.arity) : (x.reindex hR e).type = x.type.reindex e :=
  rfl

/-! ### Covering -/

/-- Under covering there is an occurrence (a typed tuple, for instance one covering the empty
tuple). -/
theorem IsCovering.nonempty_occurrence (hc : R.IsCovering) : Nonempty R.Occurrence := by
  obtain ⟨m, u, -, -, hu⟩ := hc (Function.Embedding.ofIsEmpty : Fin 0 ↪ M)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
  exact ⟨⟨m, u, p, hp⟩⟩

/-- **Covering by initial segments** [Kni26, §3.2]: under consistency and covering, every
injective tuple is the initial segment of a typed tuple.  The covering typed tuple is reindexed
so that the given tuple comes first. -/
theorem IsCovering.exists_castAdd (hR : R.IsConsistent) (hc : R.IsCovering) (t : Fin n ↪ M) :
    ∃ (k : ℕ) (u : Fin (n + k) ↪ M), (Fin.castAddEmb k).trans u = t ∧ (R.eval u).isSome := by
  obtain ⟨m, u, f, rfl, hu⟩ := hc t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (by simpa using Fintype.card_le_of_embedding f : n ≤ m)
  obtain ⟨e, he⟩ :=
    Equiv.Perm.exists_extending_pair (Fin.castAdd k) f (Fin.castAdd_injective n k) f.injective
  refine ⟨k, e.toEmbedding.trans u, ?_, by rwa [isSome_eval_equiv_trans hR]⟩
  ext i
  simp [he]

/-- **Covering by initial segments, characterized**: an exactly consistent realization is covering
exactly when every injective tuple is the initial segment of a typed tuple. -/
theorem isCovering_iff_exists_castAdd (hR : R.IsConsistent) :
    R.IsCovering ↔ ∀ ⦃n : ℕ⦄ (t : Fin n ↪ M), ∃ (k : ℕ) (u : Fin (n + k) ↪ M),
      (Fin.castAddEmb k).trans u = t ∧ (R.eval u).isSome := by
  refine ⟨fun hc _ ↦ hc.exists_castAdd hR, fun h n t ↦ ?_⟩
  obtain ⟨k, u, hu, hs⟩ := h t
  exact ⟨_, u, _, hu, hs⟩

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.Hull
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Basic

/-!
# Canonical finite hulls from consistency and covering

Roadmap, Layer 2 (derive canonical finite hulls from consistency and covering alone; actual finite
supports are precisely the finite closed sets; comparisons use these hulls where they only need a
containing chart); semantic contract, items 2 and 4; the expositions, §1 ("compute it inside any
containing chart; consistency and a common larger chart show that the answer is independent of
that choice").

The **support** of an occurrence `x` is the set of points of its tuple (`Occurrence.support`).
Inside `x`, a finite set `F ⊆ M` has coordinates `x.coords F` and a hull `x.hull F`: the image of
the hull of its coordinates in the plan of the type of `x` (`Geometry.hull`).  From exact
consistency and covering alone:

* every finite set lies in the support of an occurrence (`IsCovering.exists_subset_support`);
* the hull computed inside an occurrence does not depend on the occurrence
  (`Occurrence.hull_eq_hull`).  If the support of `x` lies in the support of `y`, then `x` is a
  face of `y` along some `f`.  Exact consistency, applied to this typed face, shows that the face
  is closed and that the type of `x` is the restriction of the type of `y` along `f`; here
  exactness matters, since consistency on visible faces alone would allow an invisible face to be
  typed.  Hulls in a restriction to a closed face are preimages of hulls
  (`StageType.hull_comap`, from `Geometry.hull_preimage`).  Two occurrences are compared inside
  a common larger occurrence, which exists by covering.

**Directed covers.**  Occurrences are preordered by inclusion of supports; under exact consistency
`x ≤ y` says that `x` is a face of `y` with the restricted type
(`Occurrence.le_iff_exists_restrictFace`).  Under covering the occurrences containing any finite
set are nonempty (`IsCovering.nonempty_setOf_subset_support`) and directed
(`IsCovering.directedOn_setOf_subset_support`); in particular the occurrences form a directed
preorder (`IsCovering.isDirected`).

The **canonical finite hull** `R.finiteHull F` is the hull of `F` in any occurrence containing
it (`finiteHull_eq`).  It is a closure operator on finite sets (`Realization.hullClosure`), the
least support containing `F` (`finiteHull_subset_of_isSupport`); its closed sets
are exactly the supports of occurrences (`finiteHull_eq_self_iff`), so the supports are closed
under intersection (`isSupport_inter`), and a tuple is typed exactly
when its support is such a support (`isSome_eval_iff_isSupport`).  Every hull is the hull of at
most two of its generators (`exists_subset_card_le_two_finiteHull_eq`), and the hull satisfies
anti-exchange (`finiteHull_antiExchange`), which reduces to anti-exchange at the closed hull of the
coordinates inside one occurrence (`Geometry.hull_insert_hull`).

A two-generator hull is not a two-point root.  The hull of two points is the support of an
occurrence generated by those two points, but it can have more than two points, and then the pair
itself is not closed (`finiteHull_eq_self_iff`), so that no tuple enumerating the pair is typed
(`isSome_eval_iff_isSupport`; the star plan of `VaughtConjecture.Geometry.Examples`).
-/

universe u v

namespace VaughtConjecture

open Finset Geometry

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {m n : ℕ} {R : Realization.{u, v} α M}
  {F G S : Finset M}

/-! ### Supports, coordinates, and hulls inside an occurrence -/

namespace Occurrence

variable (x : R.Occurrence)

/-- The **support** of an occurrence: the points of its tuple. -/
def support : Finset M := univ.map x.tuple

/-- The points of the support are the points of the tuple. -/
@[simp] theorem mem_support {a : M} : a ∈ x.support ↔ ∃ i, x.tuple i = a := by
  simp [support]

/-- The **coordinates** of a finite set in an occurrence. -/
noncomputable def coords (F : Finset M) : Finset (Fin x.arity) :=
  F.preimage x.tuple x.tuple.injective.injOn

/-- A coordinate of `F` is an index whose point lies in `F`. -/
@[simp] theorem mem_coords {i : Fin x.arity} : i ∈ x.coords F ↔ x.tuple i ∈ F := mem_preimage

/-- The coordinates of an image of coordinates are those coordinates. -/
@[simp] theorem coords_map (C : Finset (Fin x.arity)) : x.coords (C.map x.tuple) = C :=
  preimage_map _ _

variable {x} in
/-- A set in the support is the image of its coordinates. -/
theorem map_coords (hF : F ⊆ x.support) : (x.coords F).map x.tuple = F :=
  map_preimage_eq_of_subset_range fun a ha ↦ by simpa using hF ha

/-- The **hull** of a finite set inside an occurrence: the image of the hull of its coordinates
in the plan of the type. -/
noncomputable def hull (F : Finset M) : Finset M :=
  (Geometry.hull univ x.type.toCellScheme.faces (x.coords F)).map x.tuple

/-- The coordinates of a hull inside an occurrence are the hull of the coordinates. -/
@[simp] theorem coords_hull (F : Finset M) :
    x.coords (x.hull F) = Geometry.hull univ x.type.toCellScheme.faces (x.coords F) :=
  coords_map _ _

/-- A hull inside an occurrence lies in its support. -/
theorem hull_subset_support (F : Finset M) : x.hull F ⊆ x.support :=
  map_subset_map.mpr (subset_univ _)

variable {x} in
/-- A set in the support lies in its hull. -/
theorem subset_hull (hF : F ⊆ x.support) : F ⊆ x.hull F := by
  conv_lhs => rw [← map_coords hF]
  exact map_subset_map.mpr (Geometry.subset_hull (subset_univ _))

/-- Hulls inside an occurrence are monotone. -/
theorem hull_mono (hFG : F ⊆ G) : x.hull F ⊆ x.hull G :=
  map_subset_map.mpr (Geometry.hull_mono (monotone_preimage x.tuple.injective hFG))

/-- Hulls inside an occurrence are idempotent. -/
@[simp] theorem hull_hull (F : Finset M) : x.hull (x.hull F) = x.hull F := by
  rw [hull, coords_hull, hull_eq_self x.type.isPlan.isConvexGeometry.hull_mem (subset_univ _),
    hull]

/-- The hull of the support of an occurrence is its support. -/
@[simp] theorem hull_support : x.hull x.support = x.support := by
  rw [hull, support, coords_map, hull_eq_self x.type.isPlan.ground_mem Subset.rfl]

/-- A tuple whose points lie in the support of an occurrence is a face of its tuple. -/
theorem exists_trans_eq {t : Fin n ↪ M} (ht : univ.map t ⊆ x.support) :
    ∃ f : Fin n ↪ Fin x.arity, f.trans x.tuple = t :=
  Function.Embedding.exists_trans_eq fun i ↦
    (x.mem_support).mp (ht (mem_map_of_mem t (by simp)))

/-- The image of a closed face of an occurrence is the support of an occurrence, a face. -/
theorem exists_support_eq_map (hR : R.IsConsistent) {C : Finset (Fin x.arity)}
    (hC : C ∈ x.type.toCellScheme.faces) : ∃ y : R.Occurrence, y.support = C.map x.tuple := by
  refine ⟨x.face hR (C.orderEmbOfFin rfl).toEmbedding (by rwa [map_orderEmbOfFin_univ]), ?_⟩
  -- `Fin (x.face ..).arity` is definitionally `Fin #C`, but `rw` cannot see through the dependent
  -- `arity` field, so the support is unfolded by `change`.
  change univ.map ((C.orderEmbOfFin rfl).toEmbedding.trans x.tuple) = C.map x.tuple
  rw [← map_map, map_orderEmbOfFin_univ]

/-- A hull inside an occurrence is the support of an occurrence. -/
theorem exists_support_eq_hull (hR : R.IsConsistent) (F : Finset M) :
    ∃ y : R.Occurrence, y.support = x.hull F :=
  x.exists_support_eq_map hR x.type.isPlan.isConvexGeometry.hull_mem

end Occurrence

/-- Under covering, every finite set lies in the support of an occurrence. -/
theorem IsCovering.exists_subset_support (hc : R.IsCovering) (F : Finset M) :
    ∃ x : R.Occurrence, F ⊆ x.support := by
  obtain ⟨m, u, f, hf, hu⟩ :=
    hc (F.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ F)))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
  refine ⟨⟨m, u, p, hp⟩, fun a ha ↦ Occurrence.mem_support _ |>.mpr ⟨f (F.equivFin ⟨a, ha⟩), ?_⟩⟩
  simpa using DFunLike.congr_fun hf (F.equivFin ⟨a, ha⟩)

/-! ### Directed covers -/

section Directed

/-- Occurrences are preordered by inclusion of supports. -/
instance : Preorder R.Occurrence :=
  Preorder.lift Occurrence.support

/-- One occurrence lies below another when its support is contained in the other's. -/
theorem Occurrence.le_def {y z : R.Occurrence} : y ≤ z ↔ y.support ⊆ z.support :=
  Iff.rfl

/-- **The face preorder**: under exact consistency, `y ≤ z` exactly when `y` is a face of `z`
with the restricted type. -/
theorem Occurrence.le_iff_exists_restrictFace (hR : R.IsConsistent) {y z : R.Occurrence} :
    y ≤ z ↔ ∃ f : Fin y.arity ↪ Fin z.arity, f.trans z.tuple = y.tuple ∧
      StageType.restrictFace f z.type = some y.type := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, _⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := z.exists_trans_eq h
    exact ⟨f, hf, restrictFace_eq_of_eval hR z.eval_tuple f (hf ▸ y.eval_tuple)⟩
  · rw [le_def, Occurrence.support, Occurrence.support, ← hf, ← Finset.map_map]
    exact map_subset_map.mpr (subset_univ _)

/-- Under covering, some occurrence contains any given finite set. -/
theorem IsCovering.nonempty_setOf_subset_support (hc : R.IsCovering) (F : Finset M) :
    {y : R.Occurrence | F ⊆ y.support}.Nonempty :=
  hc.exists_subset_support F

/-- Under covering, the occurrences containing a finite set are directed. -/
theorem IsCovering.directedOn_setOf_subset_support (hc : R.IsCovering) (F : Finset M) :
    DirectedOn (· ≤ ·) {y : R.Occurrence | F ⊆ y.support} := by
  classical
  intro y hy z _
  obtain ⟨w, hw⟩ := hc.exists_subset_support (y.support ∪ z.support)
  exact ⟨w, hy.trans (subset_union_left.trans hw), subset_union_left.trans hw,
    subset_union_right.trans hw⟩

/-- **Directed covers**: under covering the occurrences form a directed preorder. -/
theorem IsCovering.isDirected (hc : R.IsCovering) : IsDirected R.Occurrence (· ≤ ·) := by
  have h := hc.directedOn_setOf_subset_support ∅
  simp only [Finset.empty_subset, Set.ofPred_true] at h
  exact directedOn_univ_iff.mp h

end Directed

namespace Occurrence

variable {x : R.Occurrence}

/-- **Hulls in a larger occurrence.**  If the support of `x` lies in the support of `y`, then a
set in the support of `x` has the same hull inside `x` and inside `y`.  The type of `x` is the
restriction of the type of `y` to a closed face, by exact consistency. -/
theorem hull_eq_of_support_subset (hR : R.IsConsistent) {y : R.Occurrence}
    (hxy : x.support ⊆ y.support) (hF : F ⊆ x.support) : x.hull F = y.hull F := by
  obtain ⟨f, hf, hfy⟩ := (le_iff_exists_restrictFace hR).mp (le_def.mpr hxy)
  obtain ⟨hfc, hx⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hfy
  have hfi (i : Fin x.arity) : y.tuple (f i) = x.tuple i := DFunLike.congr_fun hf i
  have hcoords : (x.coords F).map f = y.coords F := by
    ext j
    simp only [mem_map, mem_coords]
    refine ⟨fun ⟨i, hi, hij⟩ ↦ by rwa [← hij, hfi], fun hj ↦ ?_⟩
    obtain ⟨i, hi⟩ := x.mem_support.mp (hF hj)
    exact ⟨i, hi ▸ hj, y.tuple.injective (by rw [hfi, hi])⟩
  have hsub : Geometry.hull univ y.type.toCellScheme.faces (y.coords F) ⊆ univ.map f :=
    Geometry.hull_subset hfc (hcoords ▸ map_subset_map.mpr (subset_univ _))
  rw [hull, hull, ← hx, StageType.hull_comap, hcoords, ← hf, ← map_map,
    map_preimage_eq_of_subset_range fun a ha ↦ by simpa using hsub (mem_coe.mp ha)]

/-- **Independence of the containing occurrence.**  Under exact consistency and covering, a
finite set has the same hull inside any two occurrences containing it: both are compared inside
a common larger occurrence. -/
theorem hull_eq_hull (hR : R.IsConsistent) (hc : R.IsCovering) {y : R.Occurrence}
    (hx : F ⊆ x.support) (hy : F ⊆ y.support) : x.hull F = y.hull F := by
  obtain ⟨z, -, hxz, hyz⟩ := hc.directedOn_setOf_subset_support F x hx y hy
  rw [hull_eq_of_support_subset hR (le_def.mp hxz) hx,
    hull_eq_of_support_subset hR (le_def.mp hyz) hy]

end Occurrence

/-! ### The canonical finite hull -/

open Classical in
/-- The **canonical finite hull** of a finite set: its hull inside a chosen occurrence containing
it, or the set itself if there is none.  Under exact consistency and covering the hull does not
depend on the containing occurrence (`finiteHull_eq`). -/
noncomputable def finiteHull (R : Realization.{u, v} α M) (F : Finset M) : Finset M :=
  if h : ∃ x : R.Occurrence, F ⊆ x.support then h.choose.hull F else F

/-- **The canonical hull is computed inside any containing occurrence.** -/
theorem finiteHull_eq (hR : R.IsConsistent) (hc : R.IsCovering) (x : R.Occurrence)
    (hF : F ⊆ x.support) : R.finiteHull F = x.hull F := by
  unfold finiteHull
  split_ifs with h
  · exact h.choose.hull_eq_hull hR hc h.choose_spec hF
  · exact absurd ⟨x, hF⟩ h

/-- A finite set lies in its canonical hull. -/
theorem subset_finiteHull (F : Finset M) : F ⊆ R.finiteHull F := by
  unfold finiteHull
  split_ifs with h
  · exact Occurrence.subset_hull h.choose_spec
  · exact Subset.rfl

/-- The canonical hull is monotone. -/
theorem finiteHull_mono (hR : R.IsConsistent) (hc : R.IsCovering) :
    Monotone R.finiteHull := fun F G hFG ↦ by
  obtain ⟨x, hx⟩ := hc.exists_subset_support G
  rw [finiteHull_eq hR hc x hx, finiteHull_eq hR hc x (hFG.trans hx)]
  exact x.hull_mono hFG

/-- The canonical hull is idempotent. -/
@[simp] theorem finiteHull_finiteHull (hR : R.IsConsistent) (hc : R.IsCovering)
    (F : Finset M) : R.finiteHull (R.finiteHull F) = R.finiteHull F := by
  obtain ⟨x, hx⟩ := hc.exists_subset_support F
  rw [finiteHull_eq hR hc x hx, finiteHull_eq hR hc x (x.hull_subset_support F), x.hull_hull]

/-- The canonical finite hull as a **closure operator** on the finite sets of the carrier. -/
noncomputable def hullClosure (hR : R.IsConsistent) (hc : R.IsCovering) :
    ClosureOperator (Finset M) :=
  .mk' R.finiteHull (finiteHull_mono hR hc) subset_finiteHull
    fun F ↦ (finiteHull_finiteHull hR hc F).le

/-- The hull closure is the canonical finite hull. -/
@[simp] theorem hullClosure_apply (hR : R.IsConsistent) (hc : R.IsCovering) (F : Finset M) :
    R.hullClosure hR hc F = R.finiteHull F := rfl

/-! ### Supports of occurrences are the closed finite sets -/

variable (R) in
/-- A finite set is a **support** in `R` if it is the support of an occurrence. -/
def IsSupport (S : Finset M) : Prop := ∃ x : R.Occurrence, x.support = S

/-- The support of an occurrence is a support. -/
theorem Occurrence.isSupport (x : R.Occurrence) : R.IsSupport x.support := ⟨x, rfl⟩

/-- Every canonical hull is a support. -/
theorem isSupport_finiteHull (hR : R.IsConsistent) (hc : R.IsCovering) (F : Finset M) :
    R.IsSupport (R.finiteHull F) := by
  obtain ⟨x, hx⟩ := hc.exists_subset_support F
  rw [finiteHull_eq hR hc x hx]
  exact x.exists_support_eq_hull hR F

/-- **The closed finite sets are the supports**: a finite set is its own canonical hull exactly
when it is the support of an occurrence. -/
theorem finiteHull_eq_self_iff (hR : R.IsConsistent) (hc : R.IsCovering) :
    R.finiteHull S = S ↔ R.IsSupport S := by
  refine ⟨fun h ↦ h ▸ isSupport_finiteHull hR hc S, ?_⟩
  rintro ⟨x, rfl⟩
  rw [finiteHull_eq hR hc x Subset.rfl, x.hull_support]

/-- **The least support containing `F`**: the canonical hull of `F` lies in every support
containing `F`. -/
theorem finiteHull_subset_of_isSupport (hR : R.IsConsistent) (hc : R.IsCovering)
    (hS : R.IsSupport S) (hFS : F ⊆ S) : R.finiteHull F ⊆ S :=
  (finiteHull_mono hR hc hFS).trans ((finiteHull_eq_self_iff hR hc).mpr hS).le

/-- The canonical hull of `F` lies in a support exactly when `F` does. -/
theorem finiteHull_subset_iff (hR : R.IsConsistent) (hc : R.IsCovering) (hS : R.IsSupport S) :
    R.finiteHull F ⊆ S ↔ F ⊆ S :=
  ⟨(subset_finiteHull F).trans, finiteHull_subset_of_isSupport hR hc hS⟩

variable (R) in
/-- **The supports of an exactly consistent covering realization are closed under
intersection.** -/
theorem isSupport_inter [DecidableEq M] (hR : R.IsConsistent) (hc : R.IsCovering)
    {S T : Finset M} (hS : R.IsSupport S) (hT : R.IsSupport T) : R.IsSupport (S ∩ T) := by
  rw [← finiteHull_eq_self_iff hR hc]
  refine Subset.antisymm (subset_inter ?_ ?_) (subset_finiteHull _)
  · exact finiteHull_subset_of_isSupport hR hc hS inter_subset_left
  · exact finiteHull_subset_of_isSupport hR hc hT inter_subset_right

/-- **Typed tuples are the enumerations of supports**: under exact consistency, a tuple is typed
exactly when its set of points is the support of an occurrence. -/
theorem isSome_eval_iff_isSupport (hR : R.IsConsistent) (t : Fin n ↪ M) :
    (R.eval t).isSome ↔ R.IsSupport (univ.map t) := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨⟨n, t, p, hp⟩, rfl⟩
  obtain ⟨f, rfl⟩ := x.exists_trans_eq hx.ge
  have hf : univ.map f = univ := map_injective x.tuple (by rw [map_map, ← hx, Occurrence.support])
  rw [isSome_eval_face_iff hR, hf]
  exact x.type.isPlan.ground_mem

/-! ### Two generators and anti-exchange -/

/-- **Two generators**: the canonical hull of a finite set is the canonical hull of at most two
of its points.  The hull itself can be large. -/
theorem exists_subset_card_le_two_finiteHull_eq (hR : R.IsConsistent) (hc : R.IsCovering)
    (F : Finset M) : ∃ T ⊆ F, #T ≤ 2 ∧ R.finiteHull T = R.finiteHull F := by
  obtain ⟨x, hx⟩ := hc.exists_subset_support F
  obtain ⟨C, hCF, hC2, hCeq⟩ :=
    x.type.isPlan.exists_subset_card_le_two_hull_eq (subset_univ (x.coords F))
  refine ⟨C.map x.tuple, ?_, (card_map _).symm ▸ hC2, ?_⟩
  · conv_rhs => rw [← Occurrence.map_coords hx]
    exact map_subset_map.mpr hCF
  · rw [finiteHull_eq hR hc x (map_subset_map.mpr (subset_univ _)), finiteHull_eq hR hc x hx,
      Occurrence.hull, Occurrence.hull, Occurrence.coords_map, hCeq]

/-- **Anti-exchange** for the canonical hull: if `a ≠ b`, `a` is not in the hull of `S`, and `a`
is in the hull of `S` with `b` added, then `b` is not in the hull of `S` with `a` added. -/
theorem finiteHull_antiExchange [DecidableEq M] (hR : R.IsConsistent) (hc : R.IsCovering)
    (S : Finset M) {a b : M} (hab : a ≠ b) (ha : a ∉ R.finiteHull S)
    (hb : a ∈ R.finiteHull (insert b S)) : b ∉ R.finiteHull (insert a S) := by
  obtain ⟨x, hx⟩ := hc.exists_subset_support (insert a (insert b S))
  have hbS : insert b S ⊆ x.support := (subset_insert _ _).trans hx
  have hS : S ⊆ x.support := (subset_insert _ _).trans hbS
  rw [finiteHull_eq hR hc x hS] at ha
  rw [finiteHull_eq hR hc x hbS] at hb
  rw [finiteHull_eq hR hc x (insert_subset (hx (mem_insert_self _ _)) hS)]
  obtain ⟨i, rfl⟩ := x.mem_support.mp (hx (mem_insert_self _ _))
  obtain ⟨j, rfl⟩ := x.mem_support.mp (hbS (mem_insert_self _ _))
  have hcoords (k : Fin x.arity) : x.coords (insert (x.tuple k) S) = insert k (x.coords S) := by
    ext
    simp [x.tuple.injective.eq_iff]
  have hG := x.type.isPlan.isConvexGeometry
  simp only [Occurrence.hull, mem_map', hcoords] at ha hb ⊢
  rw [← hull_insert_hull (subset_univ _)] at hb ⊢
  exact hG.antiExchange hG.hull_mem (fun h ↦ hab (congrArg x.tuple h)) ha hb

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.Transport
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Basic

/-!
# Transport of realizations along bijections and stage reduction

Roadmap, Layer 2 (isomorphism transport and reduction of models) and Library conventions (face
restriction, stage reduction, and capped observation are different operations); semantic
contract, item 5.

* **Transport.**  A bijection of carriers `e : M ≃ N` carries a realization `R` on `M` to the
  realization `R.map e` on `N` giving a tuple of `N` the type of its preimage
  (`Realization.map_eval_trans`).  `R.map e` is the unique realization agreeing with `R` along
  `e` (`eq_map_of_eval_trans`).  Transport is functorial (`map_refl`, `map_map`), and it preserves
  and reflects exact consistency and covering (`isConsistent_map_iff`, `isCovering_map_iff`).
  Occurrences are carried along (`Occurrence.map`), and an occurrence of `R.map e` comes from the
  occurrence of `R` on the preimage tuple with the same type (`Occurrence.comap`).
* **Stage reduction.**  At a stage `β` that is zero or a limit, `R.reduce hβ` reduces every
  actual type to stage `β` (`StageType.reduce`) and leaves untyped tuples untyped.  Since stage
  reduction does not change the scheme and commutes with face maps, including definedness
  (`StageType.restrictFace_reduce`), it preserves exact consistency and covering
  (`IsConsistent.reduce`, `IsCovering.reduce`); reductions compose (`reduce_reduce`), reduction to
  the stage of the realization is the identity (`reduce_self`), and reduction commutes with
  transport (`reduce_map`).

## References

Stage reduction of realizations is the reduction of [Kni26, Definition 5.1.1] (unique by
[Kni26, Lemma 5.2.1]), pointwise the vertical map of [Kni26, Definition 3.1.2], for R. W. Knight,
*A counterexample to Vaught's Conjecture using generalised Stone spaces* (draft, 20 February
2026).  Carrier transport is transport of structure along a bijection.
-/

universe u v w x

namespace VaughtConjecture.Realization

open Finset

variable {α β γ : Ordinal.{u}} {M : Type v} {N : Type w} {P : Type x} {m n : ℕ}
  {R : Realization.{u, v} α M}

/-! ### Transport along a bijection of carriers -/

section Map

variable (e : M ≃ N) (R)

/-- The **transport** of a realization along a bijection of carriers: a tuple of `N` has the type
of its preimage in `M`. -/
def map : Realization.{u, w} α N where
  eval t := R.eval (t.trans e.symm.toEmbedding)

/-- The evaluation of a transported realization is the evaluation of the preimage. -/
theorem map_eval (t : Fin n ↪ N) : (R.map e).eval t = R.eval (t.trans e.symm.toEmbedding) := rfl

/-- A transported realization gives the image of a tuple the type of the tuple. -/
@[simp] theorem map_eval_trans (t : Fin n ↪ M) :
    (R.map e).eval (t.trans e.toEmbedding) = R.eval t := by
  simp only [map_eval]
  congr 1
  ext i
  simp

/-- Transport along the identity is the identity. -/
@[simp] theorem map_refl : R.map (Equiv.refl M) = R :=
  ext fun t ↦ congrArg R.eval (by ext; simp)

/-- Transport along two bijections is transport along the composite. -/
@[simp] theorem map_map (e' : N ≃ P) : (R.map e).map e' = R.map (e.trans e') :=
  ext fun t ↦ congrArg R.eval (by ext; simp)

/-- Transport back along the inverse bijection recovers the realization. -/
theorem map_symm_map : (R.map e).map e.symm = R := by
  rw [map_map, Equiv.self_trans_symm, map_refl]

/-- Transport along a bijection and then its inverse on the other side recovers the
realization. -/
theorem map_map_symm (R : Realization.{u, w} α N) : (R.map e.symm).map e = R := by
  rw [map_map, Equiv.symm_trans_self, map_refl]

/-- A realization on `N` agreeing with `R` along `e` is the transport of `R`. -/
theorem eq_map_of_eval_trans {R' : Realization.{u, w} α N}
    (h : ∀ {n : ℕ} (t : Fin n ↪ M), R'.eval (t.trans e.toEmbedding) = R.eval t) :
    R' = R.map e :=
  ext fun t ↦ by rw [map_eval, ← h]; exact congrArg R'.eval (by ext; simp)

variable {R e}

/-- Exact consistency is preserved by transport. -/
theorem IsConsistent.map (hR : R.IsConsistent) (e : M ≃ N) : (R.map e).IsConsistent :=
  fun _ _ t p f ht ↦ by
    rw [map_eval, Function.Embedding.trans_assoc]
    exact hR _ p f ht

/-- Covering is preserved by transport. -/
theorem IsCovering.map (hc : R.IsCovering) (e : M ≃ N) : (R.map e).IsCovering := fun _ t ↦ by
  obtain ⟨m, u, f, hf, hu⟩ := hc (t.trans e.symm.toEmbedding)
  refine ⟨m, u.trans e.toEmbedding, f, ?_, by rwa [map_eval_trans]⟩
  ext i
  simpa using congrArg (e ·) (DFunLike.congr_fun hf i)

/-- Exact consistency is preserved and reflected by transport. -/
@[simp] theorem isConsistent_map_iff : (R.map e).IsConsistent ↔ R.IsConsistent :=
  ⟨fun h ↦ map_symm_map R e ▸ h.map e.symm, fun h ↦ h.map e⟩

/-- Covering is preserved and reflected by transport. -/
@[simp] theorem isCovering_map_iff : (R.map e).IsCovering ↔ R.IsCovering :=
  ⟨fun h ↦ map_symm_map R e ▸ h.map e.symm, fun h ↦ h.map e⟩

variable (e) in
/-- The **transport** of an occurrence: the image tuple with the same type. -/
def Occurrence.map (x : R.Occurrence) : (R.map e).Occurrence where
  arity := x.arity
  tuple := x.tuple.trans e.toEmbedding
  type := x.type
  eval_tuple := by rw [map_eval_trans, x.eval_tuple]

/-- The tuple of a transported occurrence is the image tuple. -/
@[simp] theorem Occurrence.map_tuple (x : R.Occurrence) :
    (x.map e).tuple = x.tuple.trans e.toEmbedding := rfl

/-- The type of a transported occurrence is unchanged. -/
@[simp] theorem Occurrence.map_type (x : R.Occurrence) : (x.map e).type = x.type := rfl

/-- The occurrence of `R` underlying an occurrence of the transport: the preimage tuple with the
same type. -/
def Occurrence.comap (e : M ≃ N) (y : (R.map e).Occurrence) : R.Occurrence where
  arity := y.arity
  tuple := y.tuple.trans e.symm.toEmbedding
  type := y.type
  eval_tuple := y.eval_tuple

/-- The tuple of the underlying occurrence is the preimage tuple. -/
@[simp] theorem Occurrence.comap_tuple (e : M ≃ N) (y : (R.map e).Occurrence) :
    (y.comap e).tuple = y.tuple.trans e.symm.toEmbedding := rfl

/-- The type of the underlying occurrence is unchanged. -/
@[simp] theorem Occurrence.comap_type (e : M ≃ N) (y : (R.map e).Occurrence) :
    (y.comap e).type = y.type := rfl

end Map

/-! ### Stage reduction -/

section Reduce

variable (R)

/-- **Stage reduction** of a realization to a stage `β` that is zero or a limit: every actual type
is reduced to stage `β`, and untyped tuples stay untyped. -/
noncomputable def reduce (hβ : Order.IsSuccPrelimit β) : Realization.{u, v} β M where
  eval t := (R.eval t).map (StageType.reduce · hβ)

/-- The evaluation of a stage reduction is the reduction of the evaluation. -/
@[simp] theorem reduce_eval (hβ : Order.IsSuccPrelimit β) (t : Fin n ↪ M) :
    (R.reduce hβ).eval t = (R.eval t).map (StageType.reduce · hβ) := rfl

/-- A tuple is typed after stage reduction exactly when it is typed before. -/
theorem isSome_reduce_eval (hβ : Order.IsSuccPrelimit β) (t : Fin n ↪ M) :
    ((R.reduce hβ).eval t).isSome = (R.eval t).isSome := by
  simp

/-- **Coherence of stage reduction**: reducing to `β` and then to a lower stage `γ` is reducing
to `γ`. -/
theorem reduce_reduce (hβ : Order.IsSuccPrelimit β) (hγ : Order.IsSuccPrelimit γ) (hγβ : γ ≤ β) :
    (R.reduce hβ).reduce hγ = R.reduce hγ := by
  refine ext fun t ↦ ?_
  simp [Option.map_map, Function.comp_def, StageType.reduce_reduce _ hβ hγ hγβ]

/-- Reduction to the stage of the realization is the identity. -/
@[simp] theorem reduce_self (hα : Order.IsSuccPrelimit α) : R.reduce hα = R := by
  refine ext fun t ↦ ?_
  simp

/-- Stage reduction commutes with transport along a bijection of carriers. -/
theorem reduce_map (hβ : Order.IsSuccPrelimit β) (e : M ≃ N) :
    (R.map e).reduce hβ = (R.reduce hβ).map e :=
  rfl

variable {R}

/-- Exact consistency is preserved by stage reduction: reduction commutes with face maps,
including definedness. -/
theorem IsConsistent.reduce (hR : R.IsConsistent) (hβ : Order.IsSuccPrelimit β) :
    (R.reduce hβ).IsConsistent := fun _ _ t p f ht ↦ by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [reduce_eval, hR t q f hq, StageType.restrictFace_reduce]

/-- Covering is preserved by stage reduction. -/
theorem IsCovering.reduce (hc : R.IsCovering) (hβ : Order.IsSuccPrelimit β) :
    (R.reduce hβ).IsCovering := fun _ t ↦ by
  obtain ⟨m, u, f, hf, hu⟩ := hc t
  exact ⟨m, u, f, hf, by rwa [isSome_reduce_eval]⟩

/-- Covering is preserved and reflected by stage reduction. -/
@[simp] theorem isCovering_reduce_iff (hβ : Order.IsSuccPrelimit β) :
    (R.reduce hβ).IsCovering ↔ R.IsCovering := by
  simp only [IsCovering, isSome_reduce_eval]

/-- The **stage reduction** of an occurrence: the same tuple with the reduced type. -/
noncomputable def Occurrence.reduce (hβ : Order.IsSuccPrelimit β) (x : R.Occurrence) :
    (R.reduce hβ).Occurrence where
  arity := x.arity
  tuple := x.tuple
  type := x.type.reduce hβ
  eval_tuple := by rw [reduce_eval, x.eval_tuple, Option.map_some]

/-- The tuple of a reduced occurrence is unchanged. -/
@[simp] theorem Occurrence.reduce_tuple (hβ : Order.IsSuccPrelimit β) (x : R.Occurrence) :
    (x.reduce hβ).tuple = x.tuple := rfl

/-- The type of a reduced occurrence is the reduced type. -/
@[simp] theorem Occurrence.reduce_type (hβ : Order.IsSuccPrelimit β) (x : R.Occurrence) :
    (x.reduce hβ).type = x.type.reduce hβ := rfl

/-- Every occurrence of a stage reduction is the reduction of an occurrence with the same
tuple. -/
theorem Occurrence.exists_reduce_eq (hβ : Order.IsSuccPrelimit β) (y : (R.reduce hβ).Occurrence) :
    ∃ x : R.Occurrence, x.reduce hβ = y := by
  obtain ⟨n, t, q, hq⟩ := y
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact ⟨⟨n, t, p, hp⟩, rfl⟩

end Reduce

end VaughtConjecture.Realization

end

-- VaughtConjecture.Stage.TopFree
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.Basic

/-!
# Top-free stage types

A stage type is **top-free** (`StageType.IsTopFree`) when no cell carries the label `⊤`: every
label is proper or bottom.  Top-free stage types are closed under restriction to closed faces and
reindexing (`StageType.IsTopFree.comap`, `StageType.IsTopFree.restrictFace`,
`StageType.IsTopFree.reindex`), and every stage type on no points is top-free, having no cells
(`StageType.isTopFree_of_zero`).

Top-freeness is the conclusion of the top-free pinned extension, statement (R5) of the table of
roadmap, Layer 3, 3.4, and it defines the age of top-free charts
(`VaughtConjecture.ClassicalLimit.Age`).

## Placement

This file belongs to Layer 1 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.StageType

open Finset

variable {α : Ordinal.{u}} {n m : ℕ}

/-- A stage type is **top-free** when no cell carries the label `⊤`. -/
def IsTopFree (t : StageType.{u} α n) : Prop :=
  ∀ d, t.label d ≠ ⊤

variable {t : StageType.{u} α n}

/-- The restriction of a top-free stage type to a closed face is top-free: its labels are labels
of the stage type. -/
theorem IsTopFree.comap (ht : t.IsTopFree) {f : Fin m ↪ Fin n}
    (hf : univ.map f ∈ t.toCellScheme.faces) : (t.comap f hf).IsTopFree :=
  fun _ ↦ ht _

/-- A face of a top-free stage type is top-free. -/
theorem IsTopFree.restrictFace (ht : t.IsTopFree) {f : Fin m ↪ Fin n} {u : StageType.{u} α m}
    (hu : restrictFace f t = some u) : u.IsTopFree := by
  obtain ⟨hf, rfl⟩ := (restrictFace_eq_some_iff t f).mp hu
  exact ht.comap hf

/-- A reindexing of a top-free stage type is top-free. -/
theorem IsTopFree.reindex (ht : t.IsTopFree) (e : Fin m ≃ Fin n) : (t.reindex e).IsTopFree :=
  ht.comap _

/-- A stage type on no points is top-free: it has no cells, since a cell has a positive grade at
most the size of its scope, which is empty. -/
theorem isTopFree_of_zero (t : StageType.{u} α 0) : t.IsTopFree := fun d ↦ by
  have hle := t.isWellFormed.isWellFormed.grade_le_card d
  have hpos := t.isWellFormed.isWellFormed.grade_pos d
  rw [eq_empty_of_isEmpty (t.toCellScheme.scope d), card_empty] at hle
  omega

end VaughtConjecture.StageType

end

-- VaughtConjecture.Realization.Model
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Families
-- import VaughtConjecture.Realization.Hull
-- import VaughtConjecture.Realization.Transport
-- import VaughtConjecture.Stage.TopFree

/-!
# Models

Roadmap, Layer 2 (realizations with the four unchanged extension families; isomorphism transport
and reduction of models; directed actual covers); semantic contract, item 5 (the original
nonempty, exact consistency, covering, general-family, bottom-pattern, uniformity, and
high-arity-dominance clauses; the families demand some suitable coface, not every prescribed
one).

A realization `R` **realizes a member of `U` over a tuple `t`** (`Realization.RealizesOver`) when
some typed tuple `u` on one more point, with `t` as its initial segment, has its type in `U`.  The
new point is automatically off `t`, since `u` is injective, and under exact consistency the type
of `u` is a coface of the type of `t` (`RealizesOver.inter_cofaces`).  Realized members pass to a
stage reduction when the family reduces into the reduced family (`RealizesOver.reduce`), and back
when every type whose reduction is in the reduced family is in the family
(`RealizesOver.of_reduce`).

A **model** (`Realization.IsModel`) is a realization on a nonempty carrier whose types are legal,
which is exactly consistent and covering, and which realizes, over every occurrence of type `p`, a
member of the families of `VaughtConjecture.Realization.Families`:

* generalized saturation, for every scheme `S` on one more point with a coface of `p` on `S`
  (`IsModel.saturation`);
* the bottom pattern, for every scheme `S` and labelling `ρ` of its cells with a coface of `p` in
  the family (`IsModel.bottomPattern`);
* uniformity, for every `γ` that is zero or a limit and below the stage (`IsModel.uniformity`);
* high-arity dominance, for every `γ` below the stage (`IsModel.dominance`).

**Limit stages and nonempty instances.**  The source defines models only at limit stages
`α ≤ ω₁` ([Kni26, Definition 3.2.1]), and at such stages every instance of the four families is
nonempty ([Kni26, Lemma 4.4.1], proved through [Kni26, Lemmas 4.4.2–4.4.4], the first two by
amalgamation through [Kni26, Corollary 4.3.22], with [Kni26, Lemma 4.2.2] for the seed).  Here
`IsModel` is defined at every stage.  The uniformity and
dominance clauses are stated as in the source, for every `γ` in the range of the source; at a
successor stage they can fail outright: at stage `1` the uniformity family for `γ = 0` is empty,
so there is no model at stage `1` (`VaughtConjecture.Realization.ModelExamples`).  The
generalized-saturation and bottom-pattern clauses are stated guarded, for the instances with a
member among the cofaces of `p`.  At a stage that is zero or a limit the side conditions of the
source make those instances nonempty (`StageType.nonempty_cofaces_inter_saturationFamily`,
`StageType.nonempty_cofaces_inter_bottomPatternFamily`, as in [Kni26, Lemma 4.4.4]), so the
guarded clauses imply those of the source (`IsModel.saturation_of_isLegal`,
`IsModel.bottomPattern_of_isLawful`).  Conversely, a nonempty instance satisfies the side
conditions of the source: for generalized saturation they are exactly its nonemptiness
(`StageType.nonempty_cofaces_inter_saturationFamily_iff`), and a nonempty bottom-pattern family
is that of the labels of any of its members, a lawful section extending the labels of `p`
(`StageType.nonempty_cofaces_inter_bottomPatternFamily_iff`).  So there the guarded clauses are
equivalent to those of the source.  A realization **has legal types** (`HasLegalTypes`) when
every type it assigns is legal; a model does (`IsModel.hasLegalTypes`), and at a
positive stage it has occurrences of every arity, by the dominance clause at `γ = 0`, so it is
infinite (`IsModel.exists_arity_eq`, `IsModel.infinite`).

**Transport and reduction.**  Modelhood is preserved and reflected by transport along a bijection
of carriers (`isModel_map_iff`), hence invariant under isomorphism (`IsIso.isModel_iff`), where an
isomorphism `R.Iso S` is a bijection of carriers carrying `R` to `S` and isomorphism is an
equivalence relation (`isoSetoid`) preserved by stage reduction (`IsIso.reduce`).  The reduction
of a model at a stage `α` that is zero or a limit to a limit stage `0 < β ≤ α` is a model
(`IsModel.reduce`).  Each family reduces into itself (`StageType.reduce_mem_saturationFamily`, …),
so the uniformity and dominance clauses reduce directly (`IsModel.reduce_uniformity`,
`IsModel.reduce_dominance`): the block `[γ, γ + ω)` of `γ < β` lies below `β`.  For the guarded
clauses, each nonempty instance at `β` lifts to a nonempty instance at `α`: a coface at `β` of the
reduced type lifts, by bountifulness of its scheme, to a coface at `α` with the same scheme and
the same capped observation at a self-visible cap below `β` (`StageType.exists_isLawful_lift`).
The caps are `⊥` for saturation (`IsModel.reduce_saturation`, any `β` that is zero or a limit)
and a positive ordinal below `β` for the bottom pattern (`IsModel.reduce_bottomPattern`, which
therefore needs `β ≠ 0`).  The stage `α` must be zero or a limit so that the lifted labels can be
reduced to stage `α` lawfully; stages of models in the source are limits.

**Reductions of a model below its stage are not top-free.**  The reduction of a model at `α` to a
stage `β < α` that is zero or a limit has a type with a top label
(`IsModel.exists_not_isTopFree_reduce`): covering gives an occurrence, over which the uniformity
clause at `γ = β` realizes a label in `[β, β + ω)`, which reduction to `β` sends to the formal top.
Only covering and that clause are used.

**Finite-cut receiving.**  A realization has the finite-cut receiving property
(`HasFiniteCutReceiving`) when over every occurrence, for every coface `d` of its type and every
permitted cutoff `c`, some point extends the occurrence to one with a type in the receiving family
of `d` at `c` (`StageType.receivingFamily`); the property is invariant under transport and
isomorphism (`hasFiniteCutReceiving_map_iff`, `IsIso.hasFiniteCutReceiving_iff`).  The
**finite-extension receiving property** (`HasFiniteExtensionReceiving`) is its form for donors on
several new points: over every occurrence of type `p`, for every legal stage type `D` restricting to
`p` along an embedding `g` of coordinates and every permitted cutoff `c`, some tuple extends the
occurrence along `g` literally and has a type in the receiving family of `D` at `c`.  It gives
finite-cut receiving (`HasFiniteExtensionReceiving.hasFiniteCutReceiving`, the donors on one new
point along the initial segment).  Conversely, for an exactly consistent realization at a stage that
is zero or a limit, finite-cut receiving gives finite-extension receiving
(`HasFiniteCutReceiving.hasFiniteExtensionReceiving`, in `VaughtConjecture.Realization.Receiving`).
**The empty root**: on a nonempty carrier, with legal types, exact consistency and covering,
receiving over every occurrence of positive arity gives finite-cut receiving, provided legal stage
types amalgamate with legal stage types on one point over the empty face
(`hasFiniteCutReceiving_of_pos`): over the empty root, the one-point donor is amalgamated with the
type of an occurrence of positive arity given by covering, received over that occurrence, and
restricted to the new point (`StageType.exists_restrictFace_mem_receivingFamily`).  That every model
has finite-cut receiving is (R1) of the table of Layer 3, open in general; the universal gated
extension hypothesis `StageType.HasGatedPinnedExtensions`, which would give it, fails at every stage
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`), and so does its coupled form, the
coupled gated pinned extension property, at every stage above `1`
(`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`).  Finite-cut
receiving is proved for the top-free witnesses (`hasFiniteCutReceiving_reconstruct`, in
`VaughtConjecture.ClassicalLimit.Receiving`).

## References

Models are [Kni26, Definition 3.2.1]: its clause 1 (arity: a defined value on `n` points is a type
on `n` points, here a legal stage type) is the legality field, clause 2 is exact consistency,
clause 3 covering, and clause 4 the four existential-closure clauses.  The reduction of a model is
[Kni26, Definition 5.1.1], and that it exists uniquely is [Kni26, Lemma 5.2.1]; the reduction
of a realization is unique by definition, and `IsModel.reduce` is its modelhood, for R. W. Knight,
*A counterexample to Vaught's Conjecture using generalised Stone spaces* (draft, 20 February
2026).
-/

universe u v w x

namespace VaughtConjecture.Realization

open Finset Label StageType

variable {α β : Ordinal.{u}} {M : Type v} {N : Type w} {P : Type x} {n : ℕ}

/-! ### Realizing a family over a tuple -/

section RealizesOver

variable (R : Realization.{u, v} α M)

/-- `R` **realizes a member of `U` over `t`**: some typed tuple on one more point, with `t` as its
initial segment, has its type in `U`. -/
def RealizesOver (t : Fin n ↪ M) (U : Set (StageType.{u} α (n + 1))) : Prop :=
  ∃ u : Fin (n + 1) ↪ M, Fin.castSuccEmb.trans u = t ∧ ∃ q ∈ U, R.eval u = some q

variable {R} {t : Fin n ↪ M} {U U' : Set (StageType.{u} α (n + 1))}

/-- Realizing a member of a family realizes a member of every larger family. -/
theorem RealizesOver.mono (h : R.RealizesOver t U) (hU : U ⊆ U') : R.RealizesOver t U' := by
  obtain ⟨u, hu, q, hq, he⟩ := h
  exact ⟨u, hu, q, hU hq, he⟩

/-- The new point of a realizing tuple is off the old tuple. -/
theorem RealizesOver.exists_notMem (h : R.RealizesOver t U) :
    ∃ u : Fin (n + 1) ↪ M, Fin.castSuccEmb.trans u = t ∧ u (Fin.last n) ∉ Set.range t ∧
      ∃ q ∈ U, R.eval u = some q := by
  obtain ⟨u, rfl, hq⟩ := h
  refine ⟨u, rfl, ?_, hq⟩
  rintro ⟨i, hi⟩
  exact (Fin.castSucc_lt_last i).ne (u.injective hi)

/-- **Realized types are cofaces**: under exact consistency, with legal types, a realized member
over an occurrence is a coface of its type. -/
theorem RealizesOver.inter_cofaces (hR : R.IsConsistent)
    (hl : ∀ ⦃m : ℕ⦄ (s : Fin m ↪ M) (p : StageType.{u} α m), R.eval s = some p → p.IsLegal)
    {y : R.Occurrence} {U : Set (StageType.{u} α (y.arity + 1))} (h : R.RealizesOver y.tuple U) :
    R.RealizesOver y.tuple (y.type.cofaces ∩ U) := by
  obtain ⟨u, hu, q, hq, he⟩ := h
  refine ⟨u, hu, q, ⟨⟨hl u q he, ?_⟩, hq⟩, he⟩
  rw [← hR u q _ he, hu, y.eval_tuple]

/-- Realizing over a tuple of the transport is realizing over its preimage. -/
theorem realizesOver_map_iff (e : M ≃ N) {t : Fin n ↪ N} :
    (R.map e).RealizesOver t U ↔ R.RealizesOver (t.trans e.symm.toEmbedding) U := by
  refine ⟨fun ⟨u, hu, q, hq, he⟩ ↦ ⟨u.trans e.symm.toEmbedding, ?_, q, hq, he⟩,
    fun ⟨u, hu, q, hq, he⟩ ↦ ⟨u.trans e.toEmbedding, ?_, q, hq, by rwa [map_eval_trans]⟩⟩
  · rw [← hu]
    rfl
  · ext i
    simpa using congrArg (e ·) (DFunLike.congr_fun hu i)

/-- Realized members reduce: if every member of `U` reduces into `U'`, a realization of `U` over
`t` gives a realization of `U'` over `t` in the stage reduction. -/
theorem RealizesOver.reduce {β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β)
    {U' : Set (StageType.{u} β (n + 1))} (h : R.RealizesOver t U)
    (hU : ∀ q ∈ U, q.reduce hβ ∈ U') : (R.reduce hβ).RealizesOver t U' := by
  obtain ⟨u, hu, q, hq, he⟩ := h
  exact ⟨u, hu, q.reduce hβ, hU q hq, by rw [reduce_eval, he, Option.map_some]⟩

/-- Realizing a family in a stage reduction: if every type whose reduction is in `U'` is in `U`,
a realization of `U'` over `t` in the stage reduction of `R` is a realization of `U` in `R`. -/
theorem RealizesOver.of_reduce {α β : Ordinal.{u}} {R : Realization.{u, v} α M}
    (hβ : Order.IsSuccPrelimit β) {t : Fin n ↪ M} {U : Set (StageType.{u} α (n + 1))}
    {U' : Set (StageType.{u} β (n + 1))} (h : (R.reduce hβ).RealizesOver t U')
    (hU : ∀ q, q.reduce hβ ∈ U' → q ∈ U) : R.RealizesOver t U := by
  obtain ⟨u, hu, q', hq', he⟩ := h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨u, hu, q, hU q hq', hq⟩

end RealizesOver

/-! ### Models -/

/-- A realization **has legal types** when every type it assigns is legal. -/
def HasLegalTypes {α : Ordinal.{u}} (R : Realization.{u, v} α M) : Prop :=
  ∀ ⦃n : ℕ⦄ (t : Fin n ↪ M) (p : StageType.{u} α n), R.eval t = some p → p.IsLegal

variable (R : Realization.{u, v} α M)

/-- A **model** at stage `α` [Kni26, Definition 3.2.1]: a realization on a nonempty carrier with
legal types that is exactly consistent and covering and that, over every occurrence, realizes a
member of each instance of the four families: of the uniformity and dominance families for every
`γ` in the range of the source, and of the generalized-saturation and bottom-pattern families
whenever the instance has a member among the cofaces of its type.

The source defines models only at limit stages `α`, where every instance is nonempty
[Kni26, Lemma 4.4.1]; here the definition is made at every stage, and at a stage that is zero or
a limit the guarded clauses are equivalent to those of the source: they imply them
(`IsModel.saturation_of_isLegal`, `IsModel.bottomPattern_of_isLawful`), and every nonempty
instance is one of the source (`StageType.nonempty_cofaces_inter_saturationFamily_iff`,
`StageType.nonempty_cofaces_inter_bottomPatternFamily_iff`). -/
structure IsModel : Prop where
  /-- The carrier is nonempty. -/
  nonempty : Nonempty M
  /-- Clause 1: every type is legal. -/
  isLegal ⦃n : ℕ⦄ (t : Fin n ↪ M) (p : StageType.{u} α n) : R.eval t = some p → p.IsLegal
  /-- Clause 2: exact consistency. -/
  isConsistent : R.IsConsistent
  /-- Clause 3: covering. -/
  isCovering : R.IsCovering
  /-- Clause 4(a)i, generalized saturation. -/
  saturation (x : R.Occurrence) (S : Scheme.{u} (x.arity + 1)) :
    (x.type.cofaces ∩ saturationFamily S).Nonempty → R.RealizesOver x.tuple (saturationFamily S)
  /-- Clause 4(a)ii, the bottom pattern. -/
  bottomPattern (x : R.Occurrence) (S : Scheme.{u} (x.arity + 1)) (ρ : Fin S.card → Label.{u}) :
    (x.type.cofaces ∩ bottomPatternFamily S ρ).Nonempty →
      R.RealizesOver x.tuple (bottomPatternFamily S ρ)
  /-- Clause 4(b), uniformity, for `γ` that is zero or a limit and below the stage. -/
  uniformity (x : R.Occurrence) (γ : Ordinal.{u}) : Order.IsSuccPrelimit γ → γ < α →
    R.RealizesOver x.tuple (uniformityFamily γ)
  /-- Clause 4(c), high-arity dominance, for `γ` below the stage. -/
  dominance (x : R.Occurrence) (γ : Ordinal.{u}) : γ < α →
    R.RealizesOver x.tuple (dominanceFamily γ)

variable {R}

/-- A model has an occurrence. -/
theorem IsModel.nonempty_occurrence (hR : R.IsModel) : Nonempty R.Occurrence :=
  hR.isCovering.nonempty_occurrence

/-- A model has legal types. -/
theorem IsModel.hasLegalTypes {α : Ordinal.{u}} {R : Realization.{u, v} α M} (hR : R.IsModel) :
    R.HasLegalTypes :=
  hR.isLegal

/-- Legal types are preserved by stage reduction (`StageType.IsLegal.reduce`). -/
theorem HasLegalTypes.reduce {α β : Ordinal.{u}} {R : Realization.{u, v} α M}
    (hR : R.HasLegalTypes) (hβ : Order.IsSuccPrelimit β) : (R.reduce hβ).HasLegalTypes :=
  fun _ t p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact (hR t q hq).reduce hβ

/-- A model at a positive stage has an occurrence of every arity: the empty face of any
occurrence is closed, so the empty tuple is typed, and the dominance clause at `γ = 0` extends
every occurrence by a new point. -/
theorem IsModel.exists_arity_eq {α : Ordinal.{u}} {R : Realization.{u, v} α M}
    (hR : R.IsModel) (hα : 0 < α) (k : ℕ) : ∃ x : R.Occurrence, x.arity = k := by
  induction k with
  | zero =>
    obtain ⟨x⟩ := hR.nonempty_occurrence
    have hs := (isSome_eval_face_iff hR.isConsistent x
      (Function.Embedding.ofIsEmpty (α := Fin 0))).mpr (by simpa using x.type.isPlan.empty_mem)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨⟨0, _, p, hp⟩, rfl⟩
  | succ k ih =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨u, -, q, -, hq⟩ := hR.dominance x 0 hα
    exact ⟨⟨_, u, q, hq⟩, rfl⟩

/-- A model at a positive stage has occurrences of arbitrarily large arity. -/
theorem IsModel.exists_le_arity {α : Ordinal.{u}} {R : Realization.{u, v} α M}
    (hR : R.IsModel) (hα : 0 < α) (k : ℕ) : ∃ x : R.Occurrence, k ≤ x.arity :=
  (hR.exists_arity_eq hα k).imp fun _ h ↦ h.ge

/-- **A model at a positive stage is infinite.** -/
theorem IsModel.infinite {α : Ordinal.{u}} {R : Realization.{u, v} α M}
    (hR : R.IsModel) (hα : 0 < α) : Infinite M := by
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  have := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := hR.exists_le_arity hα (Fintype.card M + 1)
  have h := Fintype.card_le_of_embedding x.tuple
  rw [Fintype.card_fin] at h
  omega

/-- **The saturation clause of the source**: at a stage that is zero or a limit, a model realizes,
over every occurrence of type `p`, a coface of `p` on every legal scheme `S` whose face along the
initial segment is the scheme of `p`. -/
theorem IsModel.saturation_of_isLegal (hR : R.IsModel) (hα : Order.IsSuccPrelimit α)
    (x : R.Occurrence) {S : Scheme.{u} (x.arity + 1)} (hS : S.IsLegal)
    (hf : univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces)
    (hp : S.comap Fin.castSuccEmb = x.type.toScheme) :
    R.RealizesOver x.tuple (x.type.cofaces ∩ saturationFamily S) :=
  (hR.saturation x S (nonempty_cofaces_inter_saturationFamily hα hS hf hp)).inter_cofaces
    hR.isConsistent hR.isLegal

/-- **The bottom-pattern clause of the source**: at a stage that is zero or a limit, a model
realizes, over every occurrence of type `p`, a coface of `p` on every legal scheme `S` extending
the scheme of `p`, with the bottom pattern of any lawful section of `S` extending the labels of
`p`. -/
theorem IsModel.bottomPattern_of_isLawful (hR : R.IsModel) (hα : Order.IsSuccPrelimit α)
    (x : R.Occurrence) {S : Scheme.{u} (x.arity + 1)} (hS : S.IsLegal)
    (hf : univ.map Fin.castSuccEmb ∈ S.toCellScheme.faces)
    (hp : S.comap Fin.castSuccEmb = x.type.toScheme) {ρ : Fin S.card → Label.{u}}
    (hρ : S.rows.IsLawful ρ)
    (hext : ∀ (i : Fin (S.comap Fin.castSuccEmb).card) (j : Fin x.type.card), (i : ℕ) = j →
      ρ (S.cellMap Fin.castSuccEmb i) = x.type.label j) :
    R.RealizesOver x.tuple (x.type.cofaces ∩ bottomPatternFamily S ρ) :=
  (hR.bottomPattern x S ρ (nonempty_cofaces_inter_bottomPatternFamily hα hS hf hp hρ hext)
    ).inter_cofaces hR.isConsistent hR.isLegal

/-! ### Transport along a bijection of carriers -/

/-- **Transport of models** along a bijection of carriers. -/
theorem IsModel.map (hR : R.IsModel) (e : M ≃ N) : (R.map e).IsModel where
  nonempty := hR.nonempty.map e
  isLegal _ t p hp := hR.isLegal (t.trans e.symm.toEmbedding) p hp
  isConsistent := hR.isConsistent.map e
  isCovering := hR.isCovering.map e
  saturation y S hne := (realizesOver_map_iff e).mpr (hR.saturation (y.comap e) S hne)
  bottomPattern y S ρ hne := (realizesOver_map_iff e).mpr (hR.bottomPattern (y.comap e) S ρ hne)
  uniformity y γ hγ hγα := (realizesOver_map_iff e).mpr (hR.uniformity (y.comap e) γ hγ hγα)
  dominance y γ hγα := (realizesOver_map_iff e).mpr (hR.dominance (y.comap e) γ hγα)

/-- Modelhood is preserved and reflected by transport. -/
@[simp] theorem isModel_map_iff (e : M ≃ N) : (R.map e).IsModel ↔ R.IsModel :=
  ⟨fun h ↦ map_symm_map R e ▸ h.map e.symm, fun h ↦ h.map e⟩

/-! ### Stage reduction -/

section Reduce

variable (hR : R.IsModel)
include hR

/-- **Saturation reduces**: at every stage `β` that is zero or a limit, the stage reduction of a
model satisfies the saturation clause.  A coface at `β` lifts at the cap `⊥`. -/
theorem IsModel.reduce_saturation (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccPrelimit β)
    (y : (R.reduce hβ).Occurrence) (S : Scheme.{u} (y.arity + 1))
    (hne : (y.type.cofaces ∩ saturationFamily S).Nonempty) :
    (R.reduce hβ).RealizesOver y.tuple (saturationFamily S) := by
  obtain ⟨x, rfl⟩ := Occurrence.exists_reduce_eq hβ y
  obtain ⟨q', hq', hS⟩ := hne
  obtain ⟨ρ, hρ, -, hext⟩ := exists_isLawful_lift (p := x.type) hβ hq'.1 hq'.2
    (isSelfVisible_bot _) bot_le
  exact (hR.saturation x S ⟨_, ofIsLawful_mem_cofaces_of_lift hα hβ hq' hρ hext, hS⟩).reduce hβ
    fun _ ↦ reduce_mem_saturationFamily hβ

/-- **The bottom pattern reduces** to every limit stage `β > 0`.  A coface at `β` lifts at a
positive self-visible cap below `β`, which keeps the bottom pattern. -/
theorem IsModel.reduce_bottomPattern (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccLimit β)
    (y : (R.reduce hβ.isSuccPrelimit).Occurrence) (S : Scheme.{u} (y.arity + 1))
    (ρ : Fin S.card → Label.{u}) (hne : (y.type.cofaces ∩ bottomPatternFamily S ρ).Nonempty) :
    (R.reduce hβ.isSuccPrelimit).RealizesOver y.tuple (bottomPatternFamily S ρ) := by
  obtain ⟨x, rfl⟩ := Occurrence.exists_reduce_eq _ y
  obtain ⟨q', hq', hS, hpat⟩ := hne
  obtain ⟨c, hc0, hcβ, hc⟩ :=
    exists_lt_lt_isSelfVisible hβ.isSuccPrelimit
      (by simpa [Ordinal.bot_eq_zero] using hβ.bot_lt)
      (x.arity + 1)
  obtain ⟨ρ', hρ', hρc, hext⟩ := exists_isLawful_lift (p := x.type) hβ.isSuccPrelimit hq'.1 hq'.2
    hc (by exact_mod_cast hcβ.le)
  have hcb : (c : Label.{u}) ≠ ⊥ := WithBot.coe_ne_bot
  have key (d : Fin q'.card) : ρ' d = ⊥ ↔ q'.label d = ⊥ := by
    simpa only [eq_iff_iff, min_eq_bot, hcb, or_false] using congrArg (· = ⊥) (hρc d)
  exact (hR.bottomPattern x S ρ ⟨_, ofIsLawful_mem_cofaces_of_lift hα hβ.isSuccPrelimit hq' hρ'
    hext, hS, fun i j hij hg ↦ reduce_eq_bot_iff.trans ((key i).trans (hpat i j hij hg))⟩).reduce _
    fun _ ↦ reduce_mem_bottomPatternFamily _

variable {β : Ordinal.{u}} (hβ : Order.IsSuccPrelimit β) (hβα : β ≤ α)
include hβ hβα

/-- **Uniformity reduces** to every stage `β ≤ α` that is zero or a limit: for `γ < β` the block
`[γ, γ + ω)` lies below `β`, so stage reduction keeps a realized member of the family. -/
theorem IsModel.reduce_uniformity (y : (R.reduce hβ).Occurrence) (γ : Ordinal.{u})
    (hγ : Order.IsSuccPrelimit γ) (hγβ : γ < β) :
    (R.reduce hβ).RealizesOver y.tuple (uniformityFamily γ) := by
  obtain ⟨x, rfl⟩ := Occurrence.exists_reduce_eq hβ y
  exact (hR.uniformity x γ hγ (hγβ.trans_le hβα)).reduce hβ fun _ ↦
    reduce_mem_uniformityFamily hβ hγβ

/-- **Dominance reduces** to every stage `β ≤ α` that is zero or a limit: stage reduction never
lowers a label. -/
theorem IsModel.reduce_dominance (y : (R.reduce hβ).Occurrence) (γ : Ordinal.{u}) (hγβ : γ < β) :
    (R.reduce hβ).RealizesOver y.tuple (dominanceFamily γ) := by
  obtain ⟨x, rfl⟩ := Occurrence.exists_reduce_eq hβ y
  exact (hR.dominance x γ (hγβ.trans_le hβα)).reduce hβ fun _ ↦ reduce_mem_dominanceFamily hβ

end Reduce

/-- **Reduction of models** [Kni26, Definition 5.1.1]: the stage reduction of a model at a stage
`α` that is zero or a limit to a limit stage `0 < β ≤ α` is a model; this is [Kni26, Lemma 5.2.1]
for `β ≠ 0`.  The reduction to stage 0 is not covered: the reduction of the bottom-pattern
clause lifts at a positive self-visible cap `c ≤ β`, and there is none when `β = 0`.  The base
stage of the construction is `ω`. -/
theorem IsModel.reduce (hR : R.IsModel) (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccLimit β)
    (hβα : β ≤ α) : (R.reduce hβ.isSuccPrelimit).IsModel where
  nonempty := hR.nonempty
  isLegal := hR.hasLegalTypes.reduce _
  isConsistent := hR.isConsistent.reduce _
  isCovering := hR.isCovering.reduce _
  saturation := hR.reduce_saturation hα _
  bottomPattern := hR.reduce_bottomPattern hα hβ
  uniformity := hR.reduce_uniformity _ hβα
  dominance := hR.reduce_dominance _ hβα

/-- **Reduction of a model below its stage has a top label**: for a model `S` at `α` and a stage
`β < α` that is zero or a limit, some type of the reduction of `S` to `β` is not top-free.  Over an
occurrence given by covering, the uniformity clause of `S` at `γ = β` realizes a label at least
`β`, which reduction to `β` sends to the formal top (`Label.reduce_of_le`).  No other clause of a
model is used. -/
theorem IsModel.exists_not_isTopFree_reduce {S : Realization.{u, v} α M} (hS : S.IsModel)
    (hβ : Order.IsSuccPrelimit β) (hβα : β < α) :
    ∃ (n : ℕ) (t : Fin n ↪ M) (p : StageType.{u} β n),
      (S.reduce hβ).eval t = some p ∧ ¬ p.IsTopFree := by
  obtain ⟨x⟩ := hS.nonempty_occurrence
  obtain ⟨u, -, q, ⟨d, hd, -⟩, hq⟩ := hS.uniformity x β hβ hβα
  exact ⟨_, u, q.reduce hβ, by rw [reduce_eval, hq, Option.map_some], fun h ↦ h d (reduce_of_le hd)⟩

/-! ### Isomorphisms -/

section Iso

variable (R) in
/-- An **isomorphism** from `R` to a realization `S` on `N`: a bijection of carriers carrying `R`
to `S`. -/
def Iso (S : Realization.{u, w} α N) : Type (max v w) :=
  {e : M ≃ N // R.map e = S}

variable (R) in
/-- `R` and `S` are **isomorphic**. -/
def IsIso (S : Realization.{u, w} α N) : Prop :=
  Nonempty (R.Iso S)

variable {S : Realization.{u, w} α N} {T : Realization.{u, x} α P}

variable (R) in
/-- The identity isomorphism. -/
def Iso.refl : R.Iso R :=
  ⟨Equiv.refl M, map_refl R⟩

/-- The inverse of an isomorphism. -/
def Iso.symm (i : R.Iso S) : S.Iso R :=
  ⟨i.1.symm, by obtain ⟨e, rfl⟩ := i; exact map_symm_map R e⟩

/-- The composite of two isomorphisms. -/
def Iso.trans (i : R.Iso S) (j : S.Iso T) : R.Iso T :=
  ⟨i.1.trans j.1, by obtain ⟨e, rfl⟩ := i; obtain ⟨e', rfl⟩ := j; exact (map_map R e e').symm⟩

/-- Transport along `e` is isomorphic to the original realization. -/
theorem isIso_map (e : M ≃ N) : R.IsIso (R.map e) :=
  ⟨⟨e, rfl⟩⟩

/-- Every realization is isomorphic to itself. -/
theorem IsIso.refl (R : Realization.{u, v} α M) : R.IsIso R := ⟨Iso.refl R⟩

/-- Isomorphism is symmetric. -/
theorem IsIso.symm (h : R.IsIso S) : S.IsIso R := h.map Iso.symm

/-- Isomorphism is transitive. -/
theorem IsIso.trans (h : R.IsIso S) (h' : S.IsIso T) : R.IsIso T :=
  h.elim fun i ↦ h'.elim fun j ↦ ⟨i.trans j⟩

variable (α M) in
/-- **Realizations up to isomorphism**: isomorphism as an equivalence relation on the realizations
at stage `α` on the carrier `M`. -/
def isoSetoid : Setoid (Realization.{u, v} α M) where
  r := IsIso
  iseqv := ⟨IsIso.refl, IsIso.symm, IsIso.trans⟩

/-- The relation of `isoSetoid` is isomorphism. -/
@[simp] theorem isoSetoid_r {R R' : Realization.{u, v} α M} : (isoSetoid α M).r R R' ↔ R.IsIso R' :=
  Iff.rfl

/-- The stage reduction of an isomorphism. -/
def Iso.reduce (i : R.Iso S) (hβ : Order.IsSuccPrelimit β) : (R.reduce hβ).Iso (S.reduce hβ) :=
  ⟨i.1, by obtain ⟨e, rfl⟩ := i; exact (reduce_map R hβ e).symm⟩

/-- **Stage reduction preserves isomorphism.** -/
theorem IsIso.reduce (h : R.IsIso S) (hβ : Order.IsSuccPrelimit β) :
    (R.reduce hβ).IsIso (S.reduce hβ) :=
  h.map (Iso.reduce · hβ)

/-- **Modelhood is invariant under isomorphism.** -/
theorem IsIso.isModel_iff (h : R.IsIso S) : R.IsModel ↔ S.IsModel := by
  obtain ⟨e, rfl⟩ := h
  exact (isModel_map_iff e).symm

end Iso

/-! ### Finite-cut receiving -/

section Receiving

variable (R)

/-- The **finite-cut receiving property**: over every occurrence, for every coface `d` of its type
and every permitted cutoff `c`, some point extends the occurrence to one with a type on the scheme
of `d` with the observation of `d` at `c`. -/
def HasFiniteCutReceiving : Prop :=
  ∀ (x : R.Occurrence), ∀ d ∈ x.type.cofaces, ∀ c : Label.{u}, IsPermittedCutoff α c →
    R.RealizesOver x.tuple (receivingFamily d c)

variable {R}

/-- **Transport of receiving**: the finite-cut receiving property is preserved and reflected by
transport along a bijection of carriers. -/
theorem hasFiniteCutReceiving_map_iff (e : M ≃ N) :
    (R.map e).HasFiniteCutReceiving ↔ R.HasFiniteCutReceiving := by
  refine ⟨fun h x d hd c hc ↦ ?_, fun h y d hd c hc ↦
    (realizesOver_map_iff e).mpr (h (y.comap e) d hd c hc)⟩
  have key : (x.map e).tuple.trans e.symm.toEmbedding = x.tuple := by
    ext
    exact e.symm_apply_apply _
  exact key ▸ (realizesOver_map_iff (R := R) e).mp (h (x.map e) d hd c hc)

/-- Isomorphic realizations have the finite-cut receiving property together. -/
theorem IsIso.hasFiniteCutReceiving_iff {S : Realization.{u, w} α N} (h : R.IsIso S) :
    R.HasFiniteCutReceiving ↔ S.HasFiniteCutReceiving := by
  obtain ⟨e, rfl⟩ := h
  exact (hasFiniteCutReceiving_map_iff e).symm

variable (R) in
/-- The **finite-extension receiving property**: for every actual root `t` of type `p`, every legal
stage type `D` restricting to `p` along an embedding `g` of coordinates, and every permitted cutoff
`c`, some injective tuple `u` extends `t` along `g` literally and has a type in the receiving
family of `D` at `c`. -/
def HasFiniteExtensionReceiving : Prop :=
  ∀ ⦃n m : ℕ⦄ (t : Fin n ↪ M) (p : StageType.{u} α n), R.eval t = some p →
    ∀ (D : StageType.{u} α m) (g : Fin n ↪ Fin m), D.IsLegal → restrictFace g D = some p →
      ∀ c : Label.{u}, IsPermittedCutoff α c →
        ∃ u : Fin m ↪ M, g.trans u = t ∧ ∃ q ∈ receivingFamily D c, R.eval u = some q

/-- **Finite-extension receiving gives finite-cut receiving**: the case of a donor on one more
point, along the initial segment. -/
theorem HasFiniteExtensionReceiving.hasFiniteCutReceiving (h : R.HasFiniteExtensionReceiving) :
    R.HasFiniteCutReceiving :=
  fun x d hd c hc ↦ h x.tuple x.type x.eval_tuple d Fin.castSuccEmb hd.1 hd.2 c hc

/-- **Finite-cut receiving from positive roots**: a realization on a nonempty carrier with legal
types, exactly consistent and covering, that receives over every occurrence of positive arity has
the finite-cut receiving property, provided its stage has the amalgam over the empty face.  Over
the empty root, the one-point donor is amalgamated with the type of an occurrence of positive
arity given by covering, received over that occurrence, and restricted to the new point. -/
theorem hasFiniteCutReceiving_of_pos {C : Realization.{u, v} α M} (hne : Nonempty M)
    (hl : C.HasLegalTypes) (hc : C.IsConsistent) (hcov : C.IsCovering)
    (hamal : ∀ ⦃n : ℕ⦄ (P : StageType.{u} α n) (d : StageType.{u} α 1), P.IsLegal → d.IsLegal →
      ∃ Q ∈ P.cofaces, restrictFace (Fin.natAddEmb n) Q = some d)
    (hpos : ∀ x : C.Occurrence, 0 < x.arity → ∀ D ∈ x.type.cofaces, ∀ c : Label.{u},
      IsPermittedCutoff α c → C.RealizesOver x.tuple (receivingFamily D c)) :
    C.HasFiniteCutReceiving := by
  rintro ⟨_ | n, t, p, ht⟩ D hD c hc'
  · obtain ⟨a⟩ := hne
    obtain ⟨m, u, f, -, hu⟩ :=
      hcov (⟨fun _ ↦ a, fun i j _ ↦ Subsingleton.elim i j⟩ : Fin 1 ↪ M)
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨Q, hQ, hQD⟩ := hamal P D (hl u P hP) hD.1
    obtain ⟨w, -, q, hq, hwq⟩ := hpos ⟨m, u, P, hP⟩ (f 0).pos Q hQ c hc'
    obtain ⟨q', hq', hq'D⟩ := exists_restrictFace_mem_receivingFamily hq hQD
    exact ⟨(Fin.natAddEmb m).trans w, Function.Embedding.ext fun i ↦ i.elim0, q', hq'D,
      (hc w q _ hwq).trans hq'⟩
  · exact hpos ⟨n + 1, t, p, ht⟩ n.succ_pos D hD c hc'

end Receiving

end VaughtConjecture.Realization

end

-- VaughtConjecture.Language.Structure
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Language.Basic
-- import VaughtConjecture.Realization.Model

/-!
# Structures of the base language and realizations at stage `ω`

Roadmap, Layer 2 (the realization/structure round trips, isomorphism preservation and
reflection; an abstract realization calculus is not a substitute for syntax correspondence);
semantic contract, items 1 and 4.

**From realizations to structures.**  A realization `R` at stage `ω` on `M` is read as a
structure of the base language on `M` (`Realization.toStructure`): the relation `P_p` holds of a
tuple `xs : Fin n → M` exactly when `xs` is injective and `R` evaluates it to the stage type of
`p`.  Tuples with repeated points satisfy no relation, and a tuple with an illegal type satisfies
none either: the language has symbols only for legal stage types.

**From structures to realizations.**  A structure `M` of the base language is read as a
realization at stage `ω` (`baseLanguage.toRealization`): an injective tuple is typed when some
relation holds of it, with the stage type of a chosen such relation.  The structures that arise
from realizations are the **type assignments** (`baseLanguage.IsTypeAssignment`): a relation
holds only of injective tuples, and at most one relation holds of each tuple.  These are the
arity-preservation clauses of the sentence of [Kni26, Definition 3.3.3], clause 1.

**Round trips.**  The structure of the realization of a type assignment is the type assignment
(`baseLanguage.toStructure_toRealization`), and the realization of the structure of a realization
with legal types is the realization (`baseLanguage.toRealization_toStructure`); so the type
assignments on `M` are exactly the structures of realizations on `M`
(`baseLanguage.isTypeAssignment_iff_exists_toStructure_eq`).  A realization has legal types
(`Realization.HasLegalTypes`) when every type it assigns is legal, as for a model; the realization
of a structure always has legal types (`baseLanguage.hasLegalTypes_toRealization`).

**Transport and isomorphism.**  The structure of the transport `R.map e` of a realization along a
bijection of carriers is the structure induced by `e` (`Realization.toStructure_map`).  So an
isomorphism of realizations is an isomorphism of their structures
(`Realization.Iso.toStructureEquiv`, from `Equiv.inducedStructureEquiv`), and conversely for
realizations with legal types an isomorphism of structures is an isomorphism of realizations
(`Realization.isIso_iff_nonempty_equiv`); the converse pulls tuples back along the isomorphism
(`relMap_trans_symm_toEmbedding`, stated for an arbitrary language).  On the structure side,
isomorphic type assignments have isomorphic realizations and conversely
(`baseLanguage.isIso_toRealization_iff`, from the round trips).  The structure induced on the
target of an isomorphism of structures is the target structure
(`FirstOrder.Language.Equiv.inducedStructure_eq`).

## References

The structure of a realization is [Kni26, Definition 3.3.4], and the correspondence between
structures and realizations is the content of [Kni26, Proposition 3.3.5], for R. W. Knight,
*A counterexample to Vaught's Conjecture using generalised Stone spaces* (draft, 20 February
2026).
-/

universe u v w

open FirstOrder in
/-- **The structure induced along an isomorphism is the target structure**: for an isomorphism
`e : M ≃[L] N` of structures, the structure induced on `N` by the underlying bijection of `e` is
the given structure of `N`. -/
theorem FirstOrder.Language.Equiv.inducedStructure_eq {L : FirstOrder.Language}
    {M : Type v} {N : Type w} [L.Structure M] [t : L.Structure N] (e : M ≃[L] N) :
    @_root_.Equiv.inducedStructure L M N _ (e : M ≃ N) = t := by
  refine Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun xs ↦ ?_)
    (funext fun _ ↦ funext fun r ↦ funext fun xs ↦ propext (e.symm.map_rel r xs))
  -- the induced function is `e ∘ f ∘ e.symm`
  change e (Structure.funMap f (e.symm ∘ xs)) = _
  rw [e.map_fun]
  congr 1
  ext
  simp

namespace VaughtConjecture

open FirstOrder Language Structure Ordinal baseLanguage

variable {M : Type v} {N : Type w} {n : ℕ}

/-- **Pulling a tuple back along an isomorphism of structures**: a relation holds of an injective
tuple of the target exactly when it holds of its pullback `t.trans e.symm.toEmbedding`. -/
theorem relMap_trans_symm_toEmbedding {L : Language} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {k : ℕ} (r : L.Relations k) (t : Fin k ↪ N) :
    RelMap r ⇑(t.trans (e : M ≃ N).symm.toEmbedding) ↔ RelMap r ⇑t :=
  e.symm.map_rel r t

namespace Realization

variable (R : Realization.{u, v} ω M)

/-- The **structure of a realization** at stage `ω` [Kni26, Definition 3.3.4]: the relation `P_p`
holds of a tuple exactly when the tuple is injective and has the stage type of `p`. -/
@[instance_reducible] def toStructure : baseLanguage.{u}.Structure M where
  RelMap p xs := ∃ h : Function.Injective xs, R.eval ⟨xs, h⟩ = some (type p)

/-- A relation holds in the structure of a realization exactly when the tuple is injective and has
the stage type of the relation. -/
theorem relMap_toStructure (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) :
    @RelMap _ M R.toStructure n p xs ↔
      ∃ h : Function.Injective xs, R.eval ⟨xs, h⟩ = some (type p) :=
  Iff.rfl

/-- On an injective tuple, a relation holds in the structure of a realization exactly when the
tuple has the stage type of the relation. -/
theorem relMap_toStructure_embedding (p : baseLanguage.{u}.Relations n) (t : Fin n ↪ M) :
    @RelMap _ M R.toStructure n p t ↔ R.eval t = some (type p) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨t.injective, h⟩⟩

/-- **Transport of structures**: the structure of the transport of a realization along a bijection
of carriers is the structure induced by the bijection. -/
theorem toStructure_map (e : M ≃ N) :
    (R.map e).toStructure = @Equiv.inducedStructure baseLanguage.{u} M N R.toStructure e :=
  structure_ext fun _ _ xs ↦ ⟨fun ⟨h, hp⟩ ↦ ⟨e.symm.injective.comp h, hp⟩,
    fun ⟨h, hp⟩ ↦ ⟨(Function.Injective.of_comp_iff e.symm.injective xs).mp h, hp⟩⟩

variable {R} {S : Realization.{u, w} ω N}

/-- An **isomorphism of realizations** is an isomorphism of their structures: along `e`, the
structure of `R.map e` is the structure induced by `e` (`toStructure_map`), and `e` is an
isomorphism onto the induced structure (`Equiv.inducedStructureEquiv`). -/
def Iso.toStructureEquiv (i : R.Iso S) :
    @Language.Equiv baseLanguage.{u} M N R.toStructure S.toStructure :=
  letI := R.toStructure
  letI := S.toStructure
  { toEquiv := i.1
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun p xs ↦ by
      obtain ⟨e, rfl⟩ := i
      have h := @Language.Equiv.map_rel _ M N R.toStructure (Equiv.inducedStructure e)
        (Equiv.inducedStructureEquiv e) _ p xs
      rwa [Equiv.toFun_inducedStructureEquiv, ← toStructure_map] at h }

/-- The underlying bijection of the isomorphism of structures is that of the isomorphism of
realizations. -/
@[simp] theorem Iso.toStructureEquiv_toEquiv (i : R.Iso S) :
    @Language.Equiv.toEquiv baseLanguage.{u} M N R.toStructure S.toStructure
      i.toStructureEquiv = i.1 :=
  rfl

/-- **Isomorphisms of structures are isomorphisms of realizations**: for realizations with legal
types, a bijection of carriers that is an isomorphism of their structures carries one realization
to the other. -/
theorem map_eq_of_equiv (hR : R.HasLegalTypes) (hS : S.HasLegalTypes)
    (e : @Language.Equiv baseLanguage.{u} M N R.toStructure S.toStructure) :
    R.map (@Language.Equiv.toEquiv baseLanguage.{u} M N R.toStructure S.toStructure e) = S := by
  let := R.toStructure
  let := S.toStructure
  ext k t : 1
  rw [map_eval]
  have key (q : baseLanguage.{u}.Relations k) :
      R.eval (t.trans (e : M ≃ N).symm.toEmbedding) = some (type q) ↔ S.eval t = some (type q) := by
    rw [← relMap_toStructure_embedding, ← relMap_toStructure_embedding,
      relMap_trans_symm_toEmbedding]
  refine Option.ext fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (key (symbol q (hR _ _ h))).mp h
  · exact (key (symbol q (hS _ _ h))).mpr h

/-- **Isomorphism of realizations is isomorphism of structures**, for realizations with legal
types. -/
theorem isIso_iff_nonempty_equiv (hR : R.HasLegalTypes) (hS : S.HasLegalTypes) :
    R.IsIso S ↔ Nonempty (@Language.Equiv baseLanguage.{u} M N R.toStructure S.toStructure) :=
  ⟨fun ⟨i⟩ ↦ ⟨i.toStructureEquiv⟩, fun ⟨e⟩ ↦ ⟨⟨_, map_eq_of_equiv hR hS e⟩⟩⟩

end Realization

namespace baseLanguage

section ToRealization

variable (M) [baseLanguage.{u}.Structure M]

open Classical in
/-- The **realization of a structure** of the base language: an injective tuple has the stage type
of a chosen relation holding of it, and no type if none holds. -/
noncomputable def toRealization : Realization.{u, v} ω M where
  eval {k} t :=
    if h : ∃ p : baseLanguage.{u}.Relations k, RelMap p ⇑t then some (type h.choose) else none

/-- The structure is a **type assignment**: a relation holds only of injective tuples, and at most
one relation holds of each tuple.  These are the arity-preservation clauses of
[Kni26, Definition 3.3.3], clause 1. -/
structure IsTypeAssignment : Prop where
  /-- A relation holds only of injective tuples. -/
  injective ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) :
    RelMap p xs → Function.Injective xs
  /-- At most one relation holds of each tuple. -/
  unique ⦃n : ℕ⦄ (p q : baseLanguage.{u}.Relations n) (xs : Fin n → M) :
    RelMap p xs → RelMap q xs → p = q

variable {M}

/-- A tuple is typed in the realization of a structure exactly when some relation holds of it. -/
theorem isSome_toRealization_eval_iff (t : Fin n ↪ M) :
    ((toRealization M).eval t).isSome ↔ ∃ p : baseLanguage.{u}.Relations n, RelMap p ⇑t := by
  simp only [toRealization]
  split_ifs with h <;> simp [h]

/-- A tuple has the stage type of a relation in the realization of a structure when the relation
holds of it and no other relation does. -/
theorem toRealization_eval_eq_some_of_unique {t : Fin n ↪ M} {p : baseLanguage.{u}.Relations n}
    (hp : RelMap p ⇑t) (hu : ∀ q : baseLanguage.{u}.Relations n, RelMap q ⇑t → q = p) :
    (toRealization M).eval t = some (type p) := by
  have hex : ∃ p, RelMap p ⇑t := ⟨p, hp⟩
  simp only [toRealization, hex, ↓reduceDIte]
  exact congrArg (some ∘ type) (hu _ hex.choose_spec)

/-- A tuple is untyped in the realization of a structure exactly when no relation holds of it. -/
theorem toRealization_eval_eq_none_iff (t : Fin n ↪ M) :
    (toRealization M).eval t = none ↔ ∀ p : baseLanguage.{u}.Relations n, ¬ RelMap p ⇑t := by
  rw [← Option.not_isSome_iff_eq_none, isSome_toRealization_eval_iff, not_exists]

/-- **The realization of a structure has legal types**: its types are stage types of relation
symbols. -/
theorem hasLegalTypes_toRealization : (toRealization M).HasLegalTypes := by
  intro k t q hq
  simp only [toRealization] at hq
  split_ifs at hq with h
  exact Option.some_injective _ hq ▸ isLegal_type _

/-- The type of a tuple in the realization of a structure is the stage type of a relation holding
of it. -/
theorem exists_relMap_of_toRealization_eval {t : Fin n ↪ M} {q : StageType.{u} ω n}
    (hq : (toRealization M).eval t = some q) :
    ∃ p : baseLanguage.{u}.Relations n, type p = q ∧ RelMap p ⇑t := by
  simp only [toRealization] at hq
  split_ifs at hq with h
  exact ⟨_, Option.some_injective _ hq, h.choose_spec⟩

namespace IsTypeAssignment

variable (h : IsTypeAssignment M)
include h

/-- In the realization of a type assignment, an injective tuple has the stage type of a relation
exactly when the relation holds of it. -/
theorem toRealization_eval_eq_some_iff (t : Fin n ↪ M) (p : baseLanguage.{u}.Relations n) :
    (toRealization M).eval t = some (type p) ↔ RelMap p ⇑t := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨p', hp', h'⟩ := exists_relMap_of_toRealization_eval hp
    rwa [type_injective hp'] at h'
  · exact toRealization_eval_eq_some_of_unique hp fun q hq ↦ h.unique _ _ _ hq hp

/-- In a type assignment, a relation holds of a tuple exactly when the tuple is injective and has
the stage type of the relation in the realization. -/
theorem relMap_iff (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) :
    RelMap p xs ↔ ∃ hx : Function.Injective xs, (toRealization M).eval ⟨xs, hx⟩ = some (type p) :=
  ⟨fun hp ↦ ⟨h.injective p xs hp, (h.toRealization_eval_eq_some_iff ⟨xs, _⟩ p).mpr hp⟩,
    fun ⟨hx, hp⟩ ↦ (h.toRealization_eval_eq_some_iff ⟨xs, hx⟩ p).mp hp⟩

end IsTypeAssignment

/-- **Round trip on structures**: the structure of the realization of a type assignment is the
type assignment. -/
theorem toStructure_toRealization (h : IsTypeAssignment M) :
    (toRealization M).toStructure = ‹baseLanguage.{u}.Structure M› :=
  structure_ext fun _ p xs ↦ (h.relMap_iff p xs).symm

end ToRealization

/-- The structure of a realization is a type assignment. -/
theorem isTypeAssignment_toStructure (R : Realization.{u, v} ω M) :
    @IsTypeAssignment M R.toStructure :=
  letI := R.toStructure
  ⟨fun _ _ _ ⟨h, _⟩ ↦ h, fun _ _ _ _ ⟨_, hp⟩ ⟨_, hq⟩ ↦ type_injective
    (Option.some_injective _ (hp.symm.trans hq))⟩

/-- **Round trip on realizations**: the realization of the structure of a realization with legal
types is the realization. -/
theorem toRealization_toStructure {R : Realization.{u, v} ω M} (hR : R.HasLegalTypes) :
    @toRealization M R.toStructure = R := by
  let := R.toStructure
  ext k t : 1
  refine Option.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := exists_relMap_of_toRealization_eval hq
    exact (R.relMap_toStructure_embedding p t).mp hp
  · rw [← type_symbol q (hR t q hq)] at hq ⊢
    exact ((isTypeAssignment_toStructure R).toRealization_eval_eq_some_iff t _).mpr
      ((R.relMap_toStructure_embedding _ t).mpr hq)

/-- **The type assignments are the structures of realizations**: a structure of the base language
is a type assignment exactly when it is the structure of a realization (which may be taken with
legal types, as the realization of the structure). -/
theorem isTypeAssignment_iff_exists_toStructure_eq [baseLanguage.{u}.Structure M] :
    IsTypeAssignment M ↔ ∃ R : Realization.{u, v} ω M, R.toStructure = ‹_› :=
  ⟨fun h ↦ ⟨_, toStructure_toRealization h⟩, fun ⟨R, hR⟩ ↦ hR ▸ isTypeAssignment_toStructure R⟩

section Iso

variable [baseLanguage.{u}.Structure M] [baseLanguage.{u}.Structure N]

/-- **Transport of realizations of structures**: along an isomorphism of structures, the
realization of a type assignment is carried to the realization of the target. -/
theorem toRealization_map (h : IsTypeAssignment M) (e : M ≃[baseLanguage.{u}] N) :
    (toRealization M).map (e : M ≃ N) = toRealization N := by
  ext k t : 1
  rw [Realization.map_eval]
  set t' : Fin k ↪ M := t.trans (e : M ≃ N).symm.toEmbedding
  have hrel (p : baseLanguage.{u}.Relations k) : RelMap p ⇑t ↔ RelMap p ⇑t' :=
    (relMap_trans_symm_toEmbedding e p t).symm
  refine Option.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := exists_relMap_of_toRealization_eval hq
    exact toRealization_eval_eq_some_of_unique ((hrel p).mpr hp) fun q hq ↦
      h.unique _ _ _ ((hrel q).mp hq) hp
  · obtain ⟨p, rfl, hp⟩ := exists_relMap_of_toRealization_eval hq
    exact (h.toRealization_eval_eq_some_iff t' p).mpr ((hrel p).mp hp)

/-- **Isomorphic type assignments have isomorphic realizations, and conversely**: two type
assignments are isomorphic structures exactly when their realizations are isomorphic. -/
theorem isIso_toRealization_iff (hM : IsTypeAssignment M) (hN : IsTypeAssignment N) :
    (toRealization M).IsIso (toRealization N) ↔ Nonempty (M ≃[baseLanguage.{u}] N) := by
  rw [Realization.isIso_iff_nonempty_equiv hasLegalTypes_toRealization hasLegalTypes_toRealization,
    toStructure_toRealization hM, toStructure_toRealization hN]

end Iso

end baseLanguage

end VaughtConjecture

end

-- VaughtConjecture.Language.Sentence
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Lomega1omega.CountableIndex
-- import InfinitaryLogic.Lomega1omega.FiniteQuantification
-- import VaughtConjecture.Language.Structure

/-!
# The four-family sentence

Roadmap, Layer 2 (the literal infinitary sentence: the structural clauses, namely injective
tuples, unique labels, exact face coherence, covering, and nonemptiness, and the four extension
families; bottom-pattern parameters encoded through their finite observational quotient, with no
quantification over an uncountable collection of labellings); semantic contract, items 1 and 5.

All formulas are formulas of the base language in `L_{ω₁,ω}` (`BoundedFormulaω`), with no free
variables and `n` bound variables `x₀, …, x_{n-1}`; countable conjunctions and disjunctions over a
countable index type are the library's `ciInf` and `ciSup`.

* `atom p f` is the atomic formula `P_p(x_{f 0}, …, x_{f (m-1)})`, and `atomOfSet U f` is the
  disjunction `P_U` of the `P_p` over the members `p` of a set `U` of relation symbols
  [Kni26, Definition 3.3.2]; `BoundedFormulaω.distinct n` says that the bound variables are
  pairwise distinct.  It, its realization, and the realization `BoundedFormulaω.realize_alls` of
  universal closures at the empty tuple are stated for an arbitrary language.

**The structural clauses** [Kni26, Definition 3.3.3, clauses 1–3], and nonemptiness of the
carrier, a condition of the models of [Kni26, Definition 3.2.1]:

* `nonemptyClause`: `∃ x, ⊤`;
* `arityClause` (clause 1, first part): `∀ x̄, x_i = x_j → ¬ P_p(x̄)` for `i < j`;
* `uniquenessClause` (clause 1, second part): `∀ x̄, ¬ (P_p(x̄) ∧ P_q(x̄))` for `p ≠ q`;
* `consistencyClause` (clause 2): for `f : Fin m ↪ Fin n`, `∀ x̄, P_p(x̄) → P_q(x̄ ∘ f)` when the
  face map sends `p` to `q`, and `∀ x̄, P_p(x̄) → ⋀_q ¬ P_q(x̄ ∘ f)` when it is undefined at `p`
  (`faceFormula`);
* `coveringClause` (clause 3): `∀ x̄, ⋀_{i ≠ j} x_i ≠ x_j → ⋁_k ⋁_p ∃ ȳ, P_p(x̄, ȳ)`, with `p` on
  `n + k` points.

Their conjunction is `structuralSentence`; it holds in `M` exactly when `M` is a type assignment
with a nonempty carrier, exact face coherence, and covering (`IsStructural`,
`realize_structuralSentence_iff`).

**The extension clauses** [Kni26, Definition 3.3.3, clause 4] all have one shape
(`extensionClause`): for a countable parameter type `P n p` and families `U n p a` of stage types
on `n + 1` points, `∀ x̄, P_p(x̄) → ⋀_{a : P n p} ∃ y, P_{U n p a}(x̄, y)`.  Its semantic form is
that some point extends every tuple of type `p` to a tuple with a type in each family
(`RealizesOver`).  The four families are those of `Realization.IsModel`, with exactly its
quantifiers:

* `saturationClause` (generalized saturation): the schemes `S` on `n + 1` points whose instance has
  a member among the cofaces of `p` (`SaturationIndex`);
* `bottomPatternClause` (the bottom pattern): the same, for pairs of a scheme `S` and a *pattern*
  `π : Fin S.card → Bool`, with family that of the labelling `patternLabel π`, bottom exactly where
  `π` holds (`BottomPatternIndex`).  The family of a labelling `ρ` depends on `ρ` only through
  which of its values are bottom (`StageType.bottomPatternFamily_congr`), so this finite
  observational quotient replaces the uncountably many labellings of the source; the realization
  lemma `realize_bottomPatternClause` is stated for every labelling;
* `uniformityClause` (uniformity): the ordinals `γ < ω` that are zero or limits (only `γ = 0`);
* `dominanceClause` (high-arity dominance): the ordinals `γ < ω`.

The **four-family sentence** `fourFamilySentence` is the conjunction of the structural sentence and
the four extension clauses; it holds in `M` exactly when `M` satisfies the corresponding semantic
conditions (`IsFourFamilyModel`, `realize_fourFamilySentence_iff_isFourFamilyModel`).  Its
correspondence with models of stage `ω` is `VaughtConjecture.Language.Satisfaction`.

## Placement

The formula helpers `BoundedFormulaω.distinct`, `BoundedFormulaω.realize_distinct`, and
`BoundedFormulaω.realize_alls`, and `Structure.ext_of_isRelational` (in
`VaughtConjecture.Language.Basic`), hold for an arbitrary language (a relational one for the last)
and are candidates for upstreaming.

## References

The language and the formulas `P_U` are [Kni26, Definitions 3.3.1 and 3.3.2], and the four-family
sentence is the sentence `T` of [Kni26, Definition 3.3.3] together with nonemptiness, for
R. W. Knight, *A counterexample to Vaught's Conjecture using generalised Stone spaces* (draft,
20 February 2026).
-/

universe u v w

/-! ### Formula helpers for an arbitrary language -/

namespace FirstOrder.Language.BoundedFormulaω

variable {L : Language} {α M : Type*} [L.Structure M] {n : ℕ}

/-- The bound variables are pairwise distinct: `⋀_{i ≠ j} x_i ≠ x_j`. -/
noncomputable def distinct (n : ℕ) : L.BoundedFormulaω α n :=
  ciInf fun ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2} ↦
    (equal (Term.var (Sum.inr ij.1.1)) (Term.var (Sum.inr ij.1.2))).not

/-- The distinctness formula holds exactly of the injective tuples. -/
@[simp] theorem realize_distinct {v : α → M} {xs : Fin n → M} :
    (distinct n : L.BoundedFormulaω α n).Realize v xs ↔ Function.Injective xs := by
  simp only [distinct, realize_ciInf, realize_not, realize_equal, Term.realize_var, Sum.elim_inr,
    Subtype.forall, Prod.forall]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne hij, fun h i j hne hij ↦ hne (h hij)⟩

/-- Realization of the universal closure of a formula, read at the empty tuple.  This differs from
`BoundedFormulaInf.realize_alls`, which reads the closure at `default` as a formula; it is a
candidate for upstreaming. -/
@[simp]
theorem realize_alls {v : α → M} (φ : L.BoundedFormulaω α n) :
    Realize φ.alls v Fin.elim0 ↔ ∀ ys : Fin n → M, φ.Realize v ys :=
  BoundedFormulaInf.realize_alls

end FirstOrder.Language.BoundedFormulaω

namespace VaughtConjecture

open FirstOrder Language Structure Ordinal Label

namespace baseLanguage

open BoundedFormulaω StageType

variable {M : Type v} {n m : ℕ}

/-! ### Formulas -/

section Formulas

/-- The atomic formula `P_p(x_{f 0}, …, x_{f (m-1)})` on the bound variables. -/
def atom (p : baseLanguage.{u}.Relations m) (f : Fin m → Fin n) :
    baseLanguage.{u}.BoundedFormulaω Empty n :=
  rel p fun i ↦ Term.var (Sum.inr (f i))

/-- The formula `P_U(x_{f 0}, …, x_{f (m-1)})` of [Kni26, Definition 3.3.2]: the disjunction of
the atomic formulas `P_p` over the members `p` of `U`. -/
noncomputable def atomOfSet (U : Set (baseLanguage.{u}.Relations m)) (f : Fin m → Fin n) :
    baseLanguage.{u}.BoundedFormulaω Empty n :=
  ciSup fun p : U ↦ atom p.1 f

variable [baseLanguage.{u}.Structure M] {v : Empty → M} {xs : Fin n → M}

/-- An atomic formula holds of the tuple read through `f`. -/
@[simp] theorem realize_atom (p : baseLanguage.{u}.Relations m) (f : Fin m → Fin n) :
    (atom p f).Realize v xs ↔ RelMap p (xs ∘ f) :=
  Iff.rfl

/-- The formula `P_U` holds exactly when `P_p` holds for some member `p` of `U`. -/
@[simp] theorem realize_atomOfSet (U : Set (baseLanguage.{u}.Relations m)) (f : Fin m → Fin n) :
    (atomOfSet U f).Realize v xs ↔ ∃ p ∈ U, RelMap p (xs ∘ f) := by
  simp [atomOfSet, realize_ciSup]

end Formulas

/-! ### The structural clauses -/

section Structural

/-- **Nonemptiness**: `∃ x, ⊤`. -/
def nonemptyClause : baseLanguage.{u}.Sentenceω :=
  (⊤ : baseLanguage.{u}.BoundedFormulaω Empty 1).ex

/-- **Arity preservation**, first part [Kni26, Definition 3.3.3, clause 1]: for every relation
symbol `p` on `n` points and `i < j < n`, `∀ x̄, x_i = x_j → ¬ P_p(x̄)`. -/
noncomputable def arityClause : baseLanguage.{u}.Sentenceω :=
  ciInf fun n : ℕ ↦ ciInf fun p : baseLanguage.{u}.Relations n ↦
    ciInf fun ij : {ij : Fin n × Fin n // ij.1 < ij.2} ↦
      ((equal (Term.var (Sum.inr ij.1.1)) (Term.var (Sum.inr ij.1.2))).imp (atom p id).not).alls

/-- **Arity preservation**, second part [Kni26, Definition 3.3.3, clause 1]: for distinct relation
symbols `p` and `q` on `n` points, `∀ x̄, ¬ (P_p(x̄) ∧ P_q(x̄))`. -/
noncomputable def uniquenessClause : baseLanguage.{u}.Sentenceω :=
  ciInf fun n : ℕ ↦ ciInf fun pq : {pq : baseLanguage.{u}.Relations n × _ // pq.1 ≠ pq.2} ↦
    (atom pq.1.1 id ⊓ atom pq.1.2 id).not.alls

/-- Where the face map along `f` is defined at the stage type of a relation symbol, its value is
legal. -/
theorem isLegal_restrictFace_get (p : baseLanguage.{u}.Relations n) (f : Fin m ↪ Fin n)
    (h : (restrictFace f (type p)).isSome) : ((restrictFace f (type p)).get h).IsLegal :=
  (isLegal_type p).restrictFace f (Option.some_get h).symm

/-- The **face formula** of a relation symbol `p` along `f : Fin m ↪ Fin n`: `P_q(x̄ ∘ f)` when the
face map sends the stage type of `p` to `q`, and `⋀_q ¬ P_q(x̄ ∘ f)` when it is undefined. -/
noncomputable def faceFormula (p : baseLanguage.{u}.Relations n) (f : Fin m ↪ Fin n) :
    baseLanguage.{u}.BoundedFormulaω Empty n :=
  if h : (restrictFace f (type p)).isSome then
    atom (symbol _ (isLegal_restrictFace_get p f h)) f
  else ciInf fun q : baseLanguage.{u}.Relations m ↦ (atom q f).not

/-- **Consistency** [Kni26, Definition 3.3.3, clause 2]: for every relation symbol `p` on `n`
points and every `f : Fin m ↪ Fin n`, `∀ x̄, P_p(x̄) → φ(x̄)` for the face formula `φ` of `p`
along `f`. -/
noncomputable def consistencyClause : baseLanguage.{u}.Sentenceω :=
  ciInf fun n : ℕ ↦ ciInf fun p : baseLanguage.{u}.Relations n ↦
    ciInf fun f : (m : ℕ) × (Fin m ↪ Fin n) ↦ ((atom p id).imp (faceFormula p f.2)).alls

/-- **Covering** [Kni26, Definition 3.3.3, clause 3]: for every `n`,
`∀ x̄, ⋀_{i ≠ j} x_i ≠ x_j → ⋁_k ⋁_p ∃ y₀ … y_{k-1}, P_p(x̄, ȳ)`, with `p` on `n + k` points. -/
noncomputable def coveringClause : baseLanguage.{u}.Sentenceω :=
  ciInf fun n : ℕ ↦ ((distinct n).imp (ciSup fun k : ℕ ↦
    ciSup fun p : baseLanguage.{u}.Relations (n + k) ↦ existsBlock (atom p id))).alls

/-- The **structural sentence**: nonemptiness, arity preservation, consistency, and covering. -/
noncomputable def structuralSentence : baseLanguage.{u}.Sentenceω :=
  nonemptyClause ⊓ arityClause ⊓ uniquenessClause ⊓ consistencyClause ⊓ coveringClause

variable (M) [baseLanguage.{u}.Structure M]

/-- The semantic content of the structural sentence: a type assignment on a nonempty carrier with
exact face coherence and covering by initial segments. -/
structure IsStructural : Prop extends IsTypeAssignment M where
  /-- The carrier is nonempty. -/
  nonempty : Nonempty M
  /-- The faces of a tuple of type `p` have the faces of `p` as types, and no type where the face
  map is undefined. -/
  face ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) : RelMap p xs →
    ∀ ⦃m : ℕ⦄ (f : Fin m ↪ Fin n),
      (∀ q : baseLanguage.{u}.Relations m, restrictFace f (type p) = some (type q) →
        RelMap q (xs ∘ f)) ∧
      (restrictFace f (type p) = none → ∀ q : baseLanguage.{u}.Relations m, ¬ RelMap q (xs ∘ f))
  /-- Every injective tuple is an initial segment of a tuple of some type. -/
  covering ⦃n : ℕ⦄ (xs : Fin n → M) : Function.Injective xs →
    ∃ (k : ℕ) (p : baseLanguage.{u}.Relations (n + k)) (ys : Fin k → M), RelMap p (Fin.append xs ys)

/-- The nonemptiness clause, realized. -/
theorem realize_nonemptyClause : nonemptyClause.Realize M ↔ Nonempty M := by
  simp only [nonemptyClause, Sentenceω.realize_def, realize_ex, realize_top]
  exact ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, trivial⟩⟩

/-- The first arity-preservation clause, realized: relations hold only of injective tuples. -/
theorem realize_arityClause : arityClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      Function.Injective xs := by
  simp only [arityClause, Sentenceω.realize_def, realize_ciInf, realize_alls, realize_imp,
    realize_equal, Term.realize_var, Sum.elim_inr, realize_not, realize_atom, Function.comp_id,
    Subtype.forall, Prod.forall]
  refine forall_congr' fun n ↦ forall_congr' fun p ↦ ⟨fun h xs hp i j hij ↦ ?_,
    fun h i j hlt xs hxs hp ↦ hlt.ne (h xs hp hxs)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h i j hlt xs hij hp
  · exact h j i hlt xs hij.symm hp

/-- The second arity-preservation clause, realized: at most one relation holds of a tuple. -/
theorem realize_uniquenessClause : uniquenessClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p q : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs → RelMap q xs →
      p = q := by
  simp only [uniquenessClause, Sentenceω.realize_def, realize_ciInf, realize_alls, realize_not,
    realize_inf, realize_atom, Function.comp_id, Subtype.forall, Prod.forall, not_and]
  exact forall_congr' fun n ↦ ⟨fun h p q xs hp hq ↦ by_contra fun hpq ↦ h p q hpq xs hp hq,
    fun h p q hpq xs hp hq ↦ hpq (h p q xs hp hq)⟩

variable {M} in
/-- The face formula, realized: the faces of the tuple have the faces of `p` as types, and no type
where the face map is undefined. -/
theorem realize_faceFormula {v : Empty → M} {xs : Fin n → M} (p : baseLanguage.{u}.Relations n)
    (f : Fin m ↪ Fin n) : (faceFormula p f).Realize v xs ↔
      (∀ q : baseLanguage.{u}.Relations m, restrictFace f (type p) = some (type q) →
        RelMap q (xs ∘ f)) ∧
      (restrictFace f (type p) = none →
        ∀ q : baseLanguage.{u}.Relations m, ¬ RelMap q (xs ∘ f)) := by
  unfold faceFormula
  split_ifs with h
  · have hget := Option.some_get h
    rw [realize_atom]
    refine ⟨fun hq ↦ ⟨fun q hq' ↦ ?_, fun hn ↦ absurd hn (Option.isSome_iff_ne_none.mp h)⟩,
      fun hq ↦ hq.1 _ hget.symm⟩
    obtain rfl : symbol _ (isLegal_restrictFace_get p f h) = q :=
      type_injective (Option.some_injective _ (hget.trans hq'))
    exact hq
  · have hn : restrictFace f (type p) = none := Option.not_isSome_iff_eq_none.mp h
    simp only [realize_ciInf, realize_not, realize_atom, hn, reduceCtorEq, false_imp_iff,
      implies_true, forall_const, true_and]

/-- The consistency clause, realized. -/
theorem realize_consistencyClause : consistencyClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ ⦃m : ℕ⦄ (f : Fin m ↪ Fin n),
        (∀ q : baseLanguage.{u}.Relations m, restrictFace f (type p) = some (type q) →
          RelMap q (xs ∘ f)) ∧
        (restrictFace f (type p) = none → ∀ q : baseLanguage.{u}.Relations m,
          ¬ RelMap q (xs ∘ f)) := by
  simp only [consistencyClause, Sentenceω.realize_def, realize_ciInf, realize_alls, realize_imp,
    realize_atom, Function.comp_id, realize_faceFormula, Sigma.forall]
  exact forall_congr' fun n ↦ forall_congr' fun p ↦
    ⟨fun h xs hp m f ↦ h m f xs hp, fun h m f xs hp ↦ h xs hp f⟩

/-- The covering clause, realized: every injective tuple is an initial segment of a tuple on
which a relation holds. -/
theorem realize_coveringClause : coveringClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (xs : Fin n → M), Function.Injective xs →
      ∃ (k : ℕ) (p : baseLanguage.{u}.Relations (n + k)) (ys : Fin k → M),
        RelMap p (Fin.append xs ys) := by
  simp only [coveringClause, Sentenceω.realize_def, realize_ciInf, realize_alls, realize_imp,
    realize_distinct, realize_ciSup, realize_existsBlock, realize_atom, Function.comp_id]

/-- **Realization of the structural sentence**: it holds in `M` exactly when `M` is a type
assignment on a nonempty carrier with exact face coherence and covering. -/
theorem realize_structuralSentence_iff : structuralSentence.Realize M ↔ IsStructural M := by
  have h : structuralSentence.Realize M ↔ nonemptyClause.Realize M ∧ arityClause.Realize M ∧
      uniquenessClause.Realize M ∧ consistencyClause.Realize M ∧ coveringClause.Realize M := by
    simp only [structuralSentence, Sentenceω.realize_def, realize_inf, and_assoc]
  rw [h, realize_nonemptyClause, realize_arityClause, realize_uniquenessClause,
    realize_consistencyClause, realize_coveringClause]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨⟨h₂, h₃⟩, h₁, h₄, h₅⟩,
    fun h ↦ ⟨h.nonempty, h.injective, h.unique, h.face, h.covering⟩⟩

end Structural

/-! ### The extension clauses -/

section Extension

variable [baseLanguage.{u}.Structure M]

/-- Some point extends the tuple `xs` to a tuple on which `P_q` holds for a relation symbol `q`
whose stage type is in `U`. -/
def RealizesOver (xs : Fin n → M) (U : Set (StageType.{u} ω (n + 1))) : Prop :=
  ∃ (y : M) (q : baseLanguage.{u}.Relations (n + 1)), type q ∈ U ∧ RelMap q (Fin.snoc xs y)

/-- The shape of the **extension clauses** [Kni26, Definition 3.3.3, clause 4]: for a countable
parameter type `P n p` for each relation symbol `p` on `n` points and families `U n p a` of stage
types on `n + 1` points, `∀ x̄, P_p(x̄) → ⋀_{a : P n p} ∃ y, P_{U n p a}(x̄, y)`. -/
noncomputable def extensionClause (P : ∀ n : ℕ, baseLanguage.{u}.Relations n → Type w)
    [∀ n p, Countable (P n p)]
    (U : ∀ (n : ℕ) (p : baseLanguage.{u}.Relations n), P n p → Set (StageType.{u} ω (n + 1))) :
    baseLanguage.{u}.Sentenceω :=
  ciInf fun n : ℕ ↦ ciInf fun p : baseLanguage.{u}.Relations n ↦
    ((atom p id).imp (ciInf fun a : P n p ↦ (atomOfSet {q | type q ∈ U n p a} id).ex)).alls

variable (M) in
/-- An extension clause, realized: over every tuple of a type `p`, for every parameter, some point
extends the tuple to one with a type in the family. -/
theorem realize_extensionClause (P : ∀ n : ℕ, baseLanguage.{u}.Relations n → Type w)
    [∀ n p, Countable (P n p)]
    (U : ∀ (n : ℕ) (p : baseLanguage.{u}.Relations n), P n p → Set (StageType.{u} ω (n + 1))) :
    (extensionClause P U).Realize M ↔
      ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
        ∀ a : P n p, RealizesOver xs (U n p a) := by
  simp only [extensionClause, Sentenceω.realize_def, realize_ciInf, realize_alls, realize_imp,
    realize_atom, Function.comp_id, realize_ex, realize_atomOfSet, Set.mem_ofPred_eq, RealizesOver]

/-- The parameters of **generalized saturation** over a relation symbol `p` on `n` points: the
schemes on `n + 1` points whose saturation family has a member among the cofaces of the stage type
of `p`. -/
def SaturationIndex (p : baseLanguage.{u}.Relations n) : Type (u + 1) :=
  {S : Scheme.{u} (n + 1) // ((type p).cofaces ∩ saturationFamily S).Nonempty}

/-- The labelling of the cells of a scheme with the **bottom pattern** `π`: bottom where `π`
holds, and the formal top elsewhere. -/
def patternLabel {k : ℕ} (π : Fin k → Bool) (j : Fin k) : Label.{u} :=
  if π j then ⊥ else ⊤

/-- The labelling of a pattern is bottom exactly where the pattern holds. -/
@[simp] theorem patternLabel_eq_bot_iff {k : ℕ} (π : Fin k → Bool) (j : Fin k) :
    patternLabel.{u} π j = ⊥ ↔ π j = true := by
  unfold patternLabel
  split_ifs with h <;> simp [h]

/-- The parameters of the **bottom pattern** over a relation symbol `p` on `n` points: the schemes
on `n + 1` points with a bottom pattern on their cells whose bottom-pattern family has a member
among the cofaces of the stage type of `p`. -/
def BottomPatternIndex (p : baseLanguage.{u}.Relations n) : Type (u + 1) :=
  {Sπ : (S : Scheme.{u} (n + 1)) × (Fin S.card → Bool) //
    ((type p).cofaces ∩ bottomPatternFamily Sπ.1 (patternLabel Sπ.2)).Nonempty}

/-- The schemes of the cofaces of a stage type are schemes of relation symbols. -/
theorem mem_range_toScheme_of_mem_cofaces {p : StageType.{u} ω n}
    {q : StageType.{u} ω (n + 1)} (hq : q ∈ p.cofaces) :
    q.toScheme ∈ Set.range fun q' : baseLanguage.{u}.Relations (n + 1) ↦ (type q').toScheme :=
  ⟨symbol q hq.1, rfl⟩

/-- The parameters of generalized saturation are countably many: their schemes are schemes of
relation symbols. -/
instance (p : baseLanguage.{u}.Relations n) : Countable (SaturationIndex p) :=
  Set.Countable.to_subtype (s := {S | ((type p).cofaces ∩ saturationFamily S).Nonempty}) <|
    (Set.countable_range _).mono fun _ ⟨_, hq, hS⟩ ↦ hS ▸ mem_range_toScheme_of_mem_cofaces hq

/-- The parameters of the bottom pattern are countably many: their schemes are schemes of
relation symbols, each with finitely many patterns. -/
instance (p : baseLanguage.{u}.Relations n) : Countable (BottomPatternIndex p) := by
  let T := Set.range fun q : baseLanguage.{u}.Relations (n + 1) ↦ (type q).toScheme
  have : Countable T := (Set.countable_range _).to_subtype
  let F : BottomPatternIndex p → Σ S : T, (Fin S.1.card → Bool) := fun x ↦
    ⟨⟨x.1.1, x.2.elim fun _ ⟨hq, hS, _⟩ ↦ hS ▸ mem_range_toScheme_of_mem_cofaces hq⟩, x.1.2⟩
  refine Function.Injective.countable (f := F) ?_
  intro x y h
  obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.mp h
  have hS : x.1.1 = y.1.1 := congrArg Subtype.val h
  obtain ⟨⟨S, π⟩, hx⟩ := x
  obtain ⟨⟨S', π'⟩, hy⟩ := y
  obtain rfl : S = S' := hS
  obtain rfl := eq_of_heq h'
  rfl

/-- **Generalized saturation** [Kni26, Definition 3.3.3, clause 4, with Definition 3.2.1,
clause 4(a)i]: over a tuple of type `p`, a point realizing the saturation family of every scheme
`S` whose instance has a member among the cofaces of `p`. -/
noncomputable def saturationClause : baseLanguage.{u}.Sentenceω :=
  extensionClause (fun _ p ↦ SaturationIndex p) fun _ _ S ↦ saturationFamily S.1

/-- The **bottom pattern** [Kni26, Definition 3.3.3, clause 4, with Definition 3.2.1,
clause 4(a)ii]: over a tuple of type `p`, a point realizing the bottom-pattern family of every
scheme and pattern whose instance has a member among the cofaces of `p`. -/
noncomputable def bottomPatternClause : baseLanguage.{u}.Sentenceω :=
  extensionClause (fun _ p ↦ BottomPatternIndex p) fun _ _ Sπ ↦
    bottomPatternFamily Sπ.1.1 (patternLabel Sπ.1.2)

/-- **Uniformity** [Kni26, Definition 3.3.3, clause 4, with Definition 3.2.1, clause 4(b)]: over
every tuple of a type, a point realizing the uniformity family of every `γ < ω` that is zero or a
limit. -/
noncomputable def uniformityClause : baseLanguage.{u}.Sentenceω :=
  extensionClause (fun _ _ ↦ {γ : Set.Iio (ω : Ordinal.{u}) // Order.IsSuccPrelimit γ.1})
    fun _ _ γ ↦ uniformityFamily γ.1.1

/-- **High-arity dominance** [Kni26, Definition 3.3.3, clause 4, with Definition 3.2.1,
clause 4(c)]: over every tuple of a type, a point realizing the dominance family of every
`γ < ω`. -/
noncomputable def dominanceClause : baseLanguage.{u}.Sentenceω :=
  extensionClause (fun _ _ ↦ Set.Iio (ω : Ordinal.{u})) fun _ _ γ ↦ dominanceFamily γ.1

/-- The **four-family sentence** [Kni26, Definition 3.3.3]: the structural sentence and the four
extension clauses. -/
noncomputable def fourFamilySentence : baseLanguage.{u}.Sentenceω :=
  structuralSentence ⊓ saturationClause ⊓ bottomPatternClause ⊓ uniformityClause ⊓ dominanceClause

variable (M)

/-- The generalized-saturation clause, realized, for every scheme with a nonempty instance. -/
theorem realize_saturationClause : saturationClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ S : Scheme.{u} (n + 1), ((type p).cofaces ∩ saturationFamily S).Nonempty →
        RealizesOver xs (saturationFamily S) := by
  rw [saturationClause, realize_extensionClause]
  exact ⟨fun h _ p xs hp S hS ↦ h p xs hp ⟨S, hS⟩, fun h _ p xs hp S ↦ h p xs hp S.1 S.2⟩

/-- The bottom-pattern clause, realized, for every labelling of the cells of every scheme. -/
theorem realize_bottomPatternClause : bottomPatternClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ (S : Scheme.{u} (n + 1)) (ρ : Fin S.card → Label.{u}),
        ((type p).cofaces ∩ bottomPatternFamily S ρ).Nonempty →
          RealizesOver xs (bottomPatternFamily S ρ) := by
  rw [bottomPatternClause, realize_extensionClause]
  refine ⟨fun h n p xs hp S ρ hne ↦ ?_, fun h _ p xs hp Sπ ↦ h p xs hp _ _ Sπ.2⟩
  have hfam : (bottomPatternFamily S ρ : Set (StageType.{u} ω (n + 1))) =
      bottomPatternFamily S (patternLabel fun j ↦ decide (ρ j = ⊥)) :=
    bottomPatternFamily_congr fun j ↦ by simp
  rw [hfam] at hne ⊢
  exact h p xs hp ⟨⟨S, _⟩, hne⟩

/-- The uniformity clause, realized, for every `γ < ω` that is zero or a limit. -/
theorem realize_uniformityClause : uniformityClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ γ : Ordinal.{u}, Order.IsSuccPrelimit γ → γ < ω →
        RealizesOver xs (uniformityFamily γ) := by
  rw [uniformityClause, realize_extensionClause]
  exact ⟨fun h _ p xs hp γ hγ hγω ↦ h p xs hp ⟨⟨γ, hγω⟩, hγ⟩,
    fun h _ p xs hp γ ↦ h p xs hp γ.1.1 γ.2 γ.1.2⟩

/-- The high-arity dominance clause, realized, for every `γ < ω`. -/
theorem realize_dominanceClause : dominanceClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ γ : Ordinal.{u}, γ < ω → RealizesOver xs (dominanceFamily γ) := by
  rw [dominanceClause, realize_extensionClause]
  exact ⟨fun h _ p xs hp γ hγω ↦ h p xs hp ⟨γ, hγω⟩, fun h _ p xs hp γ ↦ h p xs hp γ.1 γ.2⟩

/-- The semantic content of the four-family sentence: the structural conditions, and over every
tuple of a type `p` a point realizing each instance of the four families, with the quantifiers of
`Realization.IsModel` at stage `ω`. -/
structure IsFourFamilyModel : Prop extends IsStructural M where
  /-- Generalized saturation, for every instance with a member among the cofaces of `p`. -/
  saturation ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) : RelMap p xs →
    ∀ S : Scheme.{u} (n + 1), ((type p).cofaces ∩ saturationFamily S).Nonempty →
      RealizesOver xs (saturationFamily S)
  /-- The bottom pattern, for every instance with a member among the cofaces of `p`. -/
  bottomPattern ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) : RelMap p xs →
    ∀ (S : Scheme.{u} (n + 1)) (ρ : Fin S.card → Label.{u}),
      ((type p).cofaces ∩ bottomPatternFamily S ρ).Nonempty →
        RealizesOver xs (bottomPatternFamily S ρ)
  /-- Uniformity, for every `γ < ω` that is zero or a limit. -/
  uniformity ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) : RelMap p xs →
    ∀ γ : Ordinal.{u}, Order.IsSuccPrelimit γ → γ < ω → RealizesOver xs (uniformityFamily γ)
  /-- High-arity dominance, for every `γ < ω`. -/
  dominance ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) : RelMap p xs →
    ∀ γ : Ordinal.{u}, γ < ω → RealizesOver xs (dominanceFamily γ)

/-- **Realization of the four-family sentence**: it holds in `M` exactly when `M` satisfies the
structural conditions and the four extension families. -/
theorem realize_fourFamilySentence_iff_isFourFamilyModel :
    fourFamilySentence.Realize M ↔ IsFourFamilyModel M := by
  have h : fourFamilySentence.Realize M ↔ structuralSentence.Realize M ∧
      saturationClause.Realize M ∧ bottomPatternClause.Realize M ∧ uniformityClause.Realize M ∧
        dominanceClause.Realize M := by
    simp only [fourFamilySentence, Sentenceω.realize_def, realize_inf, and_assoc]
  rw [h, realize_structuralSentence_iff, realize_saturationClause, realize_bottomPatternClause,
    realize_uniformityClause, realize_dominanceClause]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun h ↦ ⟨h.toIsStructural, h.saturation, h.bottomPattern, h.uniformity, h.dominance⟩⟩

end Extension

end baseLanguage

end VaughtConjecture

end

-- VaughtConjecture.Language.Satisfaction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Language.Sentence

/-!
# Satisfaction of the four-family sentence and models at stage `ω`

Roadmap, Layer 2 (equivalence of the sentence with modelhood in both directions, round trips,
isomorphism preservation and reflection, no finite models); semantic contract, items 1 and 5
(actual library satisfaction; the absence of finite models identifies the spectra of the models
on `ℕ` and on all countable carriers).

**Satisfaction.**  For a structure `M` of the base language, the extension clauses read on `M`
are those of its realization (`IsTypeAssignment.realizesOver_iff`), and the structural conditions
are a type assignment on a nonempty carrier whose realization is exactly consistent and covering
(`isStructural_iff`).  Hence (`realize_fourFamilySentence_iff`)

  `M ⊨ fourFamilySentence ↔ IsTypeAssignment M ∧ (toRealization M).IsModel`,

and for a realization `R` with legal types, `R.toStructure ⊨ fourFamilySentence ↔ R.IsModel`
(`realize_toStructure_fourFamilySentence_iff`); in particular the structure of a model satisfies
the sentence (`Realization.IsModel.realize_fourFamilySentence`).

**The correspondence** [Kni26, Proposition 3.3.5].  On a fixed carrier `M`, `R ↦ R.toStructure`
is a bijection from the models at stage `ω` on `M` to the structures on `M` satisfying the
four-family sentence, with inverse `toRealization` (`modelEquiv`).  It preserves and reflects
isomorphism: two models are isomorphic exactly when their structures are
(`Realization.IsModel.isIso_iff_nonempty_equiv`), and two structures satisfying the sentence are
isomorphic exactly when their realizations are (`isIso_toRealization_iff_of_realize`).  So the
countable models of the sentence up to isomorphism correspond to the countable models at stage `ω`
up to isomorphism.

**No finite models.**  A model at a positive stage is infinite
(`Realization.IsModel.infinite`): covering gives an occurrence, and the dominance clause at
`γ = 0` extends every occurrence by a new point, and the empty face is closed, so there are
occurrences of every arity (`Realization.IsModel.exists_arity_eq`).  Hence every structure
satisfying the four-family sentence is infinite (`infinite_of_realize_fourFamilySentence`).

## References

The correspondence between the countable models of the sentence `T` and the countable models of
`S^ω` is [Kni26, Proposition 3.3.5], for R. W. Knight, *A counterexample to Vaught's Conjecture
using generalised Stone spaces* (draft, 20 February 2026).
-/

universe u v w

namespace VaughtConjecture

open FirstOrder Language Structure Ordinal StageType baseLanguage

variable {M : Type v} {N : Type w} {n : ℕ}

namespace baseLanguage

/-! ### The clauses on the realization of a structure -/

section Structure

variable [baseLanguage.{u}.Structure M]

/-- The occurrence of the realization of a type assignment given by a tuple on which a relation
holds. -/
noncomputable def IsTypeAssignment.occurrence (h : IsTypeAssignment M)
    (p : baseLanguage.{u}.Relations n) (xs : Fin n → M) (hp : RelMap p xs) :
    (toRealization M).Occurrence :=
  ⟨n, ⟨xs, h.injective p xs hp⟩, type p, (h.toRealization_eval_eq_some_iff _ p).mpr hp⟩

/-- The relation of the type of an occurrence of the realization of a structure holds of its
tuple. -/
theorem relMap_occurrence (x : (toRealization M).Occurrence) :
    RelMap (symbol x.type (hasLegalTypes_toRealization _ _ x.eval_tuple)) ⇑x.tuple := by
  obtain ⟨p, hp, h⟩ := exists_relMap_of_toRealization_eval x.eval_tuple
  rwa [show symbol x.type _ = p from type_injective hp.symm]

/-- **The extension clauses on the realization**: for a type assignment, a point extends a tuple
to a tuple with a type in `U` in the structure exactly when it does in the realization. -/
theorem IsTypeAssignment.realizesOver_iff (h : IsTypeAssignment M) (t : Fin n ↪ M)
    (U : Set (StageType.{u} ω (n + 1))) :
    RealizesOver ⇑t U ↔ (toRealization M).RealizesOver t U := by
  refine ⟨fun ⟨y, q, hq, hrel⟩ ↦ ?_, fun ⟨u, hu, q, hq, he⟩ ↦ ?_⟩
  · let s : Fin (n + 1) ↪ M := ⟨Fin.snoc t y, h.injective q _ hrel⟩
    exact ⟨s, by ext i; simp [s], type q, hq, (h.toRealization_eval_eq_some_iff s q).mpr hrel⟩
  · have hs : Fin.snoc ⇑t (u (Fin.last n)) = ⇑u := by
      rw [← hu]
      exact Fin.snoc_init_self (α := fun _ ↦ M) u
    refine ⟨u (Fin.last n), symbol q (hasLegalTypes_toRealization u q he), hq, ?_⟩
    rw [hs]
    exact (h.toRealization_eval_eq_some_iff u _).mp he

/-- **The structural conditions on the realization**: a structure satisfies the structural
conditions exactly when it is a type assignment on a nonempty carrier whose realization is exactly
consistent and covering. -/
theorem isStructural_iff : IsStructural M ↔ IsTypeAssignment M ∧ Nonempty M ∧
    (toRealization M).IsConsistent ∧ (toRealization M).IsCovering := by
  refine ⟨fun h ↦ ?_, fun ⟨hT, hne, hcons, hcov⟩ ↦ ⟨hT, hne, fun n p xs hp m f ↦ ?_, ?_⟩⟩
  · have hcons : (toRealization M).IsConsistent := by
      intro m k t p f hp
      have hl := hasLegalTypes_toRealization t p hp
      have hP := (h.toRealization_eval_eq_some_iff t (symbol p hl)).mp hp
      have hface := h.face _ _ hP f
      cases hr : restrictFace f p with
      | none =>
        exact (toRealization_eval_eq_none_iff _).mpr fun q ↦ hface.2 hr q
      | some r =>
        exact (h.toRealization_eval_eq_some_iff _ (symbol r (hl.restrictFace f hr))).mpr
          (hface.1 _ hr)
    refine ⟨h.toIsTypeAssignment, h.nonempty, hcons,
      (Realization.isCovering_iff_exists_castAdd hcons).mpr fun n t ↦ ?_⟩
    obtain ⟨k, p, ys, hp⟩ := h.covering t t.injective
    exact ⟨k, ⟨Fin.append t ys, h.injective p _ hp⟩, by ext i; simp,
      (isSome_toRealization_eval_iff _).mpr ⟨p, hp⟩⟩
  · let t : Fin n ↪ M := ⟨xs, hT.injective p xs hp⟩
    have hc := hcons t (type p) f ((hT.toRealization_eval_eq_some_iff t p).mpr hp)
    refine ⟨fun q hq ↦ (hT.toRealization_eval_eq_some_iff (f.trans t) q).mp (hc.trans hq),
      fun hn q ↦ (toRealization_eval_eq_none_iff (f.trans t)).mp (hc.trans hn) q⟩
  · intro n xs hxs
    obtain ⟨k, u, hu, hs⟩ := hcov.exists_castAdd hcons ⟨xs, hxs⟩
    obtain ⟨p, hp⟩ := (isSome_toRealization_eval_iff u).mp hs
    refine ⟨k, p, fun j ↦ u (Fin.natAdd n j), ?_⟩
    convert hp using 1
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]
      exact (DFunLike.congr_fun hu i).symm
    · rw [Fin.append_right]

/-- **The four families on the realization**: a structure satisfies the structural conditions and
the four extension families exactly when it is a type assignment whose realization is a model. -/
theorem isFourFamilyModel_iff :
    IsFourFamilyModel M ↔ IsTypeAssignment M ∧ (toRealization M).IsModel := by
  refine ⟨fun h ↦ ?_, fun ⟨hT, hM⟩ ↦ ?_⟩
  · obtain ⟨hT, hne, hcons, hcov⟩ := isStructural_iff.mp h.toIsStructural
    refine ⟨hT, hne, hasLegalTypes_toRealization, hcons, hcov, fun x S hS ↦ ?_,
      fun x S ρ hS ↦ ?_, fun x γ hγ hγω ↦ ?_, fun x γ hγω ↦ ?_⟩ <;>
      refine (hT.realizesOver_iff x.tuple _).mp ?_
    · exact h.saturation _ _ (relMap_occurrence x) S hS
    · exact h.bottomPattern _ _ (relMap_occurrence x) S ρ hS
    · exact h.uniformity _ _ (relMap_occurrence x) γ hγ hγω
    · exact h.dominance _ _ (relMap_occurrence x) γ hγω
  · refine ⟨isStructural_iff.mpr ⟨hT, hM.nonempty, hM.isConsistent, hM.isCovering⟩,
      fun n p xs hp S hS ↦ ?_, fun n p xs hp S ρ hS ↦ ?_, fun n p xs hp γ hγ hγω ↦ ?_,
      fun n p xs hp γ hγω ↦ ?_⟩ <;>
      refine (hT.realizesOver_iff ⟨xs, hT.injective p xs hp⟩ _).mpr ?_
    · exact hM.saturation (hT.occurrence p xs hp) S hS
    · exact hM.bottomPattern (hT.occurrence p xs hp) S ρ hS
    · exact hM.uniformity (hT.occurrence p xs hp) γ hγ hγω
    · exact hM.dominance (hT.occurrence p xs hp) γ hγω

variable (M)

/-- **Satisfaction of the four-family sentence**: it holds in a structure exactly when the
structure is a type assignment whose realization is a model at stage `ω`. -/
theorem realize_fourFamilySentence_iff :
    fourFamilySentence.Realize M ↔ IsTypeAssignment M ∧ (toRealization M).IsModel :=
  (realize_fourFamilySentence_iff_isFourFamilyModel M).trans isFourFamilyModel_iff

/-- **Satisfaction of the structural sentence**: it holds in a structure exactly when the
structure is a type assignment on a nonempty carrier whose realization is exactly consistent and
covering. -/
theorem realize_structuralSentence_iff_toRealization :
    structuralSentence.Realize M ↔ IsTypeAssignment M ∧ Nonempty M ∧
      (toRealization M).IsConsistent ∧ (toRealization M).IsCovering :=
  (realize_structuralSentence_iff M).trans isStructural_iff

variable {M}

/-- For a type assignment, the four-family sentence holds exactly when its realization is a
model at stage `ω`. -/
theorem IsTypeAssignment.realize_fourFamilySentence_iff (h : IsTypeAssignment M) :
    fourFamilySentence.Realize M ↔ (toRealization M).IsModel :=
  (baseLanguage.realize_fourFamilySentence_iff M).trans (and_iff_right h)

/-- A structure satisfying the four-family sentence is a type assignment. -/
theorem isTypeAssignment_of_realize_fourFamilySentence (h : fourFamilySentence.Realize M) :
    IsTypeAssignment M :=
  ((baseLanguage.realize_fourFamilySentence_iff M).mp h).1

/-- **Structures satisfying the four-family sentence are models** [Kni26, Proposition 3.3.5]: the
realization of a structure satisfying the sentence is a model at stage `ω`. -/
theorem isModel_toRealization_of_realize_fourFamilySentence (h : fourFamilySentence.Realize M) :
    (toRealization M).IsModel :=
  ((baseLanguage.realize_fourFamilySentence_iff M).mp h).2

end Structure

/-! ### The clauses on the structure of a realization -/

section Realization

variable {R : Realization.{u, v} ω M}

/-- For a realization with legal types, its structure satisfies the structural sentence exactly
when its carrier is nonempty and it is exactly consistent and covering. -/
theorem realize_toStructure_structuralSentence_iff (hR : R.HasLegalTypes) :
    @Sentenceω.Realize _ structuralSentence M R.toStructure ↔
      Nonempty M ∧ R.IsConsistent ∧ R.IsCovering := by
  rw [@realize_structuralSentence_iff_toRealization M R.toStructure, toRealization_toStructure hR]
  exact and_iff_right (isTypeAssignment_toStructure R)

/-- **Satisfaction by the structure of a realization**: for a realization with legal types, its
structure satisfies the four-family sentence exactly when it is a model at stage `ω`. -/
theorem realize_toStructure_fourFamilySentence_iff (hR : R.HasLegalTypes) :
    @Sentenceω.Realize _ fourFamilySentence M R.toStructure ↔ R.IsModel := by
  rw [@baseLanguage.realize_fourFamilySentence_iff M R.toStructure, toRealization_toStructure hR]
  exact and_iff_right (isTypeAssignment_toStructure R)

/-- **The structure of a model satisfies the four-family sentence** [Kni26, Proposition 3.3.5]. -/
theorem _root_.VaughtConjecture.Realization.IsModel.realize_fourFamilySentence (hR : R.IsModel) :
    @Sentenceω.Realize _ fourFamilySentence M R.toStructure :=
  (realize_toStructure_fourFamilySentence_iff hR.hasLegalTypes).mpr hR

end Realization

/-! ### The correspondence -/

/-- **The structures satisfying the four-family sentence are the structures of models**: a
structure satisfies the sentence exactly when it is the structure of a model at stage `ω` on the
same carrier. -/
theorem realize_fourFamilySentence_iff_exists [baseLanguage.{u}.Structure M] :
    fourFamilySentence.Realize M ↔
      ∃ R : Realization.{u, v} ω M, R.IsModel ∧ R.toStructure = ‹_› := by
  refine ⟨fun h ↦ ⟨_, isModel_toRealization_of_realize_fourFamilySentence h,
    toStructure_toRealization (isTypeAssignment_of_realize_fourFamilySentence h)⟩, ?_⟩
  rintro ⟨R, hR, rfl⟩
  exact hR.realize_fourFamilySentence

variable (M) in
/-- **The correspondence of [Kni26, Proposition 3.3.5] on a fixed carrier**: the models at stage
`ω` on `M` correspond one-to-one to the structures of the base language on `M` satisfying the
four-family sentence, by the structure of a model and the realization of a structure. -/
noncomputable def modelEquiv : {R : Realization.{u, v} ω M // R.IsModel} ≃
    {s : baseLanguage.{u}.Structure M // @Sentenceω.Realize _ fourFamilySentence M s} where
  toFun R := ⟨R.1.toStructure, R.2.realize_fourFamilySentence⟩
  invFun s := ⟨@toRealization M s.1,
    @isModel_toRealization_of_realize_fourFamilySentence M s.1 s.2⟩
  left_inv R := Subtype.ext (toRealization_toStructure R.2.hasLegalTypes)
  right_inv s := Subtype.ext
    (@toStructure_toRealization M s.1 (@isTypeAssignment_of_realize_fourFamilySentence M s.1 s.2))

/-- The structure corresponding to a model is its structure. -/
@[simp] theorem modelEquiv_apply_coe (R : {R : Realization.{u, v} ω M // R.IsModel}) :
    (modelEquiv M R).1 = R.1.toStructure :=
  rfl

/-- The model corresponding to a structure satisfying the sentence is its realization. -/
@[simp] theorem modelEquiv_symm_apply_coe
    (s : {s : baseLanguage.{u}.Structure M // @Sentenceω.Realize _ fourFamilySentence M s}) :
    ((modelEquiv M).symm s).1 = @toRealization M s.1 :=
  rfl

/-- **Isomorphism of models is isomorphism of their structures** [Kni26, Proposition 3.3.5]. -/
theorem _root_.VaughtConjecture.Realization.IsModel.isIso_iff_nonempty_equiv
    {R : Realization.{u, v} ω M} {S : Realization.{u, w} ω N} (hR : R.IsModel) (hS : S.IsModel) :
    R.IsIso S ↔ Nonempty (@Language.Equiv baseLanguage.{u} M N R.toStructure S.toStructure) :=
  Realization.isIso_iff_nonempty_equiv hR.hasLegalTypes hS.hasLegalTypes

/-- **Isomorphism of structures satisfying the sentence is isomorphism of their models**
[Kni26, Proposition 3.3.5]. -/
theorem isIso_toRealization_iff_of_realize [baseLanguage.{u}.Structure M]
    [baseLanguage.{u}.Structure N] (hM : fourFamilySentence.Realize M)
    (hN : fourFamilySentence.Realize N) :
    (toRealization M).IsIso (toRealization N) ↔ Nonempty (M ≃[baseLanguage.{u}] N) :=
  isIso_toRealization_iff (isTypeAssignment_of_realize_fourFamilySentence hM)
    (isTypeAssignment_of_realize_fourFamilySentence hN)

/-! ### No finite models -/

/-- **The four-family sentence has no finite models.** -/
theorem infinite_of_realize_fourFamilySentence [baseLanguage.{u}.Structure M]
    (h : fourFamilySentence.Realize M) : Infinite M :=
  (isModel_toRealization_of_realize_fourFamilySentence h).infinite omega0_pos

/-- No finite structure satisfies the four-family sentence. -/
theorem not_realize_fourFamilySentence_of_finite [baseLanguage.{u}.Structure M] [Finite M] :
    ¬ fourFamilySentence.Realize M :=
  fun h ↦ not_finite_iff_infinite.mpr (infinite_of_realize_fourFamilySentence h) ‹_›

end baseLanguage

end VaughtConjecture

end

-- VaughtConjecture.Language.Density
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Language.Satisfaction

/-!
# The density sentence

Roadmap, Layer 2 (the density sentence: the structural clauses and the one-point capped-extension
clause, the preferred presentation of the sentence of the main theorem; its equivalence with the
four-family sentence) and Layer 3 (the receiving clause over a root at a permitted cutoff; the
statement of the cap-to-model theorem, as a hypothesis only); semantic contract, items 3 and 5.

**Receiving.**  The receiving family `StageType.receivingFamily d c` is defined in
`VaughtConjecture.Realization.Families`, and the finite-cut receiving property
`Realization.HasFiniteCutReceiving` in `VaughtConjecture.Realization.Model`.  In the property the
quantifiers are in the order root (an occurrence, the empty root included), donor (a coface of its
type), cutoff, point: different cutoffs may be served by different points.  Receiving at a cutoff
does not separate a large proper label from the formal top.

**The density sentence.**  The receiving clause (`receivingClause`) is an extension clause whose
parameters over a relation symbol `p` are a coface `d` of the stage type of `p` and a permitted
cutoff `c` at stage `ω`, a natural number (`ReceivingIndex`), with family the receiving family of
`d` at `c`.  The **density sentence** (`densitySentence`) is the conjunction of the structural
sentence and the receiving clause.  It holds in a structure exactly when the structure is a type
assignment on a nonempty carrier whose realization is exactly consistent and covering and has the
finite-cut receiving property (`realize_densitySentence_iff`), and it holds in the structure of a
realization with legal types exactly when the realization has a nonempty carrier, is exactly
consistent and covering, and has the finite-cut receiving property
(`realize_toStructure_densitySentence_iff`).

**Fidelity, conditionally.**  The equivalence of the density sentence with the four-family
sentence (the fidelity theorem, checkpoint 4 of the roadmap), and the absence of finite models of
the density sentence, rest on two theorems about realizations that are not proved here.  They
appear as explicit hypotheses, stated for the realizations at stage `ω` on the carrier at hand:

* **finite-cut receiving** (row 1 of the table of extension statements of Layer 3 of the roadmap):
  every model has the finite-cut receiving property;
* **the cap-to-model theorem** (Layer 3): a realization with legal types on a nonempty carrier that
  is exactly consistent, covering, and has the finite-cut receiving property is a model.

The theorems of the section `Fidelity` derive their conclusions from these hypotheses, and are
named by them:
from the four-family sentence to the density sentence given finite-cut receiving
(`realize_densitySentence_of_realize_fourFamilySentence_of_hasFiniteCutReceiving`); from the
density sentence to the four-family sentence given the cap-to-model theorem
(`realize_fourFamilySentence_of_realize_densitySentence_of_capToModel`); the equivalence given
both (`realize_densitySentence_iff_fourFamilySentence_of_hasFiniteCutReceiving_of_capToModel`);
and no finite models of the density sentence given the cap-to-model theorem
(`infinite_of_realize_densitySentence_of_capToModel`).  They do **not** prove the fidelity theorem
or the absence of finite models for the density sentence: the former needs both row 1 and the
cap-to-model theorem, and the latter the cap-to-model theorem, all of Layer 3.

## References

The density sentence is not in the source; it is a second presentation of the models of
[Kni26, Definition 3.2.1] at stage `ω`, whose four-family presentation is the sentence `T` of
[Kni26, Definition 3.3.3], for R. W. Knight, *A counterexample to Vaught's Conjecture using
generalised Stone spaces* (draft, 20 February 2026).
-/

universe u v w

namespace VaughtConjecture

open FirstOrder Language Structure Ordinal Label StageType baseLanguage

variable {α : Ordinal.{u}} {M : Type v} {N : Type w} {n : ℕ}

namespace baseLanguage

/-! ### The density sentence -/

/-- The parameters of the receiving clause over a relation symbol `p`: a coface of the stage type
of `p` (the donor) and a permitted cutoff. -/
def ReceivingIndex (p : baseLanguage.{u}.Relations n) : Type (u + 1) :=
  {d : StageType.{u} ω (n + 1) // d ∈ (type p).cofaces} ×
    {c : Label.{u} // IsPermittedCutoff (ω : Ordinal.{u}) c}

/-- The parameters of the receiving clause are countably many. -/
instance (p : baseLanguage.{u}.Relations n) : Countable (ReceivingIndex p) :=
  have := StageType.countable_of_lt_omega_one (α := (ω : Ordinal.{u})) omega0_lt_omega_one (n + 1)
  inferInstanceAs (Countable (_ × _))

/-- The **receiving clause**: over a tuple of type `p`, for every coface `d` of `p` and every
permitted cutoff `c`, a point realizing the receiving family of `d` at `c`. -/
noncomputable def receivingClause : baseLanguage.{u}.Sentenceω :=
  extensionClause (fun _ p ↦ ReceivingIndex p) fun _ _ a ↦ receivingFamily a.1.1 a.2.1

/-- The **density sentence**: the structural sentence and the receiving clause. -/
noncomputable def densitySentence : baseLanguage.{u}.Sentenceω :=
  structuralSentence ⊓ receivingClause

section Structure

variable (M) [baseLanguage.{u}.Structure M]

/-- The receiving clause, realized: root, donor, cutoff, then a point. -/
theorem realize_receivingClause : receivingClause.Realize M ↔
    ∀ ⦃n : ℕ⦄ (p : baseLanguage.{u}.Relations n) (xs : Fin n → M), RelMap p xs →
      ∀ d ∈ (type p).cofaces, ∀ c : Label.{u}, IsPermittedCutoff ω c →
        RealizesOver xs (receivingFamily d c) := by
  rw [receivingClause, realize_extensionClause]
  exact ⟨fun h _ p xs hp d hd c hc ↦ h p xs hp (⟨d, hd⟩, ⟨c, hc⟩),
    fun h _ p xs hp a ↦ h p xs hp a.1.1 a.1.2 a.2.1 a.2.2⟩

/-- **Satisfaction of the density sentence**: it holds in a structure exactly when the structure is
a type assignment on a nonempty carrier whose realization is exactly consistent and covering and
has the finite-cut receiving property. -/
theorem realize_densitySentence_iff : densitySentence.Realize M ↔ IsTypeAssignment M ∧
    Nonempty M ∧ (toRealization M).IsConsistent ∧ (toRealization M).IsCovering ∧
      (toRealization M).HasFiniteCutReceiving := by
  have h : densitySentence.Realize M ↔
      structuralSentence.Realize M ∧ receivingClause.Realize M := by
    simp only [densitySentence, Sentenceω.realize_def, BoundedFormulaω.realize_inf]
  rw [h, realize_structuralSentence_iff_toRealization, realize_receivingClause]
  refine ⟨fun ⟨⟨hT, hne, hcons, hcov⟩, hr⟩ ↦ ⟨hT, hne, hcons, hcov, fun x d hd c hc ↦ ?_⟩,
    fun ⟨hT, hne, hcons, hcov, hr⟩ ↦ ⟨⟨hT, hne, hcons, hcov⟩, fun n p xs hp d hd c hc ↦ ?_⟩⟩
  · exact (hT.realizesOver_iff x.tuple _).mp (hr _ _ (relMap_occurrence x) d hd c hc)
  · exact (hT.realizesOver_iff ⟨xs, hT.injective p xs hp⟩ _).mpr
      (hr (hT.occurrence p xs hp) d hd c hc)

end Structure

/-- **Satisfaction by the structure of a realization**: for a realization with legal types, its
structure satisfies the density sentence exactly when its carrier is nonempty and it is exactly
consistent, covering, and has the finite-cut receiving property. -/
theorem realize_toStructure_densitySentence_iff {R : Realization.{u, v} ω M}
    (hR : R.HasLegalTypes) : @Sentenceω.Realize _ densitySentence M R.toStructure ↔
      Nonempty M ∧ R.IsConsistent ∧ R.IsCovering ∧ R.HasFiniteCutReceiving := by
  rw [@realize_densitySentence_iff M R.toStructure, toRealization_toStructure hR]
  exact and_iff_right (isTypeAssignment_toStructure R)

/-! ### Fidelity -/

section Fidelity

/-! The theorems of this section derive their conclusions from their hypotheses, finite-cut
receiving for the models (row 1 of Layer 3) and the cap-to-model theorem (Layer 3); they do not
prove the fidelity theorem (checkpoint 4) or the absence of finite models for the density
sentence. -/

variable [baseLanguage.{u}.Structure M]

/-- **From the four-family sentence to the density sentence, given finite-cut receiving**: if
every model at stage `ω` on the carrier has the finite-cut receiving property, a structure
satisfying the four-family sentence satisfies the density sentence.  This is derived from the
hypothesis, which is row 1 of Layer 3; it does not prove the fidelity theorem. -/
theorem realize_densitySentence_of_realize_fourFamilySentence_of_hasFiniteCutReceiving
    (hreceiving : ∀ R : Realization.{u, v} ω M, R.IsModel → R.HasFiniteCutReceiving)
    (h : fourFamilySentence.Realize M) : densitySentence.Realize M := by
  obtain ⟨hT, hM⟩ := (baseLanguage.realize_fourFamilySentence_iff M).mp h
  exact (realize_densitySentence_iff M).mpr
    ⟨hT, hM.nonempty, hM.isConsistent, hM.isCovering, hreceiving _ hM⟩

/-- **From the density sentence to the four-family sentence, given the cap-to-model theorem**
for the realizations at stage `ω` on the carrier.  This is derived from the hypothesis, which is
the cap-to-model theorem of Layer 3; it does not prove the fidelity theorem. -/
theorem realize_fourFamilySentence_of_realize_densitySentence_of_capToModel
    (hcap : ∀ R : Realization.{u, v} ω M, Nonempty M → R.HasLegalTypes → R.IsConsistent →
      R.IsCovering → R.HasFiniteCutReceiving → R.IsModel)
    (h : densitySentence.Realize M) : fourFamilySentence.Realize M := by
  obtain ⟨hT, hne, hcons, hcov, hr⟩ := (realize_densitySentence_iff M).mp h
  exact (baseLanguage.realize_fourFamilySentence_iff M).mpr
    ⟨hT, hcap _ hne hasLegalTypes_toRealization hcons hcov hr⟩

/-- **The density sentence and the four-family sentence, given finite-cut receiving and the
cap-to-model theorem**: under both hypotheses, for the models and the realizations at stage `ω` on
the carrier, the two sentences hold in the same structures.  This is derived from the hypotheses,
row 1 and the cap-to-model theorem of Layer 3; it does not prove the fidelity theorem
(checkpoint 4). -/
theorem realize_densitySentence_iff_fourFamilySentence_of_hasFiniteCutReceiving_of_capToModel
    (hreceiving : ∀ R : Realization.{u, v} ω M, R.IsModel → R.HasFiniteCutReceiving)
    (hcap : ∀ R : Realization.{u, v} ω M, Nonempty M → R.HasLegalTypes → R.IsConsistent →
      R.IsCovering → R.HasFiniteCutReceiving → R.IsModel) :
    densitySentence.Realize M ↔ fourFamilySentence.Realize M :=
  ⟨realize_fourFamilySentence_of_realize_densitySentence_of_capToModel hcap,
    realize_densitySentence_of_realize_fourFamilySentence_of_hasFiniteCutReceiving hreceiving⟩

/-- **No finite models of the density sentence, given the cap-to-model theorem** for the
realizations at stage `ω` on the carrier: a structure satisfying the density sentence is infinite.
This is derived from the hypothesis, the cap-to-model theorem of Layer 3; it does not prove the
absence of finite models for the density sentence. -/
theorem infinite_of_realize_densitySentence_of_capToModel
    (hcap : ∀ R : Realization.{u, v} ω M, Nonempty M → R.HasLegalTypes → R.IsConsistent →
      R.IsCovering → R.HasFiniteCutReceiving → R.IsModel)
    (h : densitySentence.Realize M) : Infinite M :=
  infinite_of_realize_fourFamilySentence
    (realize_fourFamilySentence_of_realize_densitySentence_of_capToModel hcap h)

end Fidelity

end baseLanguage

end VaughtConjecture

end
