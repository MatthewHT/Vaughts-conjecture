-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gc07a484e1bf61
import AFKBatch.Gf4ea621f161c7
import Mathlib.Data.Finset.Powerset
import VaughtConjecture.Geometry.Plan
import Mathlib.Data.Fintype.Sort
import Mathlib.SetTheory.Cardinal.Finite
import AFKBatch.Gd535b871c3fd8
import AFKBatch.G3b71da7504669


-- VaughtConjecture.Extension.Apex
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CodedSection
-- import VaughtConjecture.Extension.CoatomScheme
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Stage.Legal

/-!
# Adding the apex: a full cell of full grade above a scheme complete below it

Roadmap, Layer 3 (the coatom extension construction: the apex of [Kni26, Corollary 4.3.22], a
cell of full scope and full grade carrying the largest label); semantic contract, items 3–4.

**Appending a cell of full scope.**  For a scheme `S` on `n` points, a grade `j`, and a labelling
`r` of the cells of `S` and one more cell, `S.appendFullCell j r h` is the scheme with the cells
of `S`, in their order, followed by one cell of scope `univ` and grade `j` whose row is `r`; the
hypothesis `h` says that no cell of `S` lies above `(univ, j)`, so the new cell lies below no old
cell and the old rows are kept.  The old cells form a lower embedding along `Fin.castSucc`
(`Scheme.isLowerEmbedding_castSucc`), along which the rows pull back to those of `S`
(`Scheme.comap_rows_castSucc`); below a pair not above `(univ, j)` lawfulness is lawfulness in `S`
(`Scheme.isLawfulBelow_appendFullCell_iff`), and a labelling is lawful when it is lawful on the old
cells and its locality at the new cell holds (`Scheme.isLawful_appendFullCell`).

**Restrictions along proper faces** (`StageType.restrictFace_eq_of_strictMono`): a strictly
monotone lower embedding of the cells of `s` into those of `t`, keeping scopes, rows, and labels,
whose image contains every cell of `t` visible through `f`, identifies the faces of `s` and `t`
along `f`, including definedness.  This is the uniqueness of the enumeration of the cells visible
through `f` (`Scheme.cellMap_eq_of_strictMono`), in the form
`Scheme.cellMap_eq_of_strictMono_of_mem_range`.

**Legality below the full grade** (`Scheme.IsLegalBelowFullGrade`).  A scheme on `n` points is
legal below the full grade when it is well formed, its rows are coded, consistent, and bountiful,
every cell has grade below `n`, and every graded face of grade below `n` is the graded index of a
cell: every law of a legal scheme, with completeness only below the full grade.  This one predicate
is the hypothesis for adding the apex and the legality field of a completion below the full grade
(`VaughtConjecture.Extension.CompletionBelowFullGrade`).

**Adding the apex** (`StageType.addApex`).  Let `t` be a stage type on `n` points, `0 < n`, whose
scheme is legal below the full grade.  Append one cell of full scope and full grade `n`, labelled
with the formal top.  The hypothesis `0 < n` makes `(univ, n)` a graded face (grades are positive),
so that the new cell has a graded face as its graded index.  Its row is the coded copy of the
labels of `t`, their image under a block coding (`CellScheme.Rows.IsLawful.exists_blockEncode`),
with the code of the formal top at the new cell: it is coded and lawful, and the block decoding
transforms it back to the labels.  The result is legal (`StageType.isLegal_addApex`):

* consistency: the old rows are those of `t`, and the new row is lawful;
* bountifulness: below the full grade the lifts are those of `t`, and a lift to a pair of full
  grade `n` starts at the full face itself, where it is trivial
  (`CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst`);
* completeness: the only graded face of grade `n` is `(univ, n)`, the graded index of the new
  cell.

The new cell is the apex: its graded index is `(univ, n)` and its label `⊤` is the largest
(`StageType.exists_apex_addApex`); it is the only cell of full grade
(`StageType.eq_of_grade_addApex`), and the faces along embeddings onto proper subsets are those of
`t` (`StageType.restrictFace_addApex`).  Adding the apex uses no hypothesis on the stage: the apex
label `⊤` occurs at every stage.  (The stage enters before it: the completion
(`CompletionBelowFullGrade.completion`) truncates a completion below the full grade of a seed to a
stage that is zero or a limit, reducing its labels to the stage, and then adds the apex; see
`VaughtConjecture.Extension.CompletionBelowFullGrade`.)

A bottom row at the apex would not do: a cell whose row is bottom at itself has bottom label in
every lawful section (`CellScheme.Rows.IsLawful.eq_bot_of_row_self_eq_bot`), which is why the row
of the apex is the coded copy of the labels.

## Placement

`Scheme.appendFullCell` and its laws belong in `VaughtConjecture.Stage.Scheme`, and
`Scheme.mem_range_comp_cellMap_iff`, `Scheme.cellMap_eq_of_strictMono_of_mem_range`, and
`Scheme.comap_eq_of_strictMono` there too, beside `Scheme.cellMap_eq_of_strictMono`;
`StageType.restrictFace_eq_of_strictMono` belongs in `VaughtConjecture.Stage.Basic`, beside
`StageType.restrictFace_trans`; `Scheme.IsLegalBelowFullGrade` belongs in
`VaughtConjecture.Stage.Legal`, beside `Scheme.IsLegal`.  They are stated here so that those files
are unchanged.

## References

The apex is the cell `Ξ` of full scope and full grade with `q(Ξ) = max ran q` of
[Kni26, Corollary 4.3.22]; completeness is [Kni26, Definition 2.5.15] and bountifulness
[Kni26, Definition 2.5.14]; the row of the apex is coded, as in the range normalization of
[Kni26, Lemma 2.5.13].
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### Unique enumerations of visible cells -/

namespace Scheme

variable {n m : ℕ} {S T : Scheme.{u} n} {φ : Fin S.card → Fin T.card} (f : Fin m ↪ Fin n)

/-- The cells of `T` visible through `f` are the images under `φ` of the cells of `S` visible
through `f`, when `φ` keeps scopes and its image contains every cell of `T` visible through `f`. -/
theorem mem_range_comp_cellMap_iff
    (hscope : ∀ d, T.toCellScheme.scope (φ d) = S.toCellScheme.scope d)
    (hvis : ∀ z, (T.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f → z ∈ Set.range φ)
    (z : Fin T.card) : z ∈ Set.range (φ ∘ S.cellMap f) ↔ z ∈ T.visibleCells f := by
  rw [mem_visibleCells]
  constructor
  · rintro ⟨i, rfl⟩
    rw [Function.comp_apply, hscope]
    exact mem_visibleCells.mp (S.cellMap_mem f i)
  · intro hz
    obtain ⟨d, rfl⟩ := hvis z hz
    rw [hscope] at hz
    obtain ⟨i, rfl⟩ : d ∈ Set.range (S.cellMap f) := by
      rw [range_cellMap]
      exact mem_visibleCells.mpr hz
    exact ⟨i, rfl⟩

/-- **Enumerations of visible cells along an embedding of cells.**  If `φ` is strictly monotone,
keeps scopes, and its image contains every cell of `T` visible through `f`, then the cell map of
`T` along `f` is `φ` after the cell map of `S` along `f`. -/
theorem cellMap_eq_of_strictMono_of_mem_range (hmono : StrictMono φ)
    (hscope : ∀ d, T.toCellScheme.scope (φ d) = S.toCellScheme.scope d)
    (hvis : ∀ z, (T.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f → z ∈ Set.range φ)
    {i : Fin (S.comap f).card} {k : Fin (T.comap f).card} (hik : (i : ℕ) = k) :
    T.cellMap f k = φ (S.cellMap f i) :=
  (T.cellMap_eq_of_strictMono f (hmono.comp (S.cellMap f).strictMono)
    (mem_range_comp_cellMap_iff f hscope hvis) hik).symm

/-- **Faces along an embedding of cells.**  If `φ` is a strictly monotone lower embedding of the
cells of `S` into those of `T` keeping scopes and rows, the two schemes have the same ground set
and faces, and the image of `φ` contains every cell of `T` visible through `f`, then the
restrictions of `S` and `T` along `f` are equal. -/
theorem comap_eq_of_strictMono (hmono : StrictMono φ)
    (hφ : S.toCellScheme.IsLowerEmbedding T.toCellScheme φ)
    (hscope : ∀ d, T.toCellScheme.scope (φ d) = S.toCellScheme.scope d)
    (hrows : T.rows.comap hφ = S.rows) (hground : T.toCellScheme.ground = S.toCellScheme.ground)
    (hfaces : T.toCellScheme.faces = S.toCellScheme.faces)
    (hvis : ∀ z, (T.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f → z ∈ Set.range φ) :
    T.comap f = S.comap f := by
  have key {k : Fin (T.comap f).card} {i : Fin (S.comap f).card} (h : (k : ℕ) = i) :
      T.cellMap f k = φ (S.cellMap f i) :=
    cellMap_eq_of_strictMono_of_mem_range f hmono hscope hvis h.symm
  have hcard : (T.comap f).card = (S.comap f).card :=
    T.card_visibleCells_eq_of_strictMono f (hmono.comp (S.cellMap f).strictMono)
      (mem_range_comp_cellMap_iff f hscope hvis)
  refine Scheme.ext hcard ?_ ?_ (fun k i h ↦ ?_) (fun k i h ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
  · rw [comap_ground, comap_ground, hground]
  · ext C
    rw [mem_comap_faces, mem_comap_faces, hfaces]
  · rw [comap_scope, comap_scope, key h, hscope]
  · rw [comap_grade, comap_grade, key h, hφ.grade_eq]
  · rw [comap_row, comap_row]
    have hrow := congrArg (fun R : S.toCellScheme.Rows ↦
      R.row (S.cellMap f s') ⟨S.cellMap f t'.1,
        ((S.isLowerEmbedding_comap f).le_iff t'.1 s').mpr t'.2⟩) hrows
    simp only [CellScheme.Rows.comap_row] at hrow
    rw [← hrow]
    exact T.rows.row_congr (key hs) (key ht)

end Scheme

/-! ### Faces of stage types along an embedding of cells -/

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ} {s t : StageType.{u} α n} {φ : Fin s.card → Fin t.card}

/-- **Faces of stage types along an embedding of cells.**  If `φ` is a strictly monotone lower
embedding of the cells of `s` into those of `t` keeping scopes, rows, and labels, the two types
have the same ground set and faces, and the image of `φ` contains every cell of `t` visible
through `f`, then the faces of `s` and `t` along `f` agree, including definedness. -/
theorem restrictFace_eq_of_strictMono (f : Fin m ↪ Fin n) (hmono : StrictMono φ)
    (hφ : s.toCellScheme.IsLowerEmbedding t.toCellScheme φ)
    (hscope : ∀ d, t.toCellScheme.scope (φ d) = s.toCellScheme.scope d)
    (hrows : t.rows.comap hφ = s.rows) (hground : t.toCellScheme.ground = s.toCellScheme.ground)
    (hfaces : t.toCellScheme.faces = s.toCellScheme.faces)
    (hlabel : ∀ d, t.label (φ d) = s.label d)
    (hvis : ∀ z, (t.toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f → z ∈ Set.range φ) :
    restrictFace f t = restrictFace f s := by
  by_cases hf : univ.map f ∈ s.toCellScheme.faces
  · have hf' : univ.map f ∈ t.toCellScheme.faces := hfaces ▸ hf
    rw [restrictFace_of_mem t f hf', restrictFace_of_mem s f hf]
    refine congrArg some (ext (Scheme.comap_eq_of_strictMono f hmono hφ hscope hrows hground
      hfaces hvis) fun k i h ↦ ?_)
    rw [comap_label, comap_label,
      Scheme.cellMap_eq_of_strictMono_of_mem_range f hmono hscope hvis h.symm, hlabel]
  · rw [restrictFace_of_notMem s f hf, restrictFace_of_notMem t f (hfaces ▸ hf)]

end StageType


/-! ### Appending a cell of full scope -/

namespace Scheme

variable {n : ℕ} (S : Scheme.{u} n) (j : ℕ)

/-- The cell scheme of `S` with one more cell, last, of scope `univ` and grade `j`. -/
def appendFullCellScheme : CellScheme (Fin (S.card + 1)) (Fin n) where
  ground := S.toCellScheme.ground
  faces := S.toCellScheme.faces
  scope := Fin.snoc (α := fun _ ↦ Finset (Fin n)) S.toCellScheme.scope univ
  grade := Fin.snoc (α := fun _ ↦ ℕ) S.toCellScheme.grade j

/-- An old cell keeps its scope. -/
@[simp] theorem appendFullCellScheme_scope_castSucc (d : Fin S.card) :
    (S.appendFullCellScheme j).scope d.castSucc = S.toCellScheme.scope d :=
  Fin.snoc_castSucc (α := fun _ ↦ Finset (Fin n)) ..

/-- The new cell has full scope. -/
@[simp] theorem appendFullCellScheme_scope_last :
    (S.appendFullCellScheme j).scope (Fin.last _) = univ :=
  Fin.snoc_last (α := fun _ ↦ Finset (Fin n)) ..

/-- An old cell keeps its grade. -/
@[simp] theorem appendFullCellScheme_grade_castSucc (d : Fin S.card) :
    (S.appendFullCellScheme j).grade d.castSucc = S.toCellScheme.grade d :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) ..

/-- The new cell has grade `j`. -/
@[simp] theorem appendFullCellScheme_grade_last :
    (S.appendFullCellScheme j).grade (Fin.last _) = j :=
  Fin.snoc_last (α := fun _ ↦ ℕ) ..

/-- An old cell keeps its graded index. -/
@[simp] theorem appendFullCellScheme_gradedIndex_castSucc (d : Fin S.card) :
    (S.appendFullCellScheme j).gradedIndex d.castSucc = S.toCellScheme.gradedIndex d := by
  simp [CellScheme.gradedIndex]

/-- The new cell has graded index `(univ, j)`. -/
@[simp] theorem appendFullCellScheme_gradedIndex_last :
    (S.appendFullCellScheme j).gradedIndex (Fin.last _) = (univ, j) := by
  simp [CellScheme.gradedIndex]

variable {S j}

/-- The graded index of a cell other than the new one, read in `S`. -/
theorem gradedIndex_castPred (d : Fin (S.card + 1)) (hd : d ≠ Fin.last _) :
    S.toCellScheme.gradedIndex (d.castPred hd) = (S.appendFullCellScheme j).gradedIndex d := by
  rw [← appendFullCellScheme_gradedIndex_castSucc, Fin.castSucc_castPred]

/-- If no old cell lies above `(univ, j)`, the new cell lies below no pair that is not above
`(univ, j)`. -/
theorem ne_last_of_mem_below {X : Finset (Fin n) × ℕ} (hX : ¬ ((univ : Finset (Fin n)), j) ≤ X)
    {d : Fin (S.card + 1)} (hd : d ∈ (S.appendFullCellScheme j).below X) : d ≠ Fin.last _ := by
  rintro rfl
  rw [CellScheme.mem_below, appendFullCellScheme_gradedIndex_last] at hd
  exact hX hd

variable (S j) in
/-- **Appending a cell of full scope**: the scheme with the cells of `S`, in their order, followed
by one cell of scope `univ` and grade `j` whose row is `r`.  The hypothesis says that no cell of
`S` lies above `(univ, j)`, so that the old rows, which are those of `S`, see only old cells.

It is an `abbrev`, not a `def`: its number of cells must unfold reducibly to `S.card + 1`, so that
`Fin.castSucc`, `Fin.last`, and `Fin.lastCases` apply to its cells in rewriting and in `simp`
(with a `def`, `Fin (S.appendFullCell j r h).card` and `Fin (S.card + 1)` do not match at reducible
transparency, and the laws below fail to rewrite). -/
abbrev appendFullCell (r : Fin (S.card + 1) → Label.{u})
    (h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n where
  card := S.card + 1
  toCellScheme := S.appendFullCellScheme j
  rows := ⟨fun s t ↦ if hs : s = Fin.last _ then r t.1 else
    S.rows.row (s.castPred hs) ⟨t.1.castPred (ne_last_of_mem_below
      (by rw [← gradedIndex_castPred s hs]; exact h _) t.2),
      by rw [CellScheme.mem_below, gradedIndex_castPred, gradedIndex_castPred]; exact t.2⟩⟩

variable {r : Fin (S.card + 1) → Label.{u}}
  {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d}

/-- The cell scheme after appending a cell. -/
theorem appendFullCell_toCellScheme :
    (S.appendFullCell j r h).toCellScheme = S.appendFullCellScheme j := rfl

/-- The row of the new cell is `r`. -/
theorem appendFullCell_row_last
    (t : (S.appendFullCellScheme j).below ((S.appendFullCellScheme j).gradedIndex (Fin.last _))) :
    (S.appendFullCell j r h).rows.row (Fin.last _) t = r t.1 :=
  dite_eq_left rfl

/-- The row of the new cell is `r`, as a function. -/
theorem appendFullCell_row_last_eq :
    (S.appendFullCell j r h).rows.row (Fin.last _) = fun t ↦ r t.1 :=
  funext appendFullCell_row_last

variable (j r h) in
/-- **The old cells form a lower embedding** along `Fin.castSucc`. -/
theorem isLowerEmbedding_castSucc :
    S.toCellScheme.IsLowerEmbedding (S.appendFullCell j r h).toCellScheme Fin.castSucc where
  injective := Fin.castSucc_injective _
  grade_eq d := appendFullCellScheme_grade_castSucc S j d
  le_iff s t := by
    simp only [appendFullCellScheme_gradedIndex_castSucc]
  mem_range t d hd := by
    have hd' : d ≠ Fin.last _ := ne_last_of_mem_below
      (by rw [appendFullCell_toCellScheme, appendFullCellScheme_gradedIndex_castSucc]; exact h t)
      hd
    exact ⟨d.castPred hd', Fin.castSucc_castPred _ _⟩

/-- **The rows pull back to those of `S`** along the old cells. -/
theorem comap_rows_castSucc :
    (S.appendFullCell j r h).rows.comap (isLowerEmbedding_castSucc j r h) = S.rows := by
  ext s t
  rw [CellScheme.Rows.comap_row]
  refine (dite_eq_right (Fin.castSucc_ne_last s)).trans ?_
  exact S.rows.row_congr (Fin.castPred_castSucc (Fin.castSucc_ne_last _)) (t' := t)
    (Fin.castPred_castSucc (Fin.castSucc_ne_last _))

/-- The old cells below a pair that is not above `(univ, j)` are all its cells. -/
theorem image_castSucc_below {X : Finset (Fin n) × ℕ} (hX : ¬ ((univ : Finset (Fin n)), j) ≤ X) :
    Fin.castSucc '' S.toCellScheme.below X = (S.appendFullCell j r h).toCellScheme.below X := by
  ext d
  constructor
  · rintro ⟨d, hd, rfl⟩
    rwa [appendFullCell_toCellScheme, CellScheme.mem_below,
      appendFullCellScheme_gradedIndex_castSucc]
  · intro hd
    have hd' := ne_last_of_mem_below hX hd
    refine ⟨d.castPred hd', ?_, Fin.castSucc_castPred _ _⟩
    rw [CellScheme.mem_below, gradedIndex_castPred]
    exact hd

/-- **Lawfulness below a pair that is not above `(univ, j)`** is lawfulness in `S`. -/
theorem isLawfulBelow_appendFullCell_iff {X : Finset (Fin n) × ℕ}
    (hX : ¬ ((univ : Finset (Fin n)), j) ≤ X) {v : Fin (S.card + 1) → Label.{u}} :
    (S.appendFullCell j r h).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castSucc d)) := by
  have := CellScheme.Rows.isLawfulBelow_comap_iff (R := (S.appendFullCell j r h).rows)
    (isLowerEmbedding_castSucc j r h) (image_castSucc_below hX) (r := fun d ↦ v d)
  rw [comap_rows_castSucc] at this
  exact this.symm

/-- **Lawful labellings after appending a cell.**  A labelling `v` is lawful when it is lawful on
the old cells, its value at the new cell is self-visible at `j`, the row `r` of the new cell
transforms to `v` capped at that value, and every old cell of grade `j` has a value at most it. -/
theorem isLawful_appendFullCell {v : Fin (S.card + 1) → Label.{u}}
    (hv : S.rows.IsLawful (v ∘ Fin.castSucc)) (hlast : IsSelfVisible j (v (Fin.last _)))
    (hloc : TransformsTo (S.appendFullCellScheme j).grade r fun d ↦ min (v d) (v (Fin.last _)))
    (havail : ∀ d, S.toCellScheme.grade d = j → v d.castSucc ≤ v (Fin.last _)) :
    (S.appendFullCell j r h).rows.IsLawful v where
  orderly d := by
    induction d using Fin.lastCases with
    | last =>
      rw [appendFullCell_toCellScheme, appendFullCellScheme_grade_last]
      exact hlast
    | cast d =>
      rw [appendFullCell_toCellScheme, appendFullCellScheme_grade_castSucc]
      exact hv.orderly d
  locality s := by
    induction s using Fin.lastCases with
    | last =>
      rw [appendFullCell_row_last_eq]
      exact hloc.reindex Subtype.val
    | cast s =>
      have hX : ¬ ((univ : Finset (Fin n)), j) ≤
          (S.appendFullCell j r h).toCellScheme.gradedIndex s.castSucc := by
        rw [appendFullCell_toCellScheme, appendFullCellScheme_gradedIndex_castSucc]
        exact h s
      have hb := (isLawfulBelow_appendFullCell_iff (r := r) (h := h) hX).mpr
        (hv.isLawfulBelow _)
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hb).2.1 _
        (CellScheme.mem_below_gradedIndex _ _)
  availability s t hst hg := by
    induction t using Fin.lastCases with
    | last =>
      refine ⟨Fin.last _, rfl, ?_⟩
      induction s using Fin.lastCases with
      | last => exact le_rfl
      | cast s =>
        refine havail s ?_
        simpa using hg
    | cast t =>
      induction s using Fin.lastCases with
      | last =>
        refine absurd ?_ (h t)
        simp only [appendFullCellScheme_scope_last,
          appendFullCellScheme_scope_castSucc, appendFullCellScheme_grade_last,
          appendFullCellScheme_grade_castSucc] at hst hg
        exact ⟨hst, hg.le⟩
      | cast s =>
        simp only [appendFullCellScheme_scope_castSucc,
          appendFullCellScheme_grade_castSucc] at hst hg
        obtain ⟨u, hu, hle⟩ := hv.availability s t hst hg
        refine ⟨u.castSucc, ?_, hle⟩
        simpa using hu

/-- **Consistency after appending a cell**: the old rows are those of `S`, and the new row is
lawful. -/
theorem isConsistent_appendFullCell (hS : S.rows.IsConsistent)
    (hr : (S.appendFullCell j r h).rows.IsLawful r) :
    (S.appendFullCell j r h).rows.IsConsistent := by
  intro s
  induction s using Fin.lastCases with
  | last =>
    rw [appendFullCell_row_last_eq]
    exact hr.isLawfulBelow _
  | cast s =>
    have hφ := isLowerEmbedding_castSucc j r h
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [comap_rows_castSucc]
    convert hS s using 1
    funext t
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row s t) comap_rows_castSucc

/-- **Appending a cell keeps well-formedness** when `(univ, j)` is a graded face. -/
theorem isWellFormed_appendFullCell (hS : S.IsWellFormed) (hj : 0 < j) (hjn : j ≤ n) :
    (S.appendFullCell j r h).IsWellFormed where
  ground_eq := hS.ground_eq
  isWellFormed := by
    refine ⟨inferInstance, hS.isWellFormed.isPlan, fun d ↦ ?_⟩
    induction d using Fin.lastCases with
    | last =>
      rw [appendFullCellScheme_gradedIndex_last]
      exact ⟨hS.univ_mem_faces, hj, by simpa using hjn⟩
    | cast d =>
      rw [appendFullCellScheme_gradedIndex_castSucc]
      exact hS.isWellFormed.gradedIndex_mem d

/-- **Appending a cell keeps coding** when the new row is coded. -/
theorem isCoded_appendFullCell (hS : S.IsCoded)
    (hr : ∀ d, r d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    (S.appendFullCell j r h).IsCoded := by
  intro s t
  induction s using Fin.lastCases with
  | last => exact (appendFullCell_row_last t).trans_lt (hr _)
  | cast s => exact (dite_eq_right (Fin.castSucc_ne_last s)).trans_lt (hS _ _)

end Scheme


/-! ### A cell of full grade -/

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {r : Fin (S.card + 1) → Label.{u}}
  {h : ∀ d, ¬ ((univ : Finset (Fin n)), n) ≤ S.toCellScheme.gradedIndex d}

/-- The grade of a graded face is at most the number of points. -/
private theorem snd_le_of_mem_gradedFaces {X : Finset (Fin n) × ℕ}
    (hX : X ∈ S.toCellScheme.gradedFaces) : X.2 ≤ n :=
  hX.2.2.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

/-- A graded face of full grade `n` is `(univ, n)`. -/
private theorem eq_of_mem_gradedFaces_of_snd_eq {X : Finset (Fin n) × ℕ}
    (hX : X ∈ S.toCellScheme.gradedFaces) (hXn : X.2 = n) : X = (univ, n) := by
  refine Prod.ext (eq_univ_of_card _ ?_) hXn
  exact le_antisymm ((card_le_univ _).trans_eq rfl) (hXn ▸ hX.2.2 |>.trans_eq' (by simp))

/-- A scheme on `n` points is **legal below the full grade**: every law of a legal scheme
(`Scheme.IsLegal`), with completeness only below the full grade `n`, and every cell of grade below
`n`.  Appending a cell of full scope and full grade makes it legal (`StageType.isLegal_addApex`).
-/
structure IsLegalBelowFullGrade (S : Scheme.{u} n) : Prop where
  /-- The scheme is well formed. -/
  isWellFormed : S.IsWellFormed
  /-- The rows are coded: every row value lies below `ω ^ 2`. -/
  isCoded : S.IsCoded
  /-- The rows are consistent [Kni26, Definition 2.5.12]. -/
  isConsistent : S.rows.IsConsistent
  /-- The rows are bountiful [Kni26, Definition 2.5.14], between any two graded faces. -/
  isBountiful : S.rows.IsBountiful
  /-- Every cell has grade below `n`. -/
  grade_lt (d : Fin S.card) : S.toCellScheme.grade d < n
  /-- Every graded face of grade below `n` is the graded index of a cell: completeness
  [Kni26, Definition 2.5.15] below the full grade. -/
  exists_gradedIndex_eq :
    ∀ X ∈ S.toCellScheme.gradedFaces, X.2 < n → ∃ d, S.toCellScheme.gradedIndex d = X

/-- No cell of a scheme legal below the full grade lies above `(univ, n)`. -/
theorem IsLegalBelowFullGrade.not_le (hS : S.IsLegalBelowFullGrade) (d : Fin S.card) :
    ¬ ((univ : Finset (Fin n)), n) ≤ S.toCellScheme.gradedIndex d :=
  fun hle ↦ (hS.grade_lt d).not_ge hle.2

/-- After appending a cell of grade `n` to a scheme legal below the full grade, every cell has
grade at most `n`. -/
theorem IsLegalBelowFullGrade.grade_appendFullCellScheme_le (hS : S.IsLegalBelowFullGrade)
    (d : Fin (S.card + 1)) : (S.appendFullCellScheme n).grade d ≤ n := by
  induction d using Fin.lastCases with
  | last => rw [appendFullCellScheme_grade_last]
  | cast d => rw [appendFullCellScheme_grade_castSucc]; exact (hS.grade_lt d).le

/-- **A cell of full grade keeps bountifulness.**  Below the full grade the lifts are those of
`S`; a lift to a pair of full grade starts at the full face itself, where it is trivial. -/
theorem isBountiful_appendFullCell (hB : S.rows.IsBountiful) :
    (S.appendFullCell n r h).rows.IsBountiful := by
  refine CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY hXY ↦ ?_
  have hXS : X ∈ S.toCellScheme.gradedFaces := hX
  rcases (snd_le_of_mem_gradedFaces hXS).lt_or_eq with hXn | hXn
  · -- Below the full grade: the lift of `S`, transported along the old cells.
    have hY' : (Y.1, X.2) ∈ S.toCellScheme.gradedFaces :=
      ⟨hY.1, hX.2.1, hX.2.2.trans (card_le_card hXY.1)⟩
    have hnot : ∀ Z : Finset (Fin n) × ℕ, Z.2 < n → ¬ ((univ : Finset (Fin n)), n) ≤ Z :=
      fun Z hZ hle ↦ hZ.not_ge hle.2
    refine CellScheme.Rows.CappedLift.of_comap (isLowerEmbedding_castSucc n r h)
      (image_castSucc_below (hnot X hXn)) (image_castSucc_below (X := (Y.1, X.2)) (hnot _ hXn))
      le_rfl (X' := X) (Y' := (Y.1, X.2)) (h' := ⟨hXY.1, le_rfl⟩) ?_
    rw [comap_rows_castSucc]
    exact hB hXS hY' _
  · -- At the full grade: `X` is the full face, and so is the face of `Y`.
    obtain rfl := eq_of_mem_gradedFaces_of_snd_eq hXS hXn
    obtain ⟨Y1, Y2⟩ := Y
    obtain rfl : Y1 = univ := eq_univ_of_forall fun x ↦ hXY.1 (mem_univ x)
    exact CellScheme.Rows.cappedLift_refl _

/-- **A cell of full grade completes a scheme complete below the full grade.** -/
theorem isComplete_appendFullCell
    (hc : ∀ X ∈ S.toCellScheme.gradedFaces, X.2 < n → ∃ d, S.toCellScheme.gradedIndex d = X) :
    (S.appendFullCell n r h).toCellScheme.IsComplete := by
  intro X hX
  have hXS : X ∈ S.toCellScheme.gradedFaces := hX
  rcases (snd_le_of_mem_gradedFaces hXS).lt_or_eq with hXn | hXn
  · obtain ⟨d, hd⟩ := hc X hXS hXn
    exact ⟨d.castSucc, (appendFullCellScheme_gradedIndex_castSucc S n d).trans hd⟩
  · exact ⟨Fin.last _, (appendFullCellScheme_gradedIndex_last S n).trans
      (eq_of_mem_gradedFaces_of_snd_eq hXS hXn).symm⟩

end Scheme

/-! ### Rows read off the graded indices -/

namespace Scheme

section Rows

variable {n : ℕ} {S : Scheme.{u} n} {j : ℕ} {r : Fin (S.card + 1) → Label.{u}}
  {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d}

/-- A row read off the graded indices stays so after appending a cell. -/
theorem row_castSucc_eq {s : Fin S.card} {ρ : Finset (Fin n) × ℕ → Label.{u}}
    (hs : ∀ t, S.rows.row s t = ρ (S.toCellScheme.gradedIndex t.1))
    (t : (S.appendFullCell j r h).toCellScheme.below
      ((S.appendFullCell j r h).toCellScheme.gradedIndex s.castSucc)) :
    (S.appendFullCell j r h).rows.row s.castSucc t =
      ρ ((S.appendFullCell j r h).toCellScheme.gradedIndex t.1) := by
  have ht : t.1 ≠ Fin.last _ := Scheme.ne_last_of_mem_below (by
    rw [Scheme.appendFullCell_toCellScheme, Scheme.appendFullCellScheme_gradedIndex_castSucc]
    exact h s) t.2
  refine (dite_eq_right (Fin.castSucc_ne_last s)).trans ?_
  have hmem : t.1.castPred ht ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex s) := by
    rw [CellScheme.mem_below, Scheme.gradedIndex_castPred t.1 ht,
      ← Scheme.appendFullCellScheme_gradedIndex_castSucc S j s]
    exact t.2
  refine (S.rows.row_congr (Fin.castPred_castSucc _) (t' := ⟨t.1.castPred ht, hmem⟩) rfl).trans ?_
  rw [hs, Scheme.gradedIndex_castPred t.1 ht]

end Rows

end Scheme

/-! ### Adding the apex -/

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ} {t : StageType.{u} α n}

/-- The codes of the apex row: a finite set of labels containing every label of `t`, for which the
coded copy of the labels of `t` is lawful. -/
noncomputable def apexCodes (ht : t.IsLegalBelowFullGrade) : Finset Label.{u} :=
  (t.isLawful.exists_blockEncode (K := n) fun d ↦ (ht.grade_lt d).le).choose

variable (ht : t.IsLegalBelowFullGrade)

/-- Every label of `t` is among the codes of the apex row. -/
theorem label_mem_apexCodes (d : Fin t.card) : t.label d ∈ apexCodes ht :=
  (t.isLawful.exists_blockEncode (K := n) fun d ↦ (ht.grade_lt d).le).choose_spec.1 d

/-- The coded copy of the labels of `t` is lawful. -/
theorem isLawful_blockEncode_apexCodes :
    t.rows.IsLawful (blockEncode (apexCodes ht) n ∘ t.label) :=
  (t.isLawful.exists_blockEncode (K := n) fun d ↦ (ht.grade_lt d).le).choose_spec.2

/-- The **row of the apex**: the coded copy of the labels of `t`, and the code of the formal top at
the apex itself. -/
noncomputable def apexRow : Fin (t.card + 1) → Label.{u} :=
  Fin.snoc (α := fun _ ↦ Label.{u}) (blockEncode (apexCodes ht) n ∘ t.label)
    (blockEncode (apexCodes ht) n ⊤)

/-- The labels after adding the apex: the labels of `t`, and the formal top at the apex. -/
def apexLabel : Fin (t.card + 1) → Label.{u} := Fin.snoc (α := fun _ ↦ Label.{u}) t.label ⊤

/-- The apex row at an old cell. -/
@[simp] theorem apexRow_castSucc (d : Fin t.card) :
    apexRow ht d.castSucc = blockEncode (apexCodes ht) n (t.label d) :=
  Fin.snoc_castSucc (α := fun _ ↦ Label.{u}) ..

/-- The apex row at the apex. -/
@[simp] theorem apexRow_last : apexRow ht (Fin.last _) = blockEncode (apexCodes ht) n ⊤ :=
  Fin.snoc_last (α := fun _ ↦ Label.{u}) ..

/-- The label of an old cell after adding the apex. -/
@[simp] theorem apexLabel_castSucc (d : Fin t.card) : apexLabel (t := t) d.castSucc = t.label d :=
  Fin.snoc_castSucc (α := fun _ ↦ Label.{u}) ..

/-- The label of the apex. -/
@[simp] theorem apexLabel_last : apexLabel (t := t) (Fin.last _) = ⊤ :=
  Fin.snoc_last (α := fun _ ↦ Label.{u}) ..

/-- **The apex row is lawful**: it is the coded copy of the labels of `t`, and the code of the
formal top lies above every code. -/
theorem isLawful_apexRow :
    (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.IsLawful (apexRow ht) := by
  refine Scheme.isLawful_appendFullCell ?_ ?_ ?_ fun d hd ↦ absurd hd (ht.grade_lt d).ne
  · convert isLawful_blockEncode_apexCodes ht using 1
    funext d
    exact apexRow_castSucc ht d
  · rw [apexRow_last]
    exact isSelfVisible_blockEncode_top le_rfl
  · convert TransformsTo.refl _ (apexRow ht) using 1
    funext d
    refine min_eq_left ?_
    rw [apexRow_last]
    induction d using Fin.lastCases with
    | last => rw [apexRow_last]
    | cast d => rw [apexRow_castSucc]; exact blockEncode_le_blockEncode_top _

/-- **The labels after adding the apex are lawful**: the decoding transforms the apex row back to
the labels, with the formal top at the apex. -/
theorem isLawful_apexLabel :
    (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.IsLawful (apexLabel (t := t)) := by
  refine Scheme.isLawful_appendFullCell ?_ ?_ ?_ fun d hd ↦ absurd hd (ht.grade_lt d).ne
  · convert t.isLawful using 1
    funext d
    exact apexLabel_castSucc d
  · rw [apexLabel_last]
    exact isSelfVisible_top n
  · refine ⟨fun _ ↦ ⊤, blockDecode (apexCodes ht), isWitness_blockDecode, fun d ↦ ?_⟩
    beta_reduce
    rw [apexLabel_last, min_top_right, min_top_right]
    induction d using Fin.lastCases with
    | last => rw [apexLabel_last, apexRow_last, blockDecode_blockEncode_top]
    | cast d =>
      rw [apexLabel_castSucc, apexRow_castSucc, blockDecode_blockEncode (label_mem_apexCodes ht d)]

variable (hn : 0 < n)

/-- **Adding the apex** to a stage type legal below the full grade: one cell of full scope and full
grade `n` appended last, labelled with the formal top, whose row is the coded copy of the labels
(`StageType.apexRow`).  The hypothesis `0 < n` makes `(univ, n)` a graded face (grades are
positive), so the new cell has a graded face as its graded index. -/
noncomputable def addApex : StageType.{u} α n where
  toScheme := t.toScheme.appendFullCell n (apexRow ht) ht.not_le
  label := apexLabel
  isWellFormed := Scheme.isWellFormed_appendFullCell t.isWellFormed hn le_rfl
  isCoded := Scheme.isCoded_appendFullCell t.isCoded fun d ↦ by
    induction d using Fin.lastCases with
    | last => rw [apexRow_last]; exact blockEncode_lt _
    | cast d => rw [apexRow_castSucc]; exact blockEncode_lt _
  isLawful := isLawful_apexLabel ht
  atStage d := by
    induction d using Fin.lastCases with
    | last => rw [apexLabel_last]; exact atStage_top
    | cast d => rw [apexLabel_castSucc]; exact t.atStage d

/-- The label of an old cell after adding the apex is its label in `t`. -/
@[simp] theorem addApex_label_castSucc (d : Fin t.card) :
    (t.addApex ht hn).label d.castSucc = t.label d :=
  apexLabel_castSucc d

/-- The label of the apex is the formal top. -/
@[simp] theorem addApex_label_last : (t.addApex ht hn).label (Fin.last _) = ⊤ :=
  apexLabel_last

/-- The apex has full scope. -/
theorem addApex_scope_last : (t.addApex ht hn).toCellScheme.scope (Fin.last _) = univ :=
  Scheme.appendFullCellScheme_scope_last _ _

/-- **Adding the apex gives a legal stage type**: consistency, bountifulness, and completeness at
the full grade.  It uses no hypothesis on the stage. -/
theorem isLegal_addApex : (t.addApex ht hn).IsLegal :=
  isLegal_iff.mpr ⟨Scheme.isConsistent_appendFullCell ht.isConsistent (isLawful_apexRow ht),
    Scheme.isBountiful_appendFullCell (h := ht.not_le) ht.isBountiful,
    Scheme.isComplete_appendFullCell (h := ht.not_le) ht.exists_gradedIndex_eq⟩

/-- **The apex**: the new cell has full scope and full grade `n`, and carries the largest label,
the formal top. -/
theorem exists_apex_addApex : ∃ d, (t.addApex ht hn).toCellScheme.gradedIndex d = (univ, n) ∧
    ∀ e, (t.addApex ht hn).label e ≤ (t.addApex ht hn).label d :=
  ⟨Fin.last _, Scheme.appendFullCellScheme_gradedIndex_last _ _,
    fun _ ↦ by rw [addApex_label_last]; exact le_top⟩

/-- The cells of the type with the apex added that are visible through a proper face are old. -/
theorem mem_range_castSucc_of_addApex {k : ℕ} (f : Fin k ↪ Fin n) (hf : univ.map f ≠ univ)
    (z : Fin (t.addApex ht hn).card)
    (hz : ((t.addApex ht hn).toCellScheme.scope z : Set (Fin n)) ⊆ Set.range f) :
    z ∈ Set.range (Fin.castSucc : Fin t.card → Fin (t.card + 1)) := by
  induction z using Fin.lastCases with
  | last =>
    refine absurd (eq_univ_of_forall fun x ↦ ?_) hf
    obtain ⟨y, rfl⟩ : x ∈ Set.range f :=
      hz (mem_coe.mpr ((addApex_scope_last ht hn).symm ▸ mem_univ x))
    exact mem_map_of_mem _ (mem_univ y)
  | cast z => exact ⟨z, rfl⟩

/-- **The proper faces after adding the apex are those of `t`**: along an embedding whose image is
not the whole ground set, the face maps of `t.addApex ht hn` and of `t` agree, including
definedness. -/
theorem restrictFace_addApex (f : Fin m ↪ Fin n) (hf : univ.map f ≠ univ) :
    restrictFace f (t.addApex ht hn) = restrictFace f t := by
  refine restrictFace_eq_of_strictMono (t := t.addApex ht hn) (s := t) f
    (φ := (Fin.castSucc : Fin t.card → Fin (t.card + 1))) Fin.strictMono_castSucc
    (Scheme.isLowerEmbedding_castSucc n (apexRow ht) ht.not_le)
    (Scheme.appendFullCellScheme_scope_castSucc _ _) (Scheme.comap_rows_castSucc (h := ht.not_le))
    rfl rfl
    (addApex_label_castSucc ht hn) (mem_range_castSucc_of_addApex ht hn f hf)

/-- **After adding the apex, the apex is the only cell of full grade.** -/
theorem eq_of_grade_addApex {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
    (hn : 0 < n) {i : Fin (t.addApex ht hn).card}
    (hi : (t.addApex ht hn).toCellScheme.grade i = n) :
    i = Fin.last _ := by
  -- `t.addApex` has the cells of `t` and the apex, so `Fin.lastCases` applies.
  change Fin (t.card + 1) at i
  induction i using Fin.lastCases with
  | last => rfl
  | cast d =>
    exfalso
    -- The cell scheme of `t.addApex` is `appendFullCellScheme`.
    change (Scheme.appendFullCellScheme t.toScheme n).grade d.castSucc = n at hi
    rw [Scheme.appendFullCellScheme_grade_castSucc] at hi
    exact (ht.grade_lt d).ne hi

/-! ### Adding the apex to `⊥` labels -/

/-- **The labels of a type with the apex added to `⊥` labels**: `⊤` at the apex and `⊥`
elsewhere. -/
theorem label_addApex {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
    (hn : 0 < n) (hbot : ∀ d, t.label d = ⊥) (i : Fin (t.addApex ht hn).card) :
    (t.addApex ht hn).label i = if (t.addApex ht hn).toCellScheme.grade i = n then ⊤ else ⊥ := by
  -- `t.addApex` has the cells of `t` and the apex, so `Fin.lastCases` applies.
  change Fin (t.card + 1) at i
  induction i using Fin.lastCases with
  | last =>
    have h : (t.addApex ht hn).toCellScheme.grade (Fin.last _) = n :=
      Scheme.appendFullCellScheme_grade_last _ _
    rw [StageType.addApex_label_last, ite_eq_left h]
  | cast d =>
    have h : (t.addApex ht hn).toCellScheme.grade d.castSucc ≠ n := by
      -- The cell scheme of `t.addApex` is `appendFullCellScheme`.
      change (Scheme.appendFullCellScheme t.toScheme n).grade d.castSucc ≠ n
      rw [Scheme.appendFullCellScheme_grade_castSucc]
      exact (ht.grade_lt d).ne
    rw [StageType.addApex_label_castSucc, hbot, ite_eq_right h]

/-- **The row of the apex of a type with `⊥` labels**: `⊥` exactly at the cells other than the
apex, which are the cells of grade below `n`. -/
theorem row_addApex {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
    (hn : 0 < n) (hbot : ∀ d, t.label d = ⊥) (s : Fin (t.addApex ht hn).card)
    (hs : (t.addApex ht hn).toCellScheme.grade s = n)
    (i : (t.addApex ht hn).toCellScheme.below ((t.addApex ht hn).toCellScheme.gradedIndex s)) :
    ((t.addApex ht hn).rows.row s i = ⊥ ↔ (t.addApex ht hn).toCellScheme.grade i ≠ n) := by
  -- `t.addApex` has the cells of `t` and the apex, so `Fin.lastCases` applies.
  change Fin (t.card + 1) at s
  induction s using Fin.lastCases with
  | cast d =>
    exfalso
    -- The cell scheme of `t.addApex` is `appendFullCellScheme`.
    change (Scheme.appendFullCellScheme t.toScheme n).grade d.castSucc = n at hs
    rw [Scheme.appendFullCellScheme_grade_castSucc] at hs
    exact (ht.grade_lt d).ne hs
  | last =>
    rw [show (t.addApex ht hn).rows.row (Fin.last _) i = StageType.apexRow ht i.1 from
      Scheme.appendFullCell_row_last (h := ht.not_le) i]
    obtain ⟨i, hi⟩ := i
    -- As for `s`: the cells of `t` and the apex.
    change Fin (t.card + 1) at i
    induction i using Fin.lastCases with
    | last =>
      rw [StageType.apexRow_last, blockEncode_top]
      exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot,
        fun h ↦ absurd (Scheme.appendFullCellScheme_grade_last _ _) h⟩
    | cast d =>
      rw [StageType.apexRow_castSucc, hbot, blockEncode_bot]
      simp only [true_iff]
      -- The cell scheme of `t.addApex` is `appendFullCellScheme`.
      change (Scheme.appendFullCellScheme t.toScheme n).grade d.castSucc ≠ n
      rw [Scheme.appendFullCellScheme_grade_castSucc]
      exact (ht.grade_lt d).ne

/-! ### The apex row and the order of the labels -/

section ApexRow

variable {n : ℕ} {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade) (hn : 0 < n)

/-- The apex has graded index `(univ, n)`. -/
theorem addApex_gradedIndex_last :
    (t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _) = (univ, n) :=
  Scheme.appendFullCellScheme_gradedIndex_last _ _

/-- The apex is the only cell of graded index `(univ, n)`. -/
theorem eq_last_of_gradedIndex_addApex {z : Fin (t.addApex ht hn).card}
    (hz : (t.addApex ht hn).toCellScheme.gradedIndex z = (univ, n)) : z = Fin.last _ :=
  eq_of_grade_addApex ht hn (congrArg Prod.snd hz)

/-- **The apex row of a type labelled `⊥` reads every other cell as `⊥`.** -/
theorem rowAt_addApex_last_of_ne (hbot : ∀ d, t.label d = ⊥) {z : Fin (t.addApex ht hn).card}
    (hz : z ≠ Fin.last _) : (t.addApex ht hn).toScheme.rowAt (Fin.last _) z = ⊥ := by
  -- `t.addApex` has the cells of `t` and the apex
  change Fin (t.card + 1) at z
  induction z using Fin.lastCases with
  | last => exact absurd rfl hz
  | cast d =>
    by_cases hd : d.castSucc ∈ (t.addApex ht hn).toCellScheme.below
        ((t.addApex ht hn).toCellScheme.gradedIndex (Fin.last _))
    · rw [Scheme.rowAt_of_mem hd]
      -- the rows of `t.addApex` are those of `appendFullCell`
      change (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.row (Fin.last _)
        ⟨d.castSucc, hd⟩ = ⊥
      rw [Scheme.appendFullCell_row_last, apexRow_castSucc, hbot d]
      rfl
    · exact Scheme.rowAt_of_notMem hd

/-- **The apex row reads the apex not as `⊥`.** -/
theorem rowAt_addApex_last_last :
    (t.addApex ht hn).toScheme.rowAt (Fin.last _) (Fin.last _) ≠ ⊥ := by
  rw [Scheme.rowAt_of_mem (S := (t.addApex ht hn).toScheme) (u := Fin.last _) (x := Fin.last _)
    ((t.addApex ht hn).toCellScheme.mem_below_gradedIndex _)]
  -- the rows of `t.addApex` are those of `appendFullCell`
  change (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.row (Fin.last _)
    ⟨Fin.last _, _⟩ ≠ ⊥
  rw [Scheme.appendFullCell_row_last, apexRow_last, blockEncode_top]
  exact WithBot.coe_ne_bot

end ApexRow

section ApexOrder

variable {k : ℕ} {t₀ : StageType.{u} α k} (ht₀ : t₀.IsLegalBelowFullGrade) (hk : 0 < k)

/-- The apex row reads every cell at the code of its label. -/
theorem row_addApex_last_eq {z : Fin (t₀.addApex ht₀ hk).card}
    (hz : z ∈ (t₀.addApex ht₀ hk).toCellScheme.below
      ((t₀.addApex ht₀ hk).toCellScheme.gradedIndex (Fin.last _))) :
    (t₀.addApex ht₀ hk).rows.row (Fin.last _) ⟨z, hz⟩ =
      blockEncode (apexCodes ht₀) k ((t₀.addApex ht₀ hk).label z) := by
  -- the rows of `t₀.addApex` are those of `appendFullCell`
  change (t₀.toScheme.appendFullCell k (apexRow ht₀) ht₀.not_le).rows.row (Fin.last _) ⟨z, hz⟩ = _
  rw [Scheme.appendFullCell_row_last]
  change Fin (t₀.card + 1) at z
  induction z using Fin.lastCases with
  | last => rw [apexRow_last, addApex_label_last]
  | cast d => rw [apexRow_castSucc, addApex_label_castSucc]

/-- Every cell lies below the apex. -/
theorem mem_below_addApex_last (z : Fin (t₀.addApex ht₀ hk).card) :
    z ∈ (t₀.addApex ht₀ hk).toCellScheme.below
      ((t₀.addApex ht₀ hk).toCellScheme.gradedIndex (Fin.last _)) := by
  rw [CellScheme.mem_below, addApex_gradedIndex_last ht₀ hk]
  exact Prod.mk_le_mk.mpr ⟨subset_univ _, (t₀.addApex ht₀ hk).grade_le z⟩

/-- The apex reads every cell at the code of its label. -/
theorem rowAt_addApex_last (z : Fin (t₀.addApex ht₀ hk).card) :
    (t₀.addApex ht₀ hk).toScheme.rowAt (Fin.last _) z =
      blockEncode (apexCodes ht₀) k ((t₀.addApex ht₀ hk).label z) := by
  rw [Scheme.rowAt_of_mem (mem_below_addApex_last ht₀ hk z)]
  exact row_addApex_last_eq ht₀ hk _

/-- **The apex reads a cell as `⊥` exactly when it is labelled `⊥`**: its row is the code of the
labels. -/
theorem rowAt_addApex_last_eq_bot_iff (z : Fin (t₀.addApex ht₀ hk).card) :
    (t₀.addApex ht₀ hk).toScheme.rowAt (Fin.last _) z = ⊥ ↔ (t₀.addApex ht₀ hk).label z = ⊥ := by
  rw [rowAt_addApex_last, blockEncode_eq_bot_iff]

/-- **A labelling with `⊤` at the apex keeps the order of the labels**: if the apex is labelled
`⊤`, a cell labelled at most another of no larger grade is labelled at most it (locality at the
apex, whose row is the code of the labels). -/
theorem le_of_label_le_addApex {a : Fin (t₀.addApex ht₀ hk).card → Label.{u}}
    (ha : (t₀.addApex ht₀ hk).rows.IsLawful a) (htop : a (Fin.last _) = ⊤)
    {z₁ z₂ : Fin (t₀.addApex ht₀ hk).card}
    (hl : (t₀.addApex ht₀ hk).label z₁ ≤ (t₀.addApex ht₀ hk).label z₂)
    (hg : (t₀.addApex ht₀ hk).toCellScheme.grade z₂ ≤
      (t₀.addApex ht₀ hk).toCellScheme.grade z₁) : a z₁ ≤ a z₂ := by
  have hlast : (t₀.addApex ht₀ hk).toCellScheme.gradedIndex (Fin.last _) = (univ, k) :=
    addApex_gradedIndex_last ht₀ hk
  have hmem (z : Fin (t₀.addApex ht₀ hk).card) : z ∈ (t₀.addApex ht₀ hk).toCellScheme.below
      ((t₀.addApex ht₀ hk).toCellScheme.gradedIndex (Fin.last _)) := by
    rw [CellScheme.mem_below, hlast]
    exact Prod.mk_le_mk.mpr ⟨subset_univ _, (t₀.addApex ht₀ hk).grade_le z⟩
  have h := (ha.locality (Fin.last _)).le_of_le (d := ⟨z₁, hmem z₁⟩) (d' := ⟨z₂, hmem z₂⟩)
    (by rw [row_addApex_last_eq, row_addApex_last_eq]; exact monotone_blockEncode hl) hg
  change min (a z₁) (a (Fin.last _)) ≤ min (a z₂) (a (Fin.last _)) at h
  rwa [htop, min_top_right, min_top_right] at h

/-- **The refutation schema never applies under an apex at the apex.**  Over `t₀.addApex` along
`h`, let a new top `j` of a donor `d` read the root cell `y₁` at most as the root cell `y₂`, of
grade at most that of `y₁`.  Then every lawful labelling with `⊤` at the apex labels `y₁` at most
as `y₂`: the labels of `d` tie them (locality at `j`), the labels of the root are those of `d`,
and the apex keeps their order. -/
theorem le_of_tie_addApex {h : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace h (t₀.addApex ht₀ hk) = some t) {d : StageType.{u} α (n + 1)}
    (hd : restrictFace Fin.castSuccEmb d = some t)
    {a : Fin (t₀.addApex ht₀ hk).card → Label.{u}} (ha : (t₀.addApex ht₀ hk).rows.IsLawful a)
    (htop : a (Fin.last _) = ⊤) {j : Fin d.card} (hjt : d.label j = ⊤) {y₁ y₂ : Fin t.card}
    (hy₁ : faceCell hd y₁ ∈ d.toCellScheme.below (d.toCellScheme.gradedIndex j))
    (hy₂ : faceCell hd y₂ ∈ d.toCellScheme.below (d.toCellScheme.gradedIndex j))
    (hrow : d.rows.row j ⟨_, hy₁⟩ ≤ d.rows.row j ⟨_, hy₂⟩)
    (hg : t.toCellScheme.grade y₂ ≤ t.toCellScheme.grade y₁) :
    a (faceCell ht y₁) ≤ a (faceCell ht y₂) := by
  have hloc := (d.isLawful.locality j).le_of_le (d := ⟨_, hy₁⟩) (d' := ⟨_, hy₂⟩) hrow
    (by rw [grade_faceCell, grade_faceCell]; exact hg)
  change min (d.label (faceCell hd y₁)) (d.label j) ≤
    min (d.label (faceCell hd y₂)) (d.label j) at hloc
  rw [hjt, min_top_right, min_top_right, label_faceCell, label_faceCell] at hloc
  refine le_of_label_le_addApex ht₀ hk ha htop ?_ ?_
  · rwa [label_faceCell, label_faceCell]
  · rw [grade_faceCell, grade_faceCell]
    exact hg

end ApexOrder

end StageType

namespace Scheme

/-- The row of an old cell at an old cell after appending a cell of full scope is the old row. -/
theorem appendFullCell_row_castSucc_castSucc {n : ℕ} {S : Scheme.{u} n} {j : ℕ}
    {r : Fin (S.card + 1) → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), j) ≤ S.toCellScheme.gradedIndex d} (s t : Fin S.card)
    (ht : t ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex s))
    (ht' : t.castSucc ∈ (S.appendFullCell j r h).toCellScheme.below
      ((S.appendFullCell j r h).toCellScheme.gradedIndex s.castSucc)) :
    (S.appendFullCell j r h).rows.row s.castSucc ⟨_, ht'⟩ = S.rows.row s ⟨t, ht⟩ := by
  have key := congrArg (fun R : S.toCellScheme.Rows ↦ R.row s ⟨t, ht⟩)
    (comap_rows_castSucc (S := S) (j := j) (r := r) (h := h))
  simpa only [CellScheme.Rows.comap_row] using key

end Scheme

end VaughtConjecture

end

-- VaughtConjecture.Geometry.IntervalPlan
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Finset.Powerset
-- import VaughtConjecture.Geometry.Plan

/-!
# Interval plans on linearly ordered finite sets

For a finite subset `A` of a linear order, the order-convex subsets of `A` form a plan
(`isPlan_intervalPlan`): deleting the least or the greatest point of `A` gives the two glued
subplans.  In particular there are plans on finite sets of every size.  The hull of two
points is the set of points of `A` between them (`hull_intervalPlan_pair`), so hulls of pairs
of points in interval plans can have any finite size (`VaughtConjecture.Geometry.Examples`).
Interval plans are only one family of plans: not every plan has this linear form.  See
`roadmap/SEMANTIC_CONTRACT.md`, item 2.
-/

namespace VaughtConjecture.Geometry

open Finset

variable {α : Type*} [LinearOrder α] {A B D : Finset α} {a b x : α}

/-- The interval plan on `A`: the subsets of `A` that are order-convex in `A`, i.e. contain
every point of `A` lying between two of their points. -/
def intervalPlan (A : Finset α) : Finset (Finset α) :=
  {B ∈ A.powerset | ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ A, x ≤ z → z ≤ y → z ∈ B}

/-- Membership in the interval plan: a subset of `A` containing every point of `A` between two
of its points. -/
@[simp, grind =]
theorem mem_intervalPlan :
    B ∈ intervalPlan A ↔ B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ A, x ≤ z → z ≤ y → z ∈ B := by
  rw [intervalPlan, mem_filter, mem_powerset]

/-- The ground set is order-convex in itself. -/
@[simp high] theorem self_mem_intervalPlan : A ∈ intervalPlan A :=
  mem_intervalPlan.mpr ⟨Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩

/-- Order-convex subsets are closed under intersection. -/
theorem infClosed_intervalPlan : InfClosed (intervalPlan A : Set (Finset α)) := by
  intro B hB C hC
  rw [mem_coe] at hB hC ⊢
  rw [inf_eq_inter]
  obtain ⟨hBA, hB⟩ := mem_intervalPlan.mp hB
  obtain ⟨-, hC⟩ := mem_intervalPlan.mp hC
  refine mem_intervalPlan.mpr ⟨inter_subset_left.trans hBA, fun x hx y hy z hz hxz hzy ↦ ?_⟩
  rw [mem_inter] at hx hy ⊢
  exact ⟨hB x hx.1 y hy.1 z hz hxz hzy, hC x hx.2 y hy.2 z hz hxz hzy⟩

/-- Inside an order-convex subset `D` of `A`, order-convexity in `D` and in `A` agree. -/
theorem mem_intervalPlan_iff_of_mem (hD : D ∈ intervalPlan A) (hBD : B ⊆ D) :
    B ∈ intervalPlan D ↔ B ∈ intervalPlan A := by
  obtain ⟨hDA, hDc⟩ := mem_intervalPlan.mp hD
  simp only [mem_intervalPlan, hBD, hBD.trans hDA, true_and]
  exact ⟨fun h x hx y hy z hz hxz hzy ↦ h x hx y hy z (hDc x (hBD hx) y (hBD hy) z hz hxz hzy)
    hxz hzy, fun h x hx y hy z hz ↦ h x hx y hy z (hDA hz)⟩

/-- Deleting a lower bound of `A` leaves an order-convex subset. -/
theorem erase_mem_intervalPlan_of_le (h : ∀ z ∈ A, x ≤ z) : A.erase x ∈ intervalPlan A := by
  refine mem_intervalPlan.mpr ⟨erase_subset _ _, fun u hu v _ z hz huz _ ↦ mem_erase.mpr
    ⟨?_, hz⟩⟩
  rintro rfl
  exact (mem_erase.mp hu).1 (le_antisymm huz (h u (mem_erase.mp hu).2))

/-- Deleting an upper bound of `A` leaves an order-convex subset. -/
theorem erase_mem_intervalPlan_of_ge (h : ∀ z ∈ A, z ≤ x) : A.erase x ∈ intervalPlan A := by
  refine mem_intervalPlan.mpr ⟨erase_subset _ _, fun _ _ v hv z hz _ hzv ↦ mem_erase.mpr
    ⟨?_, hz⟩⟩
  rintro rfl
  exact (mem_erase.mp hv).1 (le_antisymm (h v (mem_erase.mp hv).2) hzv)

/-- The order-convex subsets of a finite subset of a linear order form a plan. -/
theorem isPlan_intervalPlan (A : Finset α) : IsPlan A (intervalPlan A) := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    rcases le_or_gt #A 1 with hA | hA
    · exact .of_card_le_one hA (fun _ hB ↦ (mem_intervalPlan.mp hB).1) (by simp)
        self_mem_intervalPlan
    -- Deleting the least point `a` or the greatest point `b` of `A` leaves an order-convex set.
    have hne : A.Nonempty := card_pos.mp (by omega)
    set a := A.min' hne
    set b := A.max' hne
    have hab : a ≠ b := (min'_lt_max'_of_card A hA).ne
    have haP : A.erase a ∈ intervalPlan A :=
      erase_mem_intervalPlan_of_le fun z hz ↦ min'_le A z hz
    have hbP : A.erase b ∈ intervalPlan A :=
      erase_mem_intervalPlan_of_ge fun z hz ↦ le_max' A z hz
    -- Every order-convex proper subset of `A` omits `a` or `b`.
    have he :
        intervalPlan A = insert A (intervalPlan (A.erase a) ∪ intervalPlan (A.erase b)) := by
      ext B
      simp only [mem_insert, mem_union]
      constructor
      · intro hB
        by_cases hBA : B = A
        · exact Or.inl hBA
        by_cases haB : a ∈ B
        · by_cases hbB : b ∈ B
          · refine absurd ((mem_intervalPlan.mp hB).1.antisymm fun z hz ↦ ?_) hBA
            exact (mem_intervalPlan.mp hB).2 a haB b hbB z hz (min'_le A z hz) (le_max' A z hz)
          · have hsub : B ⊆ A.erase b := fun z hz ↦
              mem_erase.mpr ⟨fun h ↦ hbB (h ▸ hz), (mem_intervalPlan.mp hB).1 hz⟩
            exact Or.inr (Or.inr ((mem_intervalPlan_iff_of_mem hbP hsub).mpr hB))
        · have hsub : B ⊆ A.erase a := fun z hz ↦
            mem_erase.mpr ⟨fun h ↦ haB (h ▸ hz), (mem_intervalPlan.mp hB).1 hz⟩
          exact Or.inr (Or.inl ((mem_intervalPlan_iff_of_mem haP hsub).mpr hB))
      · rintro (rfl | hB | hB)
        · exact self_mem_intervalPlan
        · exact (mem_intervalPlan_iff_of_mem haP (mem_intervalPlan.mp hB).1).mp hB
        · exact (mem_intervalPlan_iff_of_mem hbP (mem_intervalPlan.mp hB).1).mp hB
    -- Glue the interval plans on `A \ {a}` and `A \ {b}` along the common face `A \ {a, b}`.
    have hface : (A.erase a).erase b ∈ intervalPlan A :=
      (by rw [inter_erase, inter_eq_left.mpr (erase_subset _ _)] :
          A.erase a ∩ A.erase b = (A.erase a).erase b) ▸ infClosed_intervalPlan haP hbP
    have hsa : (A.erase a).erase b ⊆ A.erase a := erase_subset _ _
    have hsb : (A.erase a).erase b ⊆ A.erase b := erase_subset_erase b (erase_subset a A)
    rw [he]
    refine IsPlan.step (min'_mem A hne) (max'_mem A hne) hab
      (ih _ (card_erase_lt_of_mem (min'_mem A hne)) _ rfl)
      (ih _ (card_erase_lt_of_mem (max'_mem A hne)) _ rfl)
      ((mem_intervalPlan_iff_of_mem haP hsa).mpr hface) fun C hC ↦ ?_
    rw [mem_intervalPlan_iff_of_mem haP (hC.trans hsa),
      mem_intervalPlan_iff_of_mem hbP (hC.trans hsb)]

/-- In an interval plan the hull of two points `a ≤ b` of `A` is the set of points of `A`
between them. -/
theorem hull_intervalPlan_pair (ha : a ∈ A) (hb : b ∈ A) (hab : a ≤ b) :
    hull A (intervalPlan A) {a, b} = {z ∈ A | a ≤ z ∧ z ≤ b} := by
  have hI : {z ∈ A | a ≤ z ∧ z ≤ b} ∈ intervalPlan A := by
    refine mem_intervalPlan.mpr ⟨filter_subset _ _, fun x hx y hy z hz hxz hzy ↦ ?_⟩
    simp only [mem_filter] at hx hy ⊢
    exact ⟨hz, hx.2.1.trans hxz, hzy.trans hy.2.2⟩
  refine (hull_subset hI ?_).antisymm fun z hz ↦ mem_hull.mpr ⟨(mem_filter.mp hz).1, ?_⟩
  · simp [insert_subset_iff, ha, hb, hab]
  · intro B hB hsub
    simp only [insert_subset_iff, singleton_subset_iff] at hsub
    obtain ⟨hz, haz, hzb⟩ := mem_filter.mp hz
    exact (mem_intervalPlan.mp hB).2 a hsub.1 b hsub.2 z hz haz hzb

end VaughtConjecture.Geometry

end

-- VaughtConjecture.Extension.PinnedExtension
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Basic
-- import VaughtConjecture.Geometry.IntervalPlan
-- import VaughtConjecture.Stage.Legal

/-!
# Pinned extensions from coatom extensions

Roadmap, Layer 3 (the exact pinned extension, row 6 of the table of 3.4, by one coatom extension
for each point of the chart outside the face; its base cases, the empty chart and the empty face);
semantic contract, item 4 (face maps are exact, and the absence of a face is information).

A **one-point pinned extension** of a legal stage type `P` on `n` points is a legal stage type `Q`
on `n + 1` points whose face along `Fin.castSuccEmb` is literally `P`, labels included.  For a
face `f : Fin m ↪ Fin n` of `P` and a one-point coface `d` of the restriction `p` of `P` along `f`
(a legal stage type on `m + 1` points whose face along `Fin.castSuccEmb` is `p`), it is **exact
over `f`** when its face along `extendByLast f`, the face `f` followed by the new point, is
literally `d`.

This file reduces the exact pinned extension to the coatom extension construction.

* `StageType.HasApexCoatomExtensions α` is [Kni26, Corollary 4.3.22] at stage `α`, in the
  arrangement used here: any two legal stage types on `m + 1` points, placed on the coatoms of
  `Fin (m + 2)` omitting the last point (`Fin.castSuccEmb`) and the point `m`
  (`extendByLast Fin.castSuccEmb`), which have the same face on the common `m` points, are the
  literal faces of one legal stage type on `m + 2` points having a cell of full scope and full
  grade that carries the largest label (the apex).  `StageType.HasCoatomExtensions α` is the same
  statement without the apex, and follows from it
  (`StageType.HasApexCoatomExtensions.hasCoatomExtensions`).  Both are existence statements, and
  hypotheses here, not theorems: the amalgam of the two stage types, with its two literal faces
  and its consistent and bountiful rows, is constructed in
  `VaughtConjecture.Extension.CoatomAmalgam` ([Kni26, Definition 4.3.1 and Lemma 4.3.2]); it has
  no cell of full scope, and its completion by such cells ([Kni26, Definition 4.3.14]), with the
  bountifulness of the completed rows ([Kni26, Lemma 4.3.20]), is not constructed.
* **The exact pinned extension** (`StageType.exists_pinned_extension`, row 6): under the weaker
  hypothesis, for every legal `P` at stage `α`, every closed face `f` of `P` with restriction `p`,
  and every legal one-point coface `d` of `p`, there is a legal one-point pinned extension of `P`
  exact over `f`.  It is built by one coatom extension for each point of `P` outside the face:
  a point `x` with the face extended by `x` closed (accessibility of the plan) is added to the
  face, the coatom extension amalgamates the restriction of `P` to the enlarged face with `d`,
  and the result is a one-point coface of the enlarged face.  Nothing about the stage `α` is used.
  The coatom extensions used are those of stage types on `m' + 1` points with `m' < n`, for `P` on
  `n` points, so the same construction works from those alone
  (`StageType.exists_pinned_extension_of_lt`).
* **The face of the whole chart** (`StageType.exists_pinned_extension_of_surjective`): when `f`
  is onto, no coatom extension is needed; `d` itself, reindexed, is the extension.  The **empty
  chart** is this case (`StageType.exists_pinned_extension_of_isEmpty`).  The **empty face** is an
  instance of the general statement with `m = 0`.
* **The face must be closed**
  (`StageType.univ_map_mem_faces_of_isSome_restrictFace_extendByLast`): if some stage type
  restricts to `P` along `Fin.castSuccEmb` and has a face along `extendByLast f`, then `f` spans a
  closed face of `P`.
* Every legal scheme carries a legal stage type at every stage, its bottom labelling
  (`Scheme.IsLegal.toStageType`, [Kni26, Proposition 4.3.24] for the domains that are legal
  schemes); in particular the one-point scheme with the bottom rows (`Scheme.onePoint`) is legal
  (`Scheme.isLegal_onePoint`) and gives a legal one-point stage type at every stage.
* The amalgamation corollaries: under the same hypothesis every legal stage type has a legal
  one-point extension (`StageType.exists_extension`, [Kni26, Proposition 4.3.23]), and two legal
  stage types with a common face are faces of one legal stage type (`StageType.exists_amalgam`).

## Placement

`Scheme.IsLegal.toStageType` with `Scheme.IsLegal.isLegal_toStageType` belong in
`VaughtConjecture.Stage.Legal`, and `Scheme.onePoint` with `Scheme.isLegal_onePoint` in
`VaughtConjecture.Stage.LegalExamples`, where they would replace the private `point`.  They are
stated here so that those files are unchanged.

## References

The coatom extension is [Kni26, Corollary 4.3.22], built on the amalgam of
[Kni26, Definition 4.3.1] and its completion of [Kni26, Definition 4.3.14]; the one-point
extension and the existence of types on every domain are [Kni26, Propositions 4.3.23 and 4.3.24];
the one-point scheme with the bottom rows is the last clause of [Kni26, Lemma 4.2.2].
-/

universe u

namespace VaughtConjecture

open Finset

/-! ### Stage types on every legal scheme -/

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n}

/-- The stage type at stage `α` on a legal scheme with every label bottom. -/
def IsLegal.toStageType (hS : S.IsLegal) (α : Ordinal.{u}) : StageType.{u} α n where
  toScheme := S
  label _ := ⊥
  isWellFormed := hS.isWellFormed
  isCoded := hS.isCoded
  isLawful := CellScheme.Rows.isLawful_const_bot
  atStage _ := Label.atStage_bot

/-- **Every legal scheme carries a legal stage type** [Kni26, Proposition 4.3.24]: its bottom
labelling. -/
theorem IsLegal.isLegal_toStageType (hS : S.IsLegal) (α : Ordinal.{u}) :
    (hS.toStageType α).IsLegal :=
  hS

/-- The **one-point scheme**: a single cell of scope `{0}` and grade `1`, the faces `∅` and `{0}`
(the interval plan on `Fin 1`), and the bottom rows. -/
def onePoint : Scheme.{u} 1 where
  card := 1
  toCellScheme := ⟨univ, Geometry.intervalPlan univ, fun _ ↦ univ, fun _ ↦ 1⟩
  rows := CellScheme.Rows.bot _

/-- **The one-point scheme is legal**: the bottom rows are consistent and bountiful, and the only
graded face is `({0}, 1)`, the graded index of its cell. -/
theorem isLegal_onePoint : onePoint.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun _ ↦ by
    simp [onePoint, CellScheme.gradedIndex]⟩⟩
  isCoded _ _ := WithBot.bot_lt_coe _
  isConsistent := CellScheme.Rows.isConsistent_bot
  isBountiful := CellScheme.Rows.isBountiful_bot
  isComplete := fun ⟨C, j⟩ ⟨_, hpos, hle⟩ ↦ ⟨(0 : Fin 1), by
    have hC : #C ≤ 1 := card_le_univ C
    have hC' : C = univ := (card_eq_iff_eq_univ C).mp (by simp only at hpos hle ⊢; simp; omega)
    simp only at hpos hle
    ext <;> simp [CellScheme.gradedIndex, onePoint, hC']
    omega⟩

end Scheme

namespace StageType

variable {α : Ordinal.{u}} {n m k : ℕ}

/-! ### The coatom extension property -/

variable (α) in
/-- The **coatom extension property** at stage `α`: [Kni26, Corollary 4.3.22] without the maximal
full cell, in the arrangement used for pinned extensions.  Any two legal stage types `ta` and `tb`
on `m + 1` points with the same face along `Fin.castSuccEmb`, a closed face, are the faces of one
legal stage type on `m + 2` points along the coatom omitting the last point (`Fin.castSuccEmb`)
and the coatom omitting the point `m` (`extendByLast Fin.castSuccEmb`).

This is an existence statement, proved at every stage `α` that is zero or a limit
(`StageType.hasCoatomExtensions (hα : Order.IsSuccPrelimit α)`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`), by forgetting the apex of
`HasApexCoatomExtensions`.  `exists_pinned_extension` uses nothing about the stage `α`: the
premise of row 6 that the stage is zero or a limit enters only through that proof. -/
def HasCoatomExtensions : Prop :=
  ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m), ta.IsLegal → tb.IsLegal →
    restrictFace Fin.castSuccEmb ta = some p → restrictFace Fin.castSuccEmb tb = some p →
    ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧ restrictFace Fin.castSuccEmb t = some ta ∧
      restrictFace (extendByLast Fin.castSuccEmb) t = some tb

variable (α) in
/-- The **coatom extension property with apex** at stage `α`: [Kni26, Corollary 4.3.22] in full,
in the arrangement used for pinned extensions.  Any two legal stage types `ta` and `tb` on `m + 1`
points with the same face along `Fin.castSuccEmb` are the faces, along `Fin.castSuccEmb` and
`extendByLast Fin.castSuccEmb`, of one legal stage type `t` on `m + 2` points which moreover has a
cell `Ξ` of full scope and full grade `m + 2` carrying the largest label of `t`,
`q(Ξ) = max ran q`.

This is an existence statement, proved at every stage `α` that is zero or a limit
(`StageType.hasApexCoatomExtensions (hα : Order.IsSuccPrelimit α)`, in
`VaughtConjecture.Extension.ProfileTowerCompletion`, from a completion of every seed below the
full grade, `Seed.nonempty_completionBelowFullGrade`), hence at every block stage
`λ_η = ω + ω · η` (`StageType.hasApexCoatomExtensions_blockStage`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`).  The apex is what high-arity dominance
[Kni26, Lemma 4.4.3] uses. -/
def HasApexCoatomExtensions : Prop :=
  ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m), ta.IsLegal → tb.IsLegal →
    restrictFace Fin.castSuccEmb ta = some p → restrictFace Fin.castSuccEmb tb = some p →
    ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧ restrictFace Fin.castSuccEmb t = some ta ∧
      restrictFace (extendByLast Fin.castSuccEmb) t = some tb ∧
      ∃ d, t.toCellScheme.gradedIndex d = (univ, m + 2) ∧ ∀ e, t.label e ≤ t.label d

/-- The coatom extension property with apex implies the coatom extension property: forget the
apex. -/
theorem HasApexCoatomExtensions.hasCoatomExtensions (hext : HasApexCoatomExtensions.{u} α) :
    HasCoatomExtensions.{u} α := fun m ta tb p hta htb hpa hpb ↦
  let ⟨t, ht, hta', htb', _⟩ := hext m ta tb p hta htb hpa hpb
  ⟨t, ht, hta', htb'⟩

/-! ### The face of the whole chart -/

/-- **The face of the whole chart.**  If the face `f` is onto, the coface `d`, reindexed, is a
one-point pinned extension of `P` exact over `f`. -/
theorem exists_pinned_extension_of_surjective {P : StageType.{u} α n} {f : Fin m ↪ Fin n}
    {p : StageType.{u} α m} {d : StageType.{u} α (m + 1)} (hf : Function.Surjective f)
    (hPf : restrictFace f P = some p) (hd : d.IsLegal)
    (hdp : restrictFace Fin.castSuccEmb d = some p) :
    ∃ Q : StageType.{u} α (n + 1), Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P ∧
      restrictFace (extendByLast f) Q = some d := by
  -- The face and its extension are bijections.
  have hbij : Function.Bijective f := ⟨f.injective, hf⟩
  have hbij' : Function.Bijective (extendByLast f) := by
    refine ⟨(extendByLast f).injective, fun y ↦ ?_⟩
    induction y using Fin.lastCases with
    | last => exact ⟨Fin.last m, by simp⟩
    | cast y =>
      obtain ⟨i, rfl⟩ := hf y
      exact ⟨i.castSucc, by simp⟩
  set F := Equiv.ofBijective f hbij
  set E := Equiv.ofBijective (extendByLast f) hbij'
  refine ⟨d.reindex E.symm, hd.reindex _, ?_, ?_⟩
  · -- Old points: `P` is `p` transported along the inverse of the face.
    have he : Fin.castSuccEmb.trans E.symm.toEmbedding = F.symm.toEmbedding.trans Fin.castSuccEmb :=
      Function.Embedding.ext fun i ↦ by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.coe_castSuccEmb]
        rw [Equiv.symm_apply_eq]
        simp only [E, Equiv.ofBijective_apply, extendByLast_castSucc]
        exact congrArg Fin.castSucc (F.apply_symm_apply i).symm
    have hP : p.reindex F.symm = P := by
      have h := map_reindex_restrictFace P f F.symm
      rw [hPf, Option.map_some] at h
      have hid : F.symm.toEmbedding.trans f = Function.Embedding.refl (Fin n) :=
        Function.Embedding.ext fun i ↦ F.apply_symm_apply i
      rw [hid, restrictFace_refl] at h
      exact Option.some_injective _ h
    rw [restrictFace_reindex, he, ← map_reindex_restrictFace, hdp, Option.map_some, hP]
  · -- The new face: `d` itself.
    have hid : (extendByLast f).trans E.symm.toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext fun i ↦ E.symm_apply_apply i
    rw [restrictFace_reindex, hid, restrictFace_refl]

/-- **The empty chart.**  Every legal one-point stage type `d` whose face on no points is the face
of the empty chart `P` is, reindexed, a pinned extension of `P` exact over the empty face. -/
theorem exists_pinned_extension_of_isEmpty {P : StageType.{u} α 0} {p : StageType.{u} α 0}
    {d : StageType.{u} α 1} (hPf : restrictFace (Function.Embedding.refl (Fin 0)) P = some p)
    (hd : d.IsLegal) (hdp : restrictFace Fin.castSuccEmb d = some p) :
    ∃ Q : StageType.{u} α 1, Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P ∧
      restrictFace (extendByLast (Function.Embedding.refl (Fin 0))) Q = some d :=
  exists_pinned_extension_of_surjective (fun y ↦ y.elim0) hPf hd hdp

/-! ### The exact pinned extension -/

/-- **The exact pinned extension from coatom extensions below the arity**: the exact pinned
extension of a legal stage type `P` on `n` points over a closed face `f`, from the coatom
extensions of two legal stage types on `m' + 1` points for `m' < n` only.  One coatom extension is
used for each point of `P` outside the face, at the arity of the face enlarged by the points
already added. -/
theorem exists_pinned_extension_of_lt
    (hext : ∀ m' < n, ∀ (ta tb : StageType.{u} α (m' + 1)) (p : StageType.{u} α m'),
      ta.IsLegal → tb.IsLegal → restrictFace Fin.castSuccEmb ta = some p →
        restrictFace Fin.castSuccEmb tb = some p →
          ∃ t : StageType.{u} α (m' + 2), t.IsLegal ∧ restrictFace Fin.castSuccEmb t = some ta ∧
            restrictFace (extendByLast Fin.castSuccEmb) t = some tb)
    {P : StageType.{u} α n}
    (hP : P.IsLegal) {f : Fin m ↪ Fin n} {p : StageType.{u} α m} {d : StageType.{u} α (m + 1)}
    (hPf : restrictFace f P = some p) (hd : d.IsLegal)
    (hdp : restrictFace Fin.castSuccEmb d = some p) :
    ∃ Q : StageType.{u} α (n + 1), Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P ∧
      restrictFace (extendByLast f) Q = some d := by
  induction hk : n - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    subst hk
    by_cases hsurj : Function.Surjective f
    · exact exists_pinned_extension_of_surjective hsurj hPf hd hdp
    -- A point `x` outside the face whose addition keeps the face closed (accessibility).
    have hfP : univ.map f ∈ P.toCellScheme.faces := ((restrictFace_eq_some_iff P f).mp hPf).1
    have hplan := P.isWellFormed.isWellFormed.isPlan
    rw [P.isWellFormed.ground_eq] at hplan
    have hne : univ.map f ≠ univ := fun he ↦ hsurj fun y ↦ by
      have hy : y ∈ univ.map f := he ▸ mem_univ y
      simpa using hy
    obtain ⟨x, hx, hxP⟩ := hplan.exists_insert_mem hfP hne
    have hx' : x ∉ Set.range f := fun ⟨i, hi⟩ ↦ hx (by simp [← hi])
    set f' := Fin.Embedding.snoc f hx'
    -- `Fin.Embedding.init_snoc`, with `Fin.Embedding.init` unfolded.
    have hff' : Fin.castSuccEmb.trans f' = f := Fin.Embedding.init_snoc f hx'
    have hf'P : univ.map f' ∈ P.toCellScheme.faces := by rwa [Fin.Embedding.univ_map_snoc]
    set p' := P.comap f' hf'P
    have hPf' : restrictFace f' P = some p' := restrictFace_of_mem P f' hf'P
    have hp' : p'.IsLegal := hP.restrictFace f' hPf'
    have hp'p : restrictFace Fin.castSuccEmb p' = some p := by
      rw [restrictFace_trans P f' _ hPf', hff', hPf]
    have hmn : m < n := by
      have hle : m ≤ n := by simpa using Fintype.card_le_of_embedding f
      refine lt_of_le_of_ne hle fun he ↦ hsurj ?_
      exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [he]⟩).2
    -- One coatom extension: amalgamate `p'` and `d` over `p`.
    obtain ⟨t, ht, htp', htd⟩ := hext m hmn p' d p hp' hd hp'p hdp
    -- The remaining points: `t` is a one-point coface of the enlarged face `p'`.
    obtain ⟨Q, hQ, hQP, hQt⟩ := ih (n - (m + 1)) (by omega) hPf' ht htp' rfl
    refine ⟨Q, hQ, hQP, ?_⟩
    rw [← hff', ← extendByLast_trans,
      ← restrictFace_trans Q _ _ hQt, htd]

/-- **The exact pinned extension** (row 6 of the table of Layer 3, 3.4), from the coatom extension
property.  For a legal stage type `P` at stage `α`, a closed face `f` of `P` with restriction `p`,
and a legal one-point coface `d` of `p`, there is a legal one-point pinned extension `Q` of `P`
whose face along `extendByLast f` is exactly `d`.  One coatom extension is used for each point of
`P` outside the face. -/
theorem exists_pinned_extension (hext : HasCoatomExtensions.{u} α) {P : StageType.{u} α n}
    (hP : P.IsLegal) {f : Fin m ↪ Fin n} {p : StageType.{u} α m} {d : StageType.{u} α (m + 1)}
    (hPf : restrictFace f P = some p) (hd : d.IsLegal)
    (hdp : restrictFace Fin.castSuccEmb d = some p) :
    ∃ Q : StageType.{u} α (n + 1), Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P ∧
      restrictFace (extendByLast f) Q = some d :=
  exists_pinned_extension_of_lt (fun m' _ ↦ hext m') hP hPf hd hdp

/-! ### The face must be closed -/

/-- **The face must be closed.**  If a stage type `Q` restricts to `P` along `Fin.castSuccEmb`
and has a face along `extendByLast f`, then `f` spans a closed face of `P`. -/
theorem univ_map_mem_faces_of_isSome_restrictFace_extendByLast {Q : StageType.{u} α (n + 1)}
    {P : StageType.{u} α n} {f : Fin m ↪ Fin n} (hQP : restrictFace Fin.castSuccEmb Q = some P)
    (hQf : (restrictFace (extendByLast f) Q).isSome) : univ.map f ∈ P.toCellScheme.faces := by
  obtain ⟨hc, rfl⟩ := (restrictFace_eq_some_iff Q _).mp hQP
  have he := (isSome_restrictFace_iff Q _).mp hQf
  have hplan := Q.isWellFormed.isWellFormed.isPlan
  have hi := hplan.infClosed hc he
  have hmeet : univ.map Fin.castSuccEmb ⊓ univ.map (extendByLast f) =
      (univ.map f).map Fin.castSuccEmb := by
    rw [inf_eq_inter, univ_map_extendByLast, inter_insert_of_notMem (by simp),
      inter_eq_right.mpr (map_subset_map.mpr (subset_univ _))]
  rw [mem_coe, hmeet] at hi
  exact (Scheme.mem_comap_faces _ _).mpr hi

/-! ### Amalgamation -/

/-- **One-point extension** [Kni26, Proposition 4.3.23], from the coatom extension property:
every legal stage type at stage `α` is the face along `Fin.castSuccEmb` of a legal stage type on
one more point.  This is the exact pinned extension over the empty face, with the new point
carrying the legal one-point stage type of the one-point scheme (`Scheme.isLegal_onePoint`); any
other legal one-point stage type can be prescribed there by `exists_pinned_extension`. -/
theorem exists_extension (hext : HasCoatomExtensions.{u} α) {P : StageType.{u} α n}
    (hP : P.IsLegal) :
    ∃ Q : StageType.{u} α (n + 1), Q.IsLegal ∧ restrictFace Fin.castSuccEmb Q = some P := by
  set d := Scheme.isLegal_onePoint.{u}.toStageType α
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    (P.isSome_restrictFace_of_zero (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n))
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (d.isSome_restrictFace_of_zero Fin.castSuccEmb)
  obtain ⟨Q, hQ, hQP, -⟩ := exists_pinned_extension hext hP hp
    (Scheme.isLegal_onePoint.isLegal_toStageType α) (hp'.trans (congrArg some (eq_of_zero p' p)))
  exact ⟨Q, hQ, hQP⟩

variable {N : ℕ} in
/-- **Padding**: under the coatom extension property, every legal stage type on `k` points is the
face along `Fin.castLEEmb` of a legal stage type on any `N ≥ k` points. -/
theorem exists_isLegal_restrictFace_castLEEmb (hext : HasCoatomExtensions.{u} α)
    {P : StageType.{u} α k} (hP : P.IsLegal) (hkN : k ≤ N) :
    ∃ Q : StageType.{u} α N, Q.IsLegal ∧ restrictFace (Fin.castLEEmb hkN) Q = some P := by
  induction N, hkN using Nat.le_induction with
  | base =>
    refine ⟨P, hP, ?_⟩
    rw [show Fin.castLEEmb (le_refl k) = Function.Embedding.refl _ from
      Function.Embedding.ext fun _ ↦ Fin.ext rfl]
    exact restrictFace_refl P
  | succ N hkN ih =>
    obtain ⟨Q, hQ, hQP⟩ := ih
    obtain ⟨Q', hQ', hQ'Q⟩ := exists_extension hext hQ
    refine ⟨Q', hQ', ?_⟩
    rw [show Fin.castLEEmb (hkN.trans (Nat.le_succ N)) =
        (Fin.castLEEmb hkN).trans Fin.castSuccEmb from Function.Embedding.ext fun _ ↦ Fin.ext rfl,
      ← restrictFace_trans _ _ _ hQ'Q]
    exact hQP

/-- **Amalgamation over a common face**, from the coatom extension property: two legal stage types
`P` and `R` whose faces along `f` and `g` are the same stage type `p` are the faces of one legal
stage type, along embeddings `i` and `j` with `i ∘ f = j ∘ g`.  The points of `R` outside the face
are added one at a time, each by an exact pinned extension. -/
theorem exists_amalgam (hext : HasCoatomExtensions.{u} α) {P : StageType.{u} α n}
    {R : StageType.{u} α k} (hP : P.IsLegal) (hR : R.IsLegal) {f : Fin m ↪ Fin n}
    {g : Fin m ↪ Fin k} {p : StageType.{u} α m} (hPf : restrictFace f P = some p)
    (hRg : restrictFace g R = some p) :
    ∃ (N : ℕ) (Q : StageType.{u} α N) (i : Fin n ↪ Fin N) (j : Fin k ↪ Fin N), Q.IsLegal ∧
      restrictFace i Q = some P ∧ restrictFace j Q = some R ∧ f.trans i = g.trans j := by
  induction hk : k - m using Nat.strong_induction_on generalizing n m P f with
  | _ l ih =>
    subst hk
    by_cases hsurj : Function.Surjective g
    · -- `R` is its face `p`, transported along the inverse of `g`.
      set G := Equiv.ofBijective g ⟨g.injective, hsurj⟩
      have hRp : p.reindex G.symm = R := by
        have h := map_reindex_restrictFace R g G.symm
        rw [hRg, Option.map_some] at h
        have hid : G.symm.toEmbedding.trans g = Function.Embedding.refl (Fin k) :=
          Function.Embedding.ext fun i ↦ G.apply_symm_apply i
        rw [hid, restrictFace_refl] at h
        exact Option.some_injective _ h
      refine ⟨n, P, Function.Embedding.refl _, G.symm.toEmbedding.trans f, hP, restrictFace_refl P,
        ?_, ?_⟩
      · rw [← map_reindex_restrictFace, hPf, Option.map_some, hRp]
      · exact Function.Embedding.ext fun i ↦ congrArg f (G.symm_apply_apply i).symm
    -- A point `x` of `R` outside the face whose addition keeps the face closed.
    have hgR : univ.map g ∈ R.toCellScheme.faces := ((restrictFace_eq_some_iff R g).mp hRg).1
    have hplan := R.isWellFormed.isWellFormed.isPlan
    rw [R.isWellFormed.ground_eq] at hplan
    have hne : univ.map g ≠ univ := fun he ↦ hsurj fun y ↦ by
      have hy : y ∈ univ.map g := he ▸ mem_univ y
      simpa using hy
    obtain ⟨x, hx, hxR⟩ := hplan.exists_insert_mem hgR hne
    have hx' : x ∉ Set.range g := fun ⟨i, hi⟩ ↦ hx (by simp [← hi])
    set g' := Fin.Embedding.snoc g hx'
    -- `Fin.Embedding.init_snoc`, with `Fin.Embedding.init` unfolded.
    have hgg' : Fin.castSuccEmb.trans g' = g := Fin.Embedding.init_snoc g hx'
    have hg'R : univ.map g' ∈ R.toCellScheme.faces := by rwa [Fin.Embedding.univ_map_snoc]
    have hRg' : restrictFace g' R = some (R.comap g' hg'R) := restrictFace_of_mem R g' hg'R
    have hp'p : restrictFace Fin.castSuccEmb (R.comap g' hg'R) = some p := by
      rw [restrictFace_trans R g' _ hRg', hgg', hRg]
    -- Extend `P` over its face `f` by the enlarged face of `R`.
    obtain ⟨P', hP', hP'P, hP'f⟩ :=
      exists_pinned_extension hext hP hPf (hR.restrictFace g' hRg') hp'p
    have hmk : m < k := by
      have hle : m ≤ k := by simpa using Fintype.card_le_of_embedding g
      refine lt_of_le_of_ne hle fun he ↦ hsurj ?_
      exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [he]⟩).2
    obtain ⟨N, Q, i', j, hQ, hQP', hQR, hij⟩ :=
      ih (k - (m + 1)) (by omega) hP' hP'f hRg' rfl
    refine ⟨N, Q, Fin.castSuccEmb.trans i', j, hQ, ?_, hQR, ?_⟩
    · rw [← restrictFace_trans Q i' _ hQP', hP'P]
    · have h := congrArg (Fin.castSuccEmb.trans ·) hij
      rw [← Function.Embedding.trans_assoc, ← Function.Embedding.trans_assoc,
        castSuccEmb_trans_extendByLast, hgg'] at h
      rw [← h, Function.Embedding.trans_assoc]

end StageType

/-! ### The cells of a pinned extension -/

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ}

/-- **The root of a pinned extension**: in a one-point extension `D` of `t'` whose face along
`extendByLast h` is `d`, the cells of the common face `t` (the face of `t'` along `h` and of `d`
along the initial segment) are the same cells of `D`, reached through `t'` or through `d`. -/
theorem faceCell_faceCell {n' : ℕ} {D : StageType.{u} α (k + 1)} {t' : StageType.{u} α k}
    {h : Fin n' ↪ Fin k} {t : StageType.{u} α n'} {d : StageType.{u} α (n' + 1)}
    (h₁ : restrictFace Fin.castSuccEmb D = some t') (h₂ : restrictFace (extendByLast h) D = some d)
    (ht : restrictFace h t' = some t) (hd : restrictFace Fin.castSuccEmb d = some t)
    (i : Fin t.card) : faceCell h₁ (faceCell ht i) = faceCell h₂ (faceCell hd i) := by
  obtain ⟨hf₁, rfl⟩ := (restrictFace_eq_some_iff D _).mp h₁
  obtain ⟨hf₂, rfl⟩ := (restrictFace_eq_some_iff D _).mp h₂
  -- `faceCell` unfolds to the cell maps of the two composite faces
  change D.toScheme.cellMap _ ((D.toScheme.comap Fin.castSuccEmb).cellMap h _) =
    D.toScheme.cellMap _ ((D.toScheme.comap (extendByLast h)).cellMap Fin.castSuccEmb _)
  refine (Scheme.cellMap_cellMap _ _ (j := Fin.cast (congrArg Scheme.card
    (D.toScheme.comap_comap _ _)) _) rfl).trans ((Scheme.cellMap_congr
      (castSuccEmb_trans_extendByLast h).symm ?_).trans
    (Scheme.cellMap_cellMap _ _ (j := Fin.cast (congrArg Scheme.card
      (D.toScheme.comap_comap _ _)) _) rfl).symm)
  rfl

/-- The last point lies in the scope of a cell of the face along `extendByLast h` exactly when the
last point lies in its scope in the face. -/
theorem last_mem_scope_faceCell_iff {D : StageType.{u} α (k + 1)} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (h₂ : restrictFace (extendByLast h) D = some d)
    (j : Fin d.card) :
    Fin.last k ∈ D.toCellScheme.scope (faceCell h₂ j) ↔ Fin.last n ∈ d.toCellScheme.scope j := by
  rw [scope_faceCell, mem_map, ← extendByLast_last h]
  exact ⟨fun ⟨y, hy, hye⟩ ↦ (extendByLast h).injective hye ▸ hy, fun hy ↦ ⟨_, hy, rfl⟩⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.CoatomAmalgam
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fintype.Sort
-- import VaughtConjecture.Extension.CoatomScheme
-- import VaughtConjecture.Stage.Legal

/-!
# The amalgam of two coatom stage types, with its literal faces

Roadmap, Layer 3 (the coatom extension construction: the constructed finite object as data, and
its literal ordered face-map restrictions); semantic contract, items 2–4.

The amalgamated cell scheme of `VaughtConjecture.Extension.CoatomScheme` has the cells of the
merge of the two given cell chains.  Enumerating them in the merged order (`Coatom.amalgamEnum`)
gives a scheme on `m + 2` points (`Coatom.amalgam h`), whose restrictions to the two coatoms are
**literally** the two given schemes, cells in the same order and rows included
(`Coatom.comap_left_amalgam`, `Coatom.comap_right_amalgam`).

For stage types `ta` and `tb` on `m + 1` points with the same face `p` along `Fin.castSuccEmb`,
the labels of `ta` and `tb` glue to a lawful labelling of the amalgam, since every cell lies on one
of the two coatoms.  This gives the stage type `Coatom.amalgamType hta htb` on `m + 2` points
whose faces along `Fin.castSuccEmb` and `extendByLast Fin.castSuccEmb` are literally `ta` and `tb`,
labels included (`Coatom.restrictFace_left_amalgamType`, `Coatom.restrictFace_right_amalgamType`).
When `ta` and `tb` are legal, its rows are consistent and bountiful [Kni26, Lemma 4.3.2]
(`Coatom.isConsistent_amalgamType`, `Coatom.isBountiful_amalgamType`) and every graded face other
than those of full scope is the graded index of a cell (`Coatom.exists_gradedIndex_eq_amalgamType`):
the amalgam is complete except at the full face, where it has no cell, so it is not complete and
not legal (`Coatom.not_isComplete_amalgamType`, `Coatom.not_isLegal_amalgamType`).  Adding cells of
full scope, and labels for them, is the completion of [Kni26, Definition 4.3.14], not constructed
here; the coatom extension properties `StageType.HasApexCoatomExtensions` and
`StageType.HasCoatomExtensions` of `VaughtConjecture.Extension.PinnedExtension` ask for such a
completion.

## Placement

`StageType.label_eq_of_eq` belongs in `VaughtConjecture.Stage.Basic`, beside `StageType.ext`.  It
is stated here so that that file is unchanged.

## References

The amalgam is [Kni26, Definition 4.3.1] and its consistency and bountifulness are
[Kni26, Lemma 4.3.2].
-/

universe u

namespace VaughtConjecture.Coatom

open Finset Label

variable {m : ℕ} {Sa Sb : Scheme.{u} (m + 1)} (h : Sa.comap (face m) = Sb.comap (face m))

/-! ### The amalgamated scheme on `m + 2` points -/

variable (Sa Sb) in
/-- The number of cells of the amalgam. -/
noncomputable def amalgamCard : ℕ := Sa.card + (Sb.card - (Sa.comap (face m)).card)

/-- The cells of the amalgam, enumerated in the merged order. -/
noncomputable def amalgamEnum : Fin (amalgamCard Sa Sb) ≃o AmalgamCell h :=
  Fintype.orderIsoFinOfCardEq (AmalgamCell h) (Merge.card _ _)

/-- The **amalgamated scheme** of two coatom schemes, on `m + 2` points [Kni26, Definition 4.3.1]:
the amalgamated cell scheme with its cells enumerated in the merged order. -/
noncomputable def amalgam : Scheme.{u} (m + 2) where
  card := amalgamCard Sa Sb
  toCellScheme := (amalgamCellScheme h).reindex (amalgamEnum h).toEquiv
  rows := (amalgamRows h).comap
    (CellScheme.IsLowerEmbedding.reindex (amalgamCellScheme h) (amalgamEnum h).toEquiv)

/-- The amalgamated scheme has `amalgamCard Sa Sb` cells. -/
@[simp] theorem amalgam_card : (amalgam h).card = amalgamCard Sa Sb := rfl

/-- The ground set of the amalgamated scheme is all of `Fin (m + 2)`. -/
@[simp] theorem amalgam_ground : (amalgam h).toCellScheme.ground = univ := rfl

/-- The faces of the amalgamated scheme are those of the amalgamated cell scheme. -/
@[simp] theorem amalgam_faces : (amalgam h).toCellScheme.faces = amalgamFaces Sa Sb := rfl

/-- The scope of a cell of the amalgamated scheme is the scope of the enumerated cell. -/
@[simp] theorem amalgam_scope (d : Fin (amalgam h).card) :
    (amalgam h).toCellScheme.scope d = (amalgamCellScheme h).scope (amalgamEnum h d) := rfl

/-- The grade of a cell of the amalgamated scheme is the grade of the enumerated cell. -/
@[simp] theorem amalgam_grade (d : Fin (amalgam h).card) :
    (amalgam h).toCellScheme.grade d = (amalgamCellScheme h).grade (amalgamEnum h d) := rfl

/-- A row of the amalgamated scheme is the row of the enumerated cell in the amalgam. -/
theorem amalgam_row (s : Fin (amalgam h).card)
    (t : (amalgam h).toCellScheme.below ((amalgam h).toCellScheme.gradedIndex s)) :
    (amalgam h).rows.row s t = (amalgamRows h).row (amalgamEnum h s) ⟨amalgamEnum h t.1, t.2⟩ :=
  rfl

/-- The amalgamated scheme is well formed. -/
theorem isWellFormed_amalgam (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    (hf : univ.map (face m) ∈ Sa.toCellScheme.faces) : (amalgam h).IsWellFormed where
  ground_eq := rfl
  isWellFormed := (isWellFormed_amalgamCellScheme h hSa hSb hf).reindex _

/-- The rows of the amalgamated scheme are coded. -/
theorem isCoded_amalgam (hSa : Sa.IsCoded) (hSb : Sb.IsCoded) : (amalgam h).IsCoded :=
  fun s _ ↦ isCoded_amalgamRows h hSa hSb (amalgamEnum h s) _

/-- The rows of the amalgamated scheme are consistent. -/
theorem isConsistent_amalgam (hSa : Sa.rows.IsConsistent) (hSb : Sb.rows.IsConsistent) :
    (amalgam h).rows.IsConsistent :=
  (isConsistent_amalgamRows h hSa hSb).comap (CellScheme.IsLowerEmbedding.reindex _ _)

/-- **The rows of the amalgamated scheme are bountiful** [Kni26, Lemma 4.3.2]. -/
theorem isBountiful_amalgam (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed)
    (hf : univ.map (face m) ∈ Sa.toCellScheme.faces) (hSaB : Sa.rows.IsBountiful)
    (hSbB : Sb.rows.IsBountiful) : (amalgam h).rows.IsBountiful :=
  (isBountiful_amalgamRows h hSa hSb hf hSaB hSbB).reindex _

/-- No cell of the amalgamated scheme has the full scope. -/
theorem amalgam_scope_ne_univ (d : Fin (amalgam h).card) :
    (amalgam h).toCellScheme.scope d ≠ univ :=
  amalgamCellScheme_scope_ne_univ h _

/-- Every graded face of the amalgamated scheme other than those of full scope is the graded index
of a cell, when the given schemes are complete. -/
theorem exists_gradedIndex_eq_amalgam (hSaC : Sa.toCellScheme.IsComplete)
    (hSbC : Sb.toCellScheme.IsComplete) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ (amalgam h).toCellScheme.gradedFaces) (hne : X.1 ≠ univ) :
    ∃ d, (amalgam h).toCellScheme.gradedIndex d = X := by
  obtain ⟨x, hx⟩ := exists_gradedIndex_eq_amalgamCellScheme h hSaC hSbC hX hne
  -- The graded index of a cell of `amalgam h` is that of its enumerated cell, by definition.
  exact ⟨(amalgamEnum h).symm x,
    (congrArg (amalgamCellScheme h).gradedIndex ((amalgamEnum h).apply_symm_apply x)).trans hx⟩

/-! ### The literal faces -/

/-- The position in the amalgam of a cell of `Sa`. -/
noncomputable def posLeft (i : Fin Sa.card) : Fin (amalgam h).card :=
  (amalgamEnum h).symm (.inl i)

/-- The position in the amalgam of a cell of `Sb`. -/
noncomputable def posRight (j : Fin Sb.card) : Fin (amalgam h).card :=
  (amalgamEnum h).symm (Merge.rightFun _ _ j)

/-- The positions of the cells of `Sa` in the amalgam increase with the cells. -/
theorem strictMono_posLeft : StrictMono (posLeft h) :=
  (amalgamEnum h).symm.strictMono.comp (Merge.left _ (overlap h)).strictMono

/-- The positions of the cells of `Sb` in the amalgam increase with the cells. -/
theorem strictMono_posRight : StrictMono (posRight h) :=
  (amalgamEnum h).symm.strictMono.comp (Merge.right _ (overlap h)).strictMono

/-- The cell of the amalgam at the position of a cell of `Sa` is that cell. -/
@[simp] theorem amalgamEnum_posLeft (i : Fin Sa.card) :
    amalgamEnum h (posLeft h i) = .inl i :=
  (amalgamEnum h).apply_symm_apply _

/-- The cell of the amalgam at the position of a cell of `Sb` is the image of that cell. -/
@[simp] theorem amalgamEnum_posRight (j : Fin Sb.card) :
    amalgamEnum h (posRight h j) = Merge.rightFun _ _ j :=
  (amalgamEnum h).apply_symm_apply _

/-- The cells of the amalgam visible through the first coatom are the cells of `Sa`. -/
theorem mem_range_posLeft_iff (d : Fin (amalgam h).card) :
    d ∈ Set.range (posLeft h) ↔ d ∈ (amalgam h).visibleCells (left m) := by
  rw [Scheme.visibleCells, mem_filter, amalgam_scope]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [amalgamEnum_posLeft, amalgamScope_inl]
    exact map_subset_map.mpr (subset_univ _)
  · intro hd
    obtain ⟨i, hi⟩ := exists_eq_inl_of_scope_subset h hd
    refine ⟨i, ?_⟩
    rw [posLeft, ← hi]
    exact (amalgamEnum h).symm_apply_apply d

/-- The cells of the amalgam visible through the second coatom are the cells of `Sb`. -/
theorem mem_range_posRight_iff (d : Fin (amalgam h).card) :
    d ∈ Set.range (posRight h) ↔ d ∈ (amalgam h).visibleCells (right m) := by
  rw [Scheme.visibleCells, mem_filter, amalgam_scope]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    rw [amalgamEnum_posRight, amalgamScope_right]
    exact map_subset_map.mpr (subset_univ _)
  · intro hd
    obtain ⟨j, hj⟩ := mem_range_right_of_scope_subset h hd
    refine ⟨j, ?_⟩
    rw [posRight, hj]
    exact (amalgamEnum h).symm_apply_apply d

/-- The enumeration of the cells visible through the first coatom is `posLeft`. -/
theorem cellMap_left_eq {i : Fin Sa.card} {k : Fin ((amalgam h).comap (left m)).card}
    (hik : (i : ℕ) = k) : (amalgam h).cellMap (left m) k = posLeft h i :=
  ((amalgam h).cellMap_eq_of_strictMono (left m) (strictMono_posLeft h)
    (mem_range_posLeft_iff h) hik).symm

/-- The enumeration of the cells visible through the second coatom is `posRight`. -/
theorem cellMap_right_eq {j : Fin Sb.card} {k : Fin ((amalgam h).comap (right m)).card}
    (hjk : (j : ℕ) = k) : (amalgam h).cellMap (right m) k = posRight h j :=
  ((amalgam h).cellMap_eq_of_strictMono (right m) (strictMono_posRight h)
    (mem_range_posRight_iff h) hjk).symm

/-- **The restriction of the amalgam to the first coatom is `Sa`**, literally. -/
theorem comap_left_amalgam (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed) :
    (amalgam h).comap (left m) = Sa := by
  have hcard : ((amalgam h).comap (left m)).card = Sa.card :=
    (amalgam h).card_visibleCells_eq_of_strictMono (left m) (strictMono_posLeft h)
      (mem_range_posLeft_iff h)
  refine Scheme.ext hcard ?_ ?_ (fun k i hki ↦ ?_) (fun k i hki ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
  · rw [Scheme.comap_ground, amalgam_ground, preimage_univ, hSa.ground_eq]
  · ext C
    rw [Scheme.mem_comap_faces, amalgam_faces, map_left_mem_amalgamFaces_iff h hSa hSb]
  · rw [Scheme.comap_scope, cellMap_left_eq h hki.symm, amalgam_scope, amalgamEnum_posLeft,
      amalgamScope_inl, preimage_map]
  · rw [Scheme.comap_grade, cellMap_left_eq h hki.symm, amalgam_grade, amalgamEnum_posLeft]
    rfl
  · rw [Scheme.comap_row, amalgam_row]
    have hs' : amalgamEnum h ((amalgam h).cellMap (left m) s) = .inl s' := by
      rw [cellMap_left_eq h hs.symm, amalgamEnum_posLeft]
    have ht' : amalgamEnum h ((amalgam h).cellMap (left m) t.1) = .inl t'.1 := by
      rw [cellMap_left_eq h ht.symm, amalgamEnum_posLeft]
    rw [CellScheme.Rows.row_congr (amalgamRows h) hs'
      (t' := ⟨.inl t'.1, (CellScheme.mem_below _).mpr
        (((isLowerEmbedding_left h).le_iff _ _).mpr t'.2)⟩) ht', amalgamRows_inl_inl]

/-- **The restriction of the amalgam to the second coatom is `Sb`**, literally. -/
theorem comap_right_amalgam (hSa : Sa.IsWellFormed) (hSb : Sb.IsWellFormed) :
    (amalgam h).comap (right m) = Sb := by
  have hcard : ((amalgam h).comap (right m)).card = Sb.card :=
    (amalgam h).card_visibleCells_eq_of_strictMono (right m) (strictMono_posRight h)
      (mem_range_posRight_iff h)
  refine Scheme.ext hcard ?_ ?_ (fun k j hkj ↦ ?_) (fun k j hkj ↦ ?_) (fun s s' t t' hs ht ↦ ?_)
  · rw [Scheme.comap_ground, amalgam_ground, preimage_univ, hSb.ground_eq]
  · ext C
    rw [Scheme.mem_comap_faces, amalgam_faces, map_right_mem_amalgamFaces_iff h hSa]
  · rw [Scheme.comap_scope, cellMap_right_eq h hkj.symm, amalgam_scope, amalgamEnum_posRight,
      amalgamScope_right, preimage_map]
  · rw [Scheme.comap_grade, cellMap_right_eq h hkj.symm, amalgam_grade, amalgamEnum_posRight,
      amalgamGrade_right]
  · rw [Scheme.comap_row, amalgam_row]
    have hs' : amalgamEnum h ((amalgam h).cellMap (right m) s) = Merge.rightFun _ _ s' := by
      rw [cellMap_right_eq h hs.symm, amalgamEnum_posRight]
    have ht' : amalgamEnum h ((amalgam h).cellMap (right m) t.1) = Merge.rightFun _ _ t'.1 := by
      rw [cellMap_right_eq h ht.symm, amalgamEnum_posRight]
    have hrow := congrArg (fun R ↦ R.row s' t') (comap_amalgamRows_right h)
    simp only [CellScheme.Rows.comap_row] at hrow
    rw [← hrow]
    exact CellScheme.Rows.row_congr _ hs' ht'

/-! ### The amalgam of two coatom stage types -/

section StageType

variable {α : Ordinal.{u}}

/-- Equal stage types have equal labels at corresponding cells. -/
theorem _root_.VaughtConjecture.StageType.label_eq_of_eq {n : ℕ} {t t' : StageType.{u} α n}
    (he : t = t') (i : Fin t.card) :
    t.label i = t'.label (Fin.cast (congrArg (fun t ↦ t.card) he) i) := by
  subst he
  rfl

variable {ta tb : StageType.{u} α (m + 1)} {p : StageType.{u} α m}
  (hta : StageType.restrictFace (face m) ta = some p)
  (htb : StageType.restrictFace (face m) tb = some p)

include hta htb in
/-- Two stage types with the same face along the common face have the same restricted scheme
there. -/
theorem comap_eq_of_restrictFace : ta.toScheme.comap (face m) = tb.toScheme.comap (face m) := by
  obtain ⟨hfa, hpa⟩ := (StageType.restrictFace_eq_some_iff ta (face m)).mp hta
  obtain ⟨hfb, hpb⟩ := (StageType.restrictFace_eq_some_iff tb (face m)).mp htb
  rw [← StageType.comap_toScheme ta (face m) hfa, hpa, ← hpb, StageType.comap_toScheme]

/-- The labels of the amalgam: the labels of `ta` and of `tb`. -/
def amalgamLabel : AmalgamCell (comap_eq_of_restrictFace hta htb) → Label.{u}
  | .inl i => ta.label i
  | .inr j _ => tb.label j

/-- Corresponding cells of the common face have the same label. -/
theorem label_overlap (t : Fin (ta.toScheme.comap (face m)).card) :
    ta.label (ta.cellMap (face m) t) = tb.label (overlap (comap_eq_of_restrictFace hta htb) t) := by
  obtain ⟨hfa, hpa⟩ := (StageType.restrictFace_eq_some_iff ta (face m)).mp hta
  obtain ⟨hfb, hpb⟩ := (StageType.restrictFace_eq_some_iff tb (face m)).mp htb
  exact StageType.label_eq_of_eq (hpa.trans hpb.symm) t

/-- The label of a cell of `tb` in the amalgam is its label in `tb`. -/
theorem amalgamLabel_rightFun (j : Fin tb.card) :
    amalgamLabel hta htb (Merge.rightFun _ _ j) = tb.label j := by
  by_cases hj : j ∈ Set.range (overlap (comap_eq_of_restrictFace hta htb))
  · obtain ⟨t, rfl⟩ := hj
    rw [Merge.rightFun_eb]
    exact label_overlap hta htb t
  · rw [Merge.rightFun_of_notMem _ _ hj]
    rfl

/-- The labels of the amalgam occur at stage `α`. -/
theorem atStage_amalgamLabel (x : AmalgamCell (comap_eq_of_restrictFace hta htb)) :
    AtStage α (amalgamLabel hta htb x) := by
  rcases x with i | ⟨j, hj⟩
  · exact ta.atStage i
  · exact tb.atStage j

include hta in
/-- The common face is closed in `ta`. -/
theorem univ_map_face_mem : univ.map (face m) ∈ ta.toCellScheme.faces :=
  ((StageType.restrictFace_eq_some_iff ta (face m)).mp hta).1

/-- **The labels of `ta` and `tb` glue to a lawful labelling of the amalgam**: every cell lies on
one of the two coatoms, where the labelling is that of `ta` or of `tb`. -/
theorem isLawful_amalgamLabel :
    (amalgamRows (comap_eq_of_restrictFace hta htb)).IsLawful (amalgamLabel hta htb) := by
  set hS := comap_eq_of_restrictFace hta htb
  have hD := isWellFormed_amalgamCellScheme hS ta.isWellFormed tb.isWellFormed
    (univ_map_face_mem hta)
  have hU : (amalgamRows hS).IsLawfulBelow
      (Prod.map (Finset.map (left m)) id ((univ : Finset (Fin (m + 1))), m + 1))
      (fun d ↦ amalgamLabel hta htb d) := by
    refine (CellScheme.Rows.isLawfulBelow_comap_iff (isLowerEmbedding_left hS)
      (image_left_below hS _)).mp ?_
    rw [comap_amalgamRows_left]
    exact ta.isLawful.isLawfulBelow _
  have hV : (amalgamRows hS).IsLawfulBelow
      (Prod.map (Finset.map (right m)) id ((univ : Finset (Fin (m + 1))), m + 1))
      (fun d ↦ amalgamLabel hta htb d) := by
    refine (CellScheme.Rows.isLawfulBelow_comap_iff (isLowerEmbedding_right hS)
      (image_right_below hS _)).mp ?_
    rw [comap_amalgamRows_right]
    convert tb.isLawful.isLawfulBelow ((univ : Finset (Fin (m + 1))), m + 1) using 1
    funext x
    exact amalgamLabel_rightFun hta htb x.1
  have hgrade (d : AmalgamCell hS) : (amalgamCellScheme hS).grade d ≤ m + 1 := by
    rcases d with i | ⟨j, hj⟩
    · exact (ta.isWellFormed.isWellFormed.grade_le_card i).trans
        ((card_le_univ _).trans (by simp))
    · exact (tb.isWellFormed.isWellFormed.grade_le_card j).trans
        ((card_le_univ _).trans (by simp))
  have hY : (amalgamRows hS).IsLawfulBelow ((univ : Finset (Fin (m + 2))), m + 2)
      (fun d ↦ amalgamLabel hta htb d) := by
    refine CellScheme.Rows.IsLawfulBelow.glue hU hV fun d _ ↦ ?_
    rcases d with i | ⟨j, hj⟩
    · exact Or.inl ⟨map_subset_map.mpr (subset_univ _), hgrade (.inl i)⟩
    · exact Or.inr ⟨map_subset_map.mpr (subset_univ _), hgrade (.inr j hj)⟩
  exact hY.isLawful fun d ↦ ⟨subset_univ _, (hgrade d).trans (Nat.le_succ _)⟩

/-- **The amalgam of two coatom stage types** [Kni26, Definition 4.3.1]: a stage type on `m + 2`
points whose faces along the two coatoms are `ta` and `tb`, labels included. -/
noncomputable def amalgamType : StageType.{u} α (m + 2) where
  toScheme := amalgam (comap_eq_of_restrictFace hta htb)
  label := amalgamLabel hta htb ∘ amalgamEnum (comap_eq_of_restrictFace hta htb)
  isWellFormed := isWellFormed_amalgam _ ta.isWellFormed tb.isWellFormed (univ_map_face_mem hta)
  isCoded := isCoded_amalgam _ ta.isCoded tb.isCoded
  isLawful :=
    (CellScheme.Rows.isLawful_comap_equiv_iff (CellScheme.IsLowerEmbedding.reindex _ _)).mpr
      (isLawful_amalgamLabel hta htb)
  atStage _ := atStage_amalgamLabel hta htb _

/-- The first coatom is a closed face of the amalgam. -/
theorem univ_map_left_mem_amalgamType :
    univ.map (left m) ∈ (amalgamType hta htb).toCellScheme.faces :=
  mem_insert_of_mem (mem_union_left _ (mem_map_of_mem _ ta.univ_mem_faces))

/-- The second coatom is a closed face of the amalgam. -/
theorem univ_map_right_mem_amalgamType :
    univ.map (right m) ∈ (amalgamType hta htb).toCellScheme.faces :=
  mem_insert_of_mem (mem_union_right _ (mem_map_of_mem _ tb.univ_mem_faces))

/-- **The face of the amalgam along `Fin.castSuccEmb` is `ta`**, literally, labels included. -/
theorem restrictFace_left_amalgamType :
    StageType.restrictFace Fin.castSuccEmb (amalgamType hta htb) = some ta := by
  rw [StageType.restrictFace_of_mem _ _ (univ_map_left_mem_amalgamType hta htb)]
  refine congrArg some (StageType.ext (comap_left_amalgam _ ta.isWellFormed tb.isWellFormed)
    fun k i hki ↦ ?_)
  rw [StageType.comap_label]
  -- The label of `amalgamType` is `amalgamLabel` of the enumerated cell, and its cells are those
  -- of its scheme `amalgam`: both by definition.
  change amalgamLabel hta htb (amalgamEnum _ ((amalgam _).cellMap (left m) k)) = _
  rw [cellMap_left_eq _ hki.symm, amalgamEnum_posLeft]
  rfl

/-- **The face of the amalgam along `extendByLast Fin.castSuccEmb` is `tb`**, literally, labels
included. -/
theorem restrictFace_right_amalgamType :
    StageType.restrictFace (extendByLast Fin.castSuccEmb) (amalgamType hta htb) = some tb := by
  rw [StageType.restrictFace_of_mem _ _ (univ_map_right_mem_amalgamType hta htb)]
  refine congrArg some (StageType.ext (comap_right_amalgam _ ta.isWellFormed tb.isWellFormed)
    fun k j hkj ↦ ?_)
  rw [StageType.comap_label]
  -- As for the first coatom: unfold the label and the cells of `amalgamType`.
  change amalgamLabel hta htb (amalgamEnum _ ((amalgam _).cellMap (right m) k)) = _
  rw [cellMap_right_eq _ hkj.symm, amalgamEnum_posRight]
  exact amalgamLabel_rightFun hta htb j

/-- The rows of the amalgam of two legal stage types are consistent. -/
theorem isConsistent_amalgamType (hla : ta.IsLegal) (hlb : tb.IsLegal) :
    (amalgamType hta htb).rows.IsConsistent :=
  isConsistent_amalgam _ hla.isConsistent hlb.isConsistent

/-- **The rows of the amalgam of two legal stage types are bountiful** [Kni26, Lemma 4.3.2]. -/
theorem isBountiful_amalgamType (hla : ta.IsLegal) (hlb : tb.IsLegal) :
    (amalgamType hta htb).rows.IsBountiful :=
  isBountiful_amalgam _ ta.isWellFormed tb.isWellFormed (univ_map_face_mem hta)
    hla.isBountiful hlb.isBountiful

/-- Every graded face of the amalgam of two legal stage types other than those of full scope is
the graded index of a cell. -/
theorem exists_gradedIndex_eq_amalgamType (hla : ta.IsLegal) (hlb : tb.IsLegal)
    {X : Finset (Fin (m + 2)) × ℕ} (hX : X ∈ (amalgamType hta htb).toCellScheme.gradedFaces)
    (hne : X.1 ≠ univ) : ∃ d, (amalgamType hta htb).toCellScheme.gradedIndex d = X :=
  exists_gradedIndex_eq_amalgam _ hla.isComplete hlb.isComplete hX hne

/-- No cell of the amalgam has the full scope; in particular the amalgam is not complete, and
hence not legal. -/
theorem amalgamType_scope_ne_univ (d : Fin (amalgamType hta htb).card) :
    (amalgamType hta htb).toCellScheme.scope d ≠ univ :=
  amalgam_scope_ne_univ _ d

/-- The amalgam is not complete: the graded face `(univ, 1)` is the graded index of no cell. -/
theorem not_isComplete_amalgamType :
    ¬ (amalgamType hta htb).toCellScheme.IsComplete := fun hc ↦ by
  obtain ⟨d, hd⟩ := hc ((univ : Finset (Fin (m + 2))), 1)
    ⟨(amalgamType hta htb).univ_mem_faces, Nat.one_pos, by simp⟩
  exact amalgamType_scope_ne_univ hta htb d (congrArg Prod.fst hd)

/-- The amalgam is not legal: it is not complete. -/
theorem not_isLegal_amalgamType : ¬ (amalgamType hta htb).IsLegal := fun hl ↦
  not_isComplete_amalgamType hta htb hl.isComplete

end StageType

end VaughtConjecture.Coatom

end

-- VaughtConjecture.Extension.Seed
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CoatomAmalgam

/-!
# The seed of the completion of the coatom extension

Roadmap, Layer 3 (the coatom extension construction: the finite input of the completion of the
amalgam, with the clauses it satisfies), checkpoint 2.1; semantic contract, items 2–4.

**A seed** (`Seed α m`) is the finite input of the completion of the coatom extension on `m + 2`
points, together with the clauses it satisfies, each stated as a separate field:

* the data: two stage types `left` and `right` on the coatoms of `m + 1` points, their common face
  `face` on `m` points, and the amalgam, a stage type on `m + 2` points with the glued lawful
  labelling;
* legality of the two coatom types, and the common face literally the face of both along
  `Fin.castSuccEmb`;
* the literal restrictions: the faces of the amalgam along the two coatoms are the two coatom types,
  labels included;
* the laws of the amalgam: consistent rows, and bountiful rows (the lifting condition)
  [Kni26, Lemma 4.3.2];
* its cells and faces: no cell of full scope, every graded face of scope other than the ground set
  the graded index of a cell, and every face other than the ground set inside one of the two
  coatoms (the face structure under which bountifulness is checked coatom by coatom,
  `CellScheme.Rows.isBountiful_of_coatoms`).

Every cell of the amalgam has grade below `m + 2` (`Seed.grade_lt`), and no cell lies above a pair
on the full face (`Seed.not_univ_le`).

**The amalgam of two legal coatom types is a seed** (`Seed.ofCoatoms`), from
`Coatom.isConsistent_amalgamType`, `Coatom.isBountiful_amalgamType`, and the restriction theorems
`Coatom.restrictFace_left_amalgamType` and `Coatom.restrictFace_right_amalgamType`; its face
structure is `Coatom.subset_or_subset_of_mem_amalgamFaces`, read off the faces of the amalgam
(`Coatom.mem_amalgamFaces`).

The completion of a seed by cells of full scope, below the full grade, is
`VaughtConjecture.Extension.CompletionBelowFullGrade`.

## References

The amalgam is [Kni26, Definition 4.3.1] with its consistency and bountifulness
[Kni26, Lemma 4.3.2]; its completion is the subject of [Kni26, Corollary 4.3.22].
-/

universe u

namespace VaughtConjecture

open Finset Label

/-- A **seed** of the coatom extension at stage `α` on `m + 2` points: two legal coatom stage types
with a common face, their amalgam with its glued labelling and literal coatom faces, and the laws
and face structure of the amalgam [Kni26, Definition 4.3.1 and Lemma 4.3.2]. -/
structure Seed (α : Ordinal.{u}) (m : ℕ) where
  /-- The amalgam, with the glued lawful labelling: a stage type on `m + 2` points. -/
  amalgam : StageType.{u} α (m + 2)
  /-- The stage type on the coatom omitting the last point. -/
  left : StageType.{u} α (m + 1)
  /-- The stage type on the coatom omitting the point `m`. -/
  right : StageType.{u} α (m + 1)
  /-- The common face of the two coatom types, on `m` points. -/
  face : StageType.{u} α m
  /-- The stage type on the first coatom is legal. -/
  isLegal_left : left.IsLegal
  /-- The stage type on the second coatom is legal. -/
  isLegal_right : right.IsLegal
  /-- The face of `left` along `Fin.castSuccEmb` is literally `face`. -/
  restrictFace_face_left : StageType.restrictFace (Coatom.face m) left = some face
  /-- The face of `right` along `Fin.castSuccEmb` is literally `face`. -/
  restrictFace_face_right : StageType.restrictFace (Coatom.face m) right = some face
  /-- The face of the amalgam along `Fin.castSuccEmb` is literally `left`, labels included. -/
  restrictFace_left : StageType.restrictFace (Coatom.left m) amalgam = some left
  /-- The face of the amalgam along `extendByLast Fin.castSuccEmb` is literally `right`, labels
  included. -/
  restrictFace_right : StageType.restrictFace (Coatom.right m) amalgam = some right
  /-- The rows of the amalgam are consistent [Kni26, Lemma 4.3.2]. -/
  isConsistent : amalgam.rows.IsConsistent
  /-- The rows of the amalgam are bountiful [Kni26, Lemma 4.3.2]. -/
  isBountiful : amalgam.rows.IsBountiful
  /-- Every face of the amalgam other than the ground set lies in one of the two coatoms, the
  ground set without the last point or without the point `m`. -/
  subset_or_subset : ∀ B ∈ amalgam.toCellScheme.faces, B ≠ univ →
    B ⊆ univ.erase (Fin.last (m + 1)) ∨ B ⊆ univ.erase (Fin.castSucc (Fin.last m))
  /-- No cell of the amalgam has the full scope. -/
  scope_ne_univ (d : Fin amalgam.card) : amalgam.toCellScheme.scope d ≠ univ
  /-- Every graded face of scope other than the ground set is the graded index of a cell. -/
  exists_gradedIndex_eq : ∀ X ∈ amalgam.toCellScheme.gradedFaces, X.1 ≠ univ →
    ∃ d, amalgam.toCellScheme.gradedIndex d = X

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- Every cell of the amalgam has grade below `m + 2`: its scope is a proper subset of the `m + 2`
points. -/
theorem grade_lt (d : Fin I.amalgam.card) : I.amalgam.toCellScheme.grade d < m + 2 := by
  have hlt : #(I.amalgam.toCellScheme.scope d) < m + 2 := by
    simpa using card_lt_card (ssubset_univ_iff.mpr (I.scope_ne_univ d))
  exact (I.amalgam.isWellFormed.isWellFormed.grade_le_card d).trans_lt hlt

/-- No cell of the amalgam lies above a pair on the full face. -/
theorem not_univ_le (j : ℕ) (d : Fin I.amalgam.card) :
    ¬ ((univ : Finset (Fin (m + 2))), j) ≤ I.amalgam.toCellScheme.gradedIndex d :=
  fun h ↦ I.scope_ne_univ d (eq_univ_of_forall fun x ↦ h.1 (mem_univ x))

variable {ta tb : StageType.{u} α (m + 1)} {p : StageType.{u} α m}

/-- **The amalgam of two legal coatom types is a seed**: two legal stage types with the same face
along `Fin.castSuccEmb`, their amalgam with the glued labelling, and the laws proved for it
[Kni26, Definition 4.3.1 and Lemma 4.3.2]. -/
noncomputable def ofCoatoms (hla : ta.IsLegal) (hlb : tb.IsLegal)
    (hpa : StageType.restrictFace (Coatom.face m) ta = some p)
    (hpb : StageType.restrictFace (Coatom.face m) tb = some p) : Seed.{u} α m where
  amalgam := Coatom.amalgamType hpa hpb
  left := ta
  right := tb
  face := p
  isLegal_left := hla
  isLegal_right := hlb
  restrictFace_face_left := hpa
  restrictFace_face_right := hpb
  restrictFace_left := Coatom.restrictFace_left_amalgamType hpa hpb
  restrictFace_right := Coatom.restrictFace_right_amalgamType hpa hpb
  isConsistent := Coatom.isConsistent_amalgamType hpa hpb hla hlb
  isBountiful := Coatom.isBountiful_amalgamType hpa hpb hla hlb
  subset_or_subset B hB hne := by
    rw [← Coatom.univ_map_left, ← Coatom.univ_map_right]
    exact Coatom.subset_or_subset_of_mem_amalgamFaces (Sa := ta.toScheme) (Sb := tb.toScheme)
      hB hne
  scope_ne_univ := Coatom.amalgamType_scope_ne_univ hpa hpb
  exists_gradedIndex_eq _ hX hne := Coatom.exists_gradedIndex_eq_amalgamType hpa hpb hla hlb hX hne

end Seed

namespace OrderedLayer

open CellScheme

variable {α : Ordinal.{u}} {I : Seed.{u} α 3}

/-- **A row read at a value other than `⊥`**: if `P` is lawful below `X`, the cell `s` lies below
`X`, and `min (P d) (P s) ≠ ⊥` at a cell `d` below `s`, the row of `s` reads `d` at a value other
than `⊥` (locality at `s`). -/
theorem row_ne_bot_of_isLawfulBelow {X : Finset (Fin 5) × ℕ} {P : Fin I.amalgam.card → Label.{u}}
    (hP : I.amalgam.rows.IsLawfulBelow X fun d ↦ P d) {s d : Fin I.amalgam.card}
    (hs : s ∈ I.amalgam.toCellScheme.below X) (hPd : min (P d) (P s) ≠ ⊥)
    (h : d ∈ I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex s)) :
    I.amalgam.rows.row s ⟨d, h⟩ ≠ ⊥ := by
  intro hbot
  obtain ⟨-, hloc, -⟩ := Rows.isLawfulBelow_iff_forall.mp hP
  exact hPd ((hloc s hs).eq_bot (d := ⟨d, h⟩) hbot)

end OrderedLayer

end VaughtConjecture

end

-- VaughtConjecture.Extension.CompletionBelowFullGrade
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Apex
-- import VaughtConjecture.Extension.PinnedExtension
-- import VaughtConjecture.Extension.Seed

/-!
# The completion of a seed below the full grade, and the coatom extension

Roadmap, Layer 3 (the coatom extension construction: from the completion below the full grade to
the coatom extension property with apex), checkpoint 2.1; semantic contract, items 2–4.

**The completion below the full grade** (`CompletionBelowFullGrade I`) of a seed `I` is the
conclusion of the recursion on the grade (roadmap, checkpoint 2.6): a scheme on `m + 2` points
that extends the amalgam of `I` by cells of full scope only, with a lawful labelling extending the
glued one.  Each clause is a separate field:

* the old cells: an order embedding of the cells of the amalgam, a lower embedding that keeps
  scopes, rows, and labels literally, whose image contains every cell of scope other than the
  ground set (so the new cells have full scope), and the same faces;
* legality below the full grade (`Scheme.IsLegalBelowFullGrade`): well formed, coded, consistent,
  bountiful, every cell of grade below `m + 2`, and complete below the full grade;
* the labelling: lawful, and equal to the glued labelling on the old cells.

The labels are arbitrary labels, not necessarily at the stage `α`: the recursion completes a lawful
labelling whose values need not lie below the stage.

**Truncation to the stage** (`CompletionBelowFullGrade.truncate`).  At a stage `α` that is zero or
a limit, the truncation replaces every label by its reduction `Label.reduce α` to the stage, once,
at the end: the reduced labelling is lawful (`CellScheme.Rows.IsLawful.reduce`), and on the old
cells it is still the glued labelling, since the glued labels already lie at the stage
(`Label.AtStage.reduce_eq`).  This gives a stage type on `m + 2` points whose faces along
embeddings onto proper subsets are those of the amalgam
(`CompletionBelowFullGrade.restrictFace_withLabel`); along the first coatom (which is not the
whole ground set, `Coatom.univ_map_left_ne`) it is the first coatom type
(`CompletionBelowFullGrade.restrictFace_left_truncate`).

**The completion** (`CompletionBelowFullGrade.completion`) is the truncation with the apex added
(`StageType.addApex`): it is legal, has a cell of full scope and full grade `m + 2` carrying the
largest label, the formal top, and its faces along the two coatoms are literally the two coatom
types of `I`, labels included (`CompletionBelowFullGrade.exists_coatomExtension`).  The apex is
added after the truncation; its label `⊤` is fixed by stage reduction (`Label.reduce_top`), so
the apex and its maximality do not depend on that order.

The literal faces are proved by the uniqueness of the enumeration of visible cells
(`Scheme.cellMap_eq_of_strictMono`): the cells of the amalgam among those of the truncation, and
the cells of the truncation among those of the completion, form strictly monotone lower embeddings
keeping scopes, rows, and labels, and every cell visible in a coatom has scope other than the
ground set, so it is old (`StageType.restrictFace_eq_of_strictMono`).

The same argument applies to any lawful labelling at the stage that extends the glued one
(`CompletionBelowFullGrade.exists_coatomExtension_of_label`).  When the labels of the completion
below the full grade already lie at the stage, no truncation and no hypothesis on the stage is
needed (`CompletionBelowFullGrade.exists_coatomExtension_of_atStage`).

**The coatom extension property** (`StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`):
at a stage that is zero or a limit, if the seed of any two legal coatom types with a common face
(`Seed.ofCoatoms`) has a completion below the full grade, then
`StageType.HasApexCoatomExtensions α` holds, and hence `StageType.HasCoatomExtensions α`
(`StageType.HasCoatomExtensions.of_completionBelowFullGrade`).  The hypothesis, a completion below
the full grade of every such seed, has the same form at every arity: two coatom types on one point
over the empty face (`m = 0`) and on two points (`m = 1`) give seeds of the same shape.

## References

The coatom extension with apex is [Kni26, Corollary 4.3.22], whose proof reduces the completed
labelling to the stage.  The completion has the shape of [Kni26, Definition 4.3.14] (the old cells
kept, the new cells of full scope); its rows are not those of that definition.  For the completion,
consistency is the statement of [Kni26, Lemma 4.3.16] and bountifulness the statement of
[Kni26, Lemma 4.3.20]; neither printed proof is used.
-/

universe u

namespace VaughtConjecture

open Finset Label

/-- The **completion below the full grade** of a seed `I`: a scheme on `m + 2` points extending the
amalgam of `I` by cells of full scope only, legal below the full grade, with a lawful labelling
extending the glued labelling of the amalgam.  Its labels need not lie at the stage.  It has the
shape of the completion of [Kni26, Definition 4.3.14] below the full grade (the old cells kept,
the new cells of full scope), not necessarily its rows. -/
structure CompletionBelowFullGrade {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) where
  /-- The completed scheme: cells, scopes, grades, faces, and rows, on `m + 2` points. -/
  scheme : Scheme.{u} (m + 2)
  /-- The old cells: the cells of the amalgam, in their order. -/
  embed : Fin I.amalgam.card ↪o Fin scheme.card
  /-- The old cells form a lower embedding of the amalgam: grades and the graded order are kept,
  and every cell below an old cell is old. -/
  isLowerEmbedding : I.amalgam.toCellScheme.IsLowerEmbedding scheme.toCellScheme embed
  /-- The old cells keep their scopes. -/
  scope_embed (d : Fin I.amalgam.card) : scheme.toCellScheme.scope (embed d) =
    I.amalgam.toCellScheme.scope d
  /-- The old cells keep their rows: the rows pull back to those of the amalgam. -/
  comap_rows : scheme.rows.comap isLowerEmbedding = I.amalgam.rows
  /-- Every cell of scope other than the ground set is old; the new cells have full scope. -/
  mem_range_embed (z : Fin scheme.card) :
    scheme.toCellScheme.scope z ≠ univ → z ∈ Set.range embed
  /-- The faces are those of the amalgam. -/
  faces_eq : scheme.toCellScheme.faces = I.amalgam.toCellScheme.faces
  /-- The scheme is legal below the full grade `m + 2`.  For the completion, consistency is the
  statement of [Kni26, Lemma 4.3.16] and bountifulness that of [Kni26, Lemma 4.3.20]. -/
  isLegalBelowFullGrade : scheme.IsLegalBelowFullGrade
  /-- The labelling of the cells, not necessarily at the stage. -/
  label : Fin scheme.card → Label.{u}
  /-- The labelling is a lawful section of the rows. -/
  isLawful : scheme.rows.IsLawful label
  /-- The old cells keep the glued labels of the amalgam. -/
  label_embed (d : Fin I.amalgam.card) : label (embed d) = I.amalgam.label d

namespace CompletionBelowFullGrade

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} (F : CompletionBelowFullGrade I)
  {q : Fin F.scheme.card → Label.{u}}

/-! ### The old cells -/

/-- The old cells of a completion keep their graded indices. -/
theorem gradedIndex_embed (d : Fin I.amalgam.card) :
    F.scheme.toCellScheme.gradedIndex (F.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
  Prod.ext (F.scope_embed d) (F.isLowerEmbedding.grade_eq d)

/-- Below a pair of scope other than the ground set, the cells of a completion are the old
cells. -/
theorem image_embed_below {X : Finset (Fin (m + 2)) × ℕ} (hX : X.1 ≠ univ) :
    F.embed '' I.amalgam.toCellScheme.below X = F.scheme.toCellScheme.below X := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [CellScheme.mem_below, gradedIndex_embed]
    exact hd
  · intro hz
    have hne : F.scheme.toCellScheme.scope z ≠ univ := fun h ↦
      hX (univ_subset_iff.mp (by rw [← h]; exact hz.1))
    obtain ⟨d, rfl⟩ := F.mem_range_embed z hne
    refine ⟨d, ?_, rfl⟩
    rw [CellScheme.mem_below, ← gradedIndex_embed]
    exact hz

/-- Below a pair of scope other than the ground set, lawfulness in the completion is lawfulness
in the amalgam, along the old cells. -/
theorem isLawfulBelow_embed_iff {X : Finset (Fin (m + 2)) × ℕ} (hX : X.1 ≠ univ)
    {w : Fin F.scheme.card → Label.{u}} :
    F.scheme.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (F.embed d)) := by
  have h := CellScheme.Rows.isLawfulBelow_comap_iff (R := F.scheme.rows) F.isLowerEmbedding
    (image_embed_below F hX) (r := fun z ↦ w z)
  rw [F.comap_rows] at h
  exact h.symm

/-! ### Stage types on the completed scheme -/

/-- The completed scheme with a lawful labelling `q` at the stage `α`, as a stage type on `m + 2`
points. -/
def withLabel (hq : F.scheme.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d)) :
    StageType.{u} α (m + 2) where
  toScheme := F.scheme
  label := q
  isWellFormed := F.isLegalBelowFullGrade.isWellFormed
  isCoded := F.isLegalBelowFullGrade.isCoded
  isLawful := hq
  atStage := hqα

/-- **The faces along a proper face are those of the amalgam**, including definedness, for any
labelling at the stage extending the glued one. -/
theorem restrictFace_withLabel (hq : F.scheme.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d))
    (hqe : ∀ d, q (F.embed d) = I.amalgam.label d) {k : ℕ}
    (f : Fin k ↪ Fin (m + 2)) (hf : univ.map f ≠ univ) :
    StageType.restrictFace f (F.withLabel hq hqα) = StageType.restrictFace f I.amalgam := by
  refine StageType.restrictFace_eq_of_strictMono (t := F.withLabel hq hqα) (s := I.amalgam) f
    (φ := F.embed) F.embed.strictMono F.isLowerEmbedding F.scope_embed F.comap_rows
    (F.isLegalBelowFullGrade.isWellFormed.ground_eq.trans I.amalgam.isWellFormed.ground_eq.symm)
    F.faces_eq hqe fun z hz ↦ F.mem_range_embed z fun he ↦ hf (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ : x ∈ Set.range f := hz (mem_coe.mpr (he.symm ▸ mem_univ x))
  exact mem_map_of_mem _ (mem_univ y)

/-- **The coatom extension with apex from a labelling at the stage** [Kni26, Corollary 4.3.22]:
for any lawful labelling of the completed scheme at the stage extending the glued one, adding the
apex gives a legal stage type on `m + 2` points whose faces along the two coatoms are the coatom
types of `I`, with a cell of full scope and full grade carrying the largest label. -/
theorem exists_coatomExtension_of_label (hq : F.scheme.rows.IsLawful q)
    (hqα : ∀ d, AtStage α (q d)) (hqe : ∀ d, q (F.embed d) = I.amalgam.label d) :
    ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧
      StageType.restrictFace Fin.castSuccEmb t = some I.left ∧
      StageType.restrictFace (extendByLast Fin.castSuccEmb) t = some I.right ∧
      ∃ d, t.toCellScheme.gradedIndex d = (univ, m + 2) ∧ ∀ e, t.label e ≤ t.label d :=
  ⟨(F.withLabel hq hqα).addApex F.isLegalBelowFullGrade (Nat.succ_pos _),
    StageType.isLegal_addApex _ _,
    (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_left_ne).trans
      ((F.restrictFace_withLabel hq hqα hqe _ Coatom.univ_map_left_ne).trans I.restrictFace_left),
    (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_right_ne).trans
      ((F.restrictFace_withLabel hq hqα hqe _ Coatom.univ_map_right_ne).trans I.restrictFace_right),
    StageType.exists_apex_addApex _ _⟩

/-- **The coatom extension with apex when the labels already lie at the stage**: no truncation and
no hypothesis on the stage is needed. -/
theorem exists_coatomExtension_of_atStage (hF : ∀ d, AtStage α (F.label d)) :
    ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧
      StageType.restrictFace Fin.castSuccEmb t = some I.left ∧
      StageType.restrictFace (extendByLast Fin.castSuccEmb) t = some I.right ∧
      ∃ d, t.toCellScheme.gradedIndex d = (univ, m + 2) ∧ ∀ e, t.label e ≤ t.label d :=
  F.exists_coatomExtension_of_label F.isLawful hF F.label_embed

/-! ### Truncation to the stage, and the completion -/

variable (hα : Order.IsSuccPrelimit α)

/-- The **truncation to the stage** `α`, zero or a limit: the completed scheme with its labels
reduced to the stage, once, by `Label.reduce α`; lawful by `CellScheme.Rows.IsLawful.reduce`. -/
noncomputable def truncate : StageType.{u} α (m + 2) :=
  F.withLabel (F.isLawful.reduce hα) fun _ ↦ atStage_reduce α _

/-- **The truncation keeps the glued labels on the old cells**: they already lie at the stage. -/
theorem truncate_label_embed (d : Fin I.amalgam.card) :
    (F.truncate hα).label (F.embed d) = I.amalgam.label d :=
  (congrArg (Label.reduce α) (F.label_embed d)).trans (I.amalgam.atStage d).reduce_eq

/-- **The face of the truncation along `Fin.castSuccEmb` is the first coatom type**, literally,
labels included. -/
theorem restrictFace_left_truncate :
    StageType.restrictFace (Coatom.left m) (F.truncate hα) = some I.left :=
  (F.restrictFace_withLabel _ _ (F.truncate_label_embed hα) _ Coatom.univ_map_left_ne).trans
    I.restrictFace_left

/-- The **completion** of a seed at a stage that is zero or a limit: the truncation with the apex
added: one cell of full scope and full grade `m + 2` labelled with the formal top. -/
noncomputable def completion : StageType.{u} α (m + 2) :=
  (F.truncate hα).addApex F.isLegalBelowFullGrade (Nat.succ_pos _)

/-- **The completion is legal.** -/
theorem isLegal_completion : (F.completion hα).IsLegal :=
  StageType.isLegal_addApex _ _

/-- **The completion has an apex**: a cell of full scope and full grade `m + 2` carrying the
largest label. -/
theorem exists_apex_completion :
    ∃ d, (F.completion hα).toCellScheme.gradedIndex d = (univ, m + 2) ∧
    ∀ e, (F.completion hα).label e ≤ (F.completion hα).label d :=
  StageType.exists_apex_addApex _ _

/-- **The face of the completion along `Fin.castSuccEmb` is the first coatom type**, literally,
labels included: the truncation keeps the glued labels. -/
theorem restrictFace_left_completion :
    StageType.restrictFace (Coatom.left m) (F.completion hα) = some I.left :=
  (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_left_ne).trans
    (F.restrictFace_left_truncate hα)

/-- **The face of the completion along `extendByLast Fin.castSuccEmb` is the second coatom
type**, literally, labels included: the truncation keeps the glued labels. -/
theorem restrictFace_right_completion :
    StageType.restrictFace (Coatom.right m) (F.completion hα) = some I.right :=
  (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_right_ne).trans
    ((F.restrictFace_withLabel _ _ (F.truncate_label_embed hα) _ Coatom.univ_map_right_ne).trans
      I.restrictFace_right)

include F hα in
/-- **The coatom extension with apex from a completion below the full grade**
[Kni26, Corollary 4.3.22]: at a stage that is zero or a limit, a legal stage type on `m + 2` points
whose faces along the two coatoms are the coatom types of `I`, with a cell of full scope and full
grade carrying the largest label. -/
theorem exists_coatomExtension : ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧
    StageType.restrictFace Fin.castSuccEmb t = some I.left ∧
    StageType.restrictFace (extendByLast Fin.castSuccEmb) t = some I.right ∧
    ∃ d, t.toCellScheme.gradedIndex d = (univ, m + 2) ∧ ∀ e, t.label e ≤ t.label d :=
  ⟨F.completion hα, F.isLegal_completion hα, F.restrictFace_left_completion hα,
    F.restrictFace_right_completion hα, F.exists_apex_completion hα⟩

end CompletionBelowFullGrade

namespace StageType

variable {α : Ordinal.{u}}

/-- **The coatom extension property with apex from completions below the full grade**
[Kni26, Corollary 4.3.22]: at a stage `α` that is zero or a limit, if the seed of any two legal
coatom types with the same face along `Fin.castSuccEmb` has a completion below the full grade, then
any two such types are the faces of one legal stage type with an apex. -/
theorem HasApexCoatomExtensions.of_completionBelowFullGrade (hα : Order.IsSuccPrelimit α)
    (hF : ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m)
      (hla : ta.IsLegal) (hlb : tb.IsLegal) (hpa : restrictFace Fin.castSuccEmb ta = some p)
      (hpb : restrictFace Fin.castSuccEmb tb = some p),
      Nonempty (CompletionBelowFullGrade (Seed.ofCoatoms hla hlb hpa hpb))) :
    HasApexCoatomExtensions.{u} α := fun m ta tb p hla hlb hpa hpb ↦
  (hF m ta tb p hla hlb hpa hpb).some.exists_coatomExtension hα

/-- **The coatom extension property from completions below the full grade**: forget the apex. -/
theorem HasCoatomExtensions.of_completionBelowFullGrade (hα : Order.IsSuccPrelimit α)
    (hF : ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m)
      (hla : ta.IsLegal) (hlb : tb.IsLegal) (hpa : restrictFace Fin.castSuccEmb ta = some p)
      (hpb : restrictFace Fin.castSuccEmb tb = some p),
      Nonempty (CompletionBelowFullGrade (Seed.ofCoatoms hla hlb hpa hpb))) :
    HasCoatomExtensions.{u} α :=
  (HasApexCoatomExtensions.of_completionBelowFullGrade hα hF).hasCoatomExtensions

/-- **The coatom extension property with apex from completions at the stage**: if the seed of any
two legal coatom types with the same face has a completion below the full grade whose labels lie
at the stage, then no hypothesis on the stage is needed. -/
theorem HasApexCoatomExtensions.of_completionBelowFullGrade_of_atStage
    (hF : ∀ (m : ℕ) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m)
      (hla : ta.IsLegal) (hlb : tb.IsLegal) (hpa : restrictFace Fin.castSuccEmb ta = some p)
      (hpb : restrictFace Fin.castSuccEmb tb = some p),
      ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hla hlb hpa hpb),
        ∀ d, AtStage α (F.label d)) :
    HasApexCoatomExtensions.{u} α := fun m ta tb p hla hlb hpa hpb ↦
  let ⟨F, hF⟩ := hF m ta tb p hla hlb hpa hpb
  F.exists_coatomExtension_of_atStage hF

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Extension.NormalForm
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.SetTheory.Cardinal.Finite
-- import VaughtConjecture.Extension.Encoders

/-!
# Strongly coded normal forms of lawful sections

Roadmap, Layer 3, 3.1, row 6, checkpoint 2.3 (normal forms) and 3.1 (catalogues of canonical
vectors); semantic contract, item 3.

The rows of a legal scheme are coded only in the sense of the range normalization of
[Kni26, Lemma 2.5.13]: their values lie below `ω ^ 2` (`Scheme.IsCoded`).  A construction that
adds a cell needs a row for it, and wants that row strongly coded and drawn from a finite
catalogue.  A label is *strongly coded* at grade `k` (`Label.IsStronglyCoded k`) when it is bottom
or an ordinal `ω · i + j` with `j ≤ k + 1`: it is coded (below `ω ^ 2`), and in addition its
finite part is at most `k + 1`.  This file proves that every lawful section on finitely many cells
of grade at most `K` has a strongly coded normal form; the strong coding is a property of the
normal form that the encoder constructs, proved here, and no bound on the finite parts of the
given section or of the given rows is assumed or derived.

**Normal forms.**  Let `w` be a labelling of cells of grade at most `K`, and `V` a finite set of
labels containing its values.  The **normal form** of `w` is `Label.strongEncode V K ∘ w`.

* `w` and its normal form transform into each other (`Label.transformsTo_strongEncode_comp`,
  `Label.strongEncode_comp_transformsTo`), and the decoder, a witness bounded by grade `K` (a
  witness whose suppressor is the formal top at the grades `≤ K` and bottom above, whatever its
  values), recovers `w` from it (`Label.strongDecode_comp_strongEncode_comp`).  Transformation is
  not transitive, so this two-sided relation is recorded as two statements, not as an equivalence
  relation.
* If `w` is lawful, so is its normal form (`CellScheme.Rows.IsLawful.strongEncode`).
* **Strongly coded normal forms** (`CellScheme.Rows.IsLawful.exists_stronglyCoded`): over
  finitely many cells, every lawful section `w` has a lawful normal form `w'`, strongly coded
  at `K`, with values in the coded alphabet with block bound `2 · #cells + 1` and offset bound
  `K + 1`, such that `w ⇒ w'`, `w' ⇒ w`, and a witness bounded by grade `K` sends `w'` to `w`.
  Below a pair `X` (`CellScheme.Rows.IsLawfulBelow.exists_stronglyCoded`) the grade bound is the
  grade of `X`, so the normal form is admissible as the row of a new cell of that grade that is
  strongly coded (`CellScheme.Rows.IsStronglyCodedAt`).

**Strongly coded, not short.**  The normal forms produced here have finite parts up to
`K + 1`: they are strongly coded at `K` but in general not short at `K` (`Label.IsShort`; the code
of `3` at `K = 1` has finite part `2`, `VaughtConjecture.Extension.TransformationExamples`).  So a
row built from a normal form need not satisfy the shortness branch of the section theorem
(`CellScheme.Rows.IsLawful.map_of_isShort_or`) at its grade.  Shortness of a new row of full
scope is a property of the construction of that row, not of this normal form: it is the
hypothesis on the rows of the new owners in ownerwise decoding
(`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`), whose inherited owners satisfy the mapped
locality because decoding recovers the labelling (`Label.strongDecode_comp_strongEncode_comp`).

The lawfulness of the normal form, its strong coding, and the decoding identity are separate
statements, as are the cap statements of `VaughtConjecture.Extension.Encoders`.

## References

The coding of rows below `ω ^ 2` is the range normalization of [Kni26, Lemma 2.5.13]; the strong
coding of the normal form is a theorem of this library about the normal form it constructs.
Lawful sections are [Kni26, Definition 2.5.4] and transformations [Kni26, Definition 2.3.9].
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace Label

variable {D : Type*} {grade : D → ℕ} {V : Finset Label.{u}} {K : ℕ}

/-- **A labelling transforms to its normal form**, on cells of grade at most `K`, since the encoder
is a witness bounded by grade `K`. -/
theorem transformsTo_strongEncode_comp (hK : ∀ d, grade d ≤ K) (w : D → Label.{u}) :
    TransformsTo grade w (strongEncode V K ∘ w) :=
  isWitness_strongEncode.transformsTo_comp hK w

/-- **The decoder recovers a labelling from its normal form**, when `V` contains its values.  So
the decoded labels of the normal form of a lawful section `p` are those of `p`, the hypothesis on
the inherited owners in ownerwise decoding (`CellScheme.Rows.IsLawful.strongDecode_of_ownerwise`).
-/
theorem strongDecode_comp_strongEncode_comp {w : D → Label.{u}} (hV : ∀ d, w d ∈ V) :
    strongDecode V K ∘ (strongEncode V K ∘ w) = w :=
  funext fun d ↦ strongDecode_strongEncode (hV d)

/-- **The normal form transforms back to the labelling**, when `V` contains its values, through
the decoder, a witness bounded by grade `K`. -/
theorem strongEncode_comp_transformsTo (hK : ∀ d, grade d ≤ K) {w : D → Label.{u}}
    (hV : ∀ d, w d ∈ V) : TransformsTo grade (strongEncode V K ∘ w) w := by
  have h := (isWitness_strongDecode (V := V)).transformsTo_comp hK (strongEncode V K ∘ w)
  rwa [strongDecode_comp_strongEncode_comp hV] at h

end Label

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {w : ι → Label.{u}} {K : ℕ}

/-- **Strongly coded normal forms of lawful sections.**  Let `w` be a lawful section on
finitely many cells of grade at most `K`.  Some lawful section `w'` is strongly coded at `K`, takes
its values in the coded alphabet with block bound `2 · #cells + 1` and offset bound `K + 1`,
transforms to `w` and is transformed to by `w`, and is sent to `w` by a witness bounded by grade
`K`: the normal form of `w` relative to its set of values.  No coding of `w` or of the rows is
assumed.  The finite parts of `w'` reach `K + 1`, so `w'` is strongly coded at `K` but need not be
short at `K`.  It replaces a lawful section by a strongly coded one, with values in a finite
coded alphabet, from which decoding recovers the section. -/
theorem IsLawful.exists_stronglyCoded [Finite ι] (hw : R.IsLawful w) (hK : ∀ d, D.grade d ≤ K) :
    ∃ w' : ι → Label.{u}, R.IsLawful w' ∧ (∀ d, Label.IsStronglyCoded K (w' d)) ∧
      (∀ d, w' d ∈ codedAlphabet (2 * Nat.card ι + 1) (K + 1)) ∧
      TransformsTo D.grade w w' ∧ TransformsTo D.grade w' w ∧
      ∃ ν, IsWitness (stepSuppressor K) ν ∧ ∀ d, ν (w' d) = w d := by
  classical
  have := Fintype.ofFinite ι
  set V : Finset Label.{u} := univ.image w
  have hV (d : ι) : w d ∈ V := mem_image_of_mem _ (mem_univ d)
  have hcard : 2 * #V + 1 ≤ 2 * Nat.card ι + 1 := by
    have : #V ≤ Nat.card ι := card_image_le.trans (by rw [card_univ, Nat.card_eq_fintype_card])
    omega
  refine ⟨Label.strongEncode V K ∘ w, hw.strongEncode hK, fun d ↦ isStronglyCoded_strongEncode _,
    fun d ↦ ?_, transformsTo_strongEncode_comp hK w, strongEncode_comp_transformsTo hK hV,
    Label.strongDecode V K, isWitness_strongDecode, fun d ↦ strongDecode_strongEncode (hV d)⟩
  rcases mem_codedAlphabet.mp (strongEncode_mem_codedAlphabet (V := V) (K := K) (w d)) with
    h | ⟨a, ha, b, hb, h⟩
  · exact mem_codedAlphabet.mpr (.inl h)
  · exact mem_codedAlphabet.mpr (.inr ⟨a, ha.trans hcard, b, hb, h⟩)

/-- **Strongly coded normal forms below a pair.**  Let `r` be lawful below `X`, on finitely
many cells.  Some `r'` lawful below `X` is strongly coded at the grade of `X`, takes its values in
the coded alphabet with block bound `2 · #cells + 1` and offset bound the grade of `X` plus one,
transforms to `r` and is transformed to by `r`, and is sent to `r` by a witness bounded by the
grade of `X`.  The finite parts of `r'` reach the grade of `X` plus one, so `r'` need not be
short at the grade of `X`.  So `r'` can be the row of a new cell of scope and grade those of `X`,
and that cell is strongly coded (`CellScheme.Rows.IsStronglyCodedAt`); shortness of a new row of
full scope, where the section theorem needs it, is a property of the construction of that row.
-/
theorem IsLawfulBelow.exists_stronglyCoded {X : Finset α × ℕ} [Finite (D.below X)]
    {r : D.below X → Label.{u}} (hr : R.IsLawfulBelow X r) :
    ∃ r' : D.below X → Label.{u}, R.IsLawfulBelow X r' ∧
      (∀ d, Label.IsStronglyCoded X.2 (r' d)) ∧
      (∀ d, r' d ∈ codedAlphabet (2 * Nat.card (D.below X) + 1) (X.2 + 1)) ∧
      TransformsTo (fun d : D.below X ↦ D.grade d) r r' ∧
      TransformsTo (fun d : D.below X ↦ D.grade d) r' r ∧
      ∃ ν, IsWitness (stepSuppressor X.2) ν ∧ ∀ d, ν (r' d) = r d :=
  (isLawfulBelow_iff.mp hr).exists_stronglyCoded fun d ↦ d.2.2

end CellScheme.Rows

end VaughtConjecture

end

-- VaughtConjecture.Extension.GradeCut
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Coding
-- import VaughtConjecture.Extension.NormalForm
-- import VaughtConjecture.Scheme.Transport

/-!
# Grade cuts

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (carrying lawful sections across grade cuts, the
restrictions to the cells of grade at most a given grade); semantic contract, item 3.

The completion of the coatom amalgam is built grade by grade: the scheme reached after the grade
`g` has, below every pair of grade at most `g`, the cells it will have at the end.  The **grade
cut** of a cell scheme `D` at `g` (`CellScheme.gradeCut D g`) is the scheme of the cells of `D` of
grade at most `g`, with their scopes and grades, on the same ground set with the same faces.  Its
cells are the cells `d` with `D.grade d ≤ g`, so physical multiplicities are kept.  For semantic
rows `R` of `D`, the rows of the grade cut (`CellScheme.Rows.gradeCut R g`) are the rows of those
cells, read literally.

* **Literal restriction**: a cell of the grade cut has its scope, grade, graded index, and row
  (`gradeCut_scope`, `gradeCut_grade`, `gradedIndex_gradeCut`, `Rows.gradeCut_row`); the faces,
  ground set, and graded faces are those of `D` (`gradeCut_faces`, `gradeCut_ground`,
  `gradedFaces_gradeCut`).  The inclusion is a lower embedding
  (`IsLowerEmbedding.gradeCut`), and so is the inclusion of a grade cut in a higher one
  (`IsLowerEmbedding.gradeCut_mono`).  Below a pair of grade at most `g` the cells of the grade
  cut are those of `D` (`image_val_below_gradeCut`); below any pair `X` they are those of `D`
  below `(X.1, min X.2 g)` (`image_val_below_gradeCut_eq`).
* **Boundedness**: every cell of the grade cut has grade at most `g` (`gradeCut_grade_le`), the
  grade bound of the section theorem and of the normal forms, so the lawful sections of the grade
  cut have strongly coded normal forms at `g`
  (`CellScheme.Rows.IsLawful.exists_stronglyCoded_gradeCut`).  A well-formed scheme has a
  well-formed grade cut (`IsWellFormed.gradeCut`), with no cells at the grade `0`
  (`IsWellFormed.isEmpty_gradeCut_zero`); a complete scheme has a cell of the grade cut at every
  graded face of grade at most `g` (`IsComplete.exists_gradedIndex_gradeCut`).
* **Lawfulness**: lawful sections restrict to lawful sections of the grade cut
  (`CellScheme.Rows.IsLawful.gradeCut`), and below a pair of grade at most `g` a labelling is
  lawful for `D` exactly when it is lawful for the grade cut
  (`CellScheme.Rows.isLawfulBelow_gradeCut_iff`, along `gradeCutBelowEquiv`).
* **Consistency and coding**: consistent rows have consistent grade cuts
  (`CellScheme.Rows.IsConsistent.gradeCut`); coded and strongly coded rows have coded and strongly
  coded grade cuts, and the grade cut is coded exactly when the rows of the cells of grade at most
  `g` are (`CellScheme.Rows.isCoded_gradeCut_iff`).
* **Lifts**: between pairs of grade at most `g` the rows of `D` lift capped exactly when those of
  the grade cut do (`CellScheme.Rows.cappedLift_gradeCut_iff`), and a lift of `D` between the pairs
  lowered to the grade `g` is a lift of the grade cut (`CellScheme.Rows.CappedLift.gradeCut`).
  Bountiful rows have bountiful grade cuts at every positive grade
  (`CellScheme.Rows.IsBountiful.gradeCut`).

The bottom rows cut to the bottom rows (`CellScheme.Rows.gradeCut_bot`).

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Semantic rows and lawful sections are [Kni26, Definitions 2.5.3 and 2.5.4]; bountifulness is
[Kni26, Definition 2.5.14].
-/

universe u

namespace VaughtConjecture.CellScheme

open Label

variable {ι α : Type*} (D : CellScheme ι α) {g g' : ℕ} {X Y : Finset α × ℕ}

/-! ### The grade cut of a scheme -/

/-- The **grade cut** of a scheme at grade `g`: its cells of grade at most `g`, with their scopes
and grades, on the same ground set with the same faces. -/
def gradeCut (g : ℕ) : CellScheme {d // D.grade d ≤ g} α := D.reindex Subtype.val

/-- The ground set of a grade cut is that of the scheme. -/
@[simp] theorem gradeCut_ground : (D.gradeCut g).ground = D.ground := rfl

/-- The faces of a grade cut are those of the scheme. -/
@[simp] theorem gradeCut_faces : (D.gradeCut g).faces = D.faces := rfl

/-- A cell of a grade cut has its scope in the scheme. -/
@[simp] theorem gradeCut_scope (d : {d // D.grade d ≤ g}) : (D.gradeCut g).scope d = D.scope d :=
  rfl

/-- A cell of a grade cut has its grade in the scheme. -/
@[simp] theorem gradeCut_grade (d : {d // D.grade d ≤ g}) : (D.gradeCut g).grade d = D.grade d :=
  rfl

/-- A cell of a grade cut has its graded index in the scheme. -/
@[simp] theorem gradedIndex_gradeCut (d : {d // D.grade d ≤ g}) :
    (D.gradeCut g).gradedIndex d = D.gradedIndex d :=
  rfl

/-- The graded faces of a grade cut are those of the scheme. -/
theorem gradedFaces_gradeCut : (D.gradeCut g).gradedFaces = D.gradedFaces := rfl

/-- **Boundedness**: every cell of the grade cut at `g` has grade at most `g`.  This is the grade
bound of the section theorem (`CellScheme.Rows.IsLawful.map_of_isShort_or`) and of the normal
forms, used in the one-grade step to decode and encode sections of the scheme reached after the
grade `g`. -/
theorem gradeCut_grade_le (d : {d // D.grade d ≤ g}) : (D.gradeCut g).grade d ≤ g := d.2

/-- **The grade cut is a lower set**: its inclusion is a lower embedding, since a cell below a cell
of grade at most `g` has grade at most `g`. -/
theorem IsLowerEmbedding.gradeCut (g : ℕ) :
    (D.gradeCut g).IsLowerEmbedding D Subtype.val :=
  ⟨Subtype.val_injective, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun t d hd ↦ ⟨⟨d, hd.2.trans t.2⟩, rfl⟩⟩

/-- **Grade cuts are nested**: for `g ≤ g'`, the inclusion of the grade cut at `g` in the grade cut
at `g'` is a lower embedding.  It is used in the recursion on the grade to compare the scheme
reached after one grade with the scheme reached after the next. -/
theorem IsLowerEmbedding.gradeCut_mono (h : g ≤ g') :
    (D.gradeCut g).IsLowerEmbedding (D.gradeCut g')
      (fun d : {d // D.grade d ≤ g} ↦ (⟨d.1, d.2.trans h⟩ : {d // D.grade d ≤ g'})) :=
  ⟨fun _ _ he ↦ Subtype.ext (Subtype.mk.inj he), fun _ ↦ rfl, fun _ _ ↦ Iff.rfl,
    fun t d hd ↦ ⟨⟨d.1, (hd.2 : D.grade d.1 ≤ D.grade t.1).trans t.2⟩, rfl⟩⟩

/-- Below a pair of grade at most `g`, the cells of the grade cut at `g` are the cells of the
scheme. -/
theorem image_val_below_gradeCut (hX : X.2 ≤ g) :
    Subtype.val '' (D.gradeCut g).below X = D.below X := by
  ext d
  refine ⟨?_, fun hd ↦ ⟨⟨d, hd.2.trans hX⟩, hd, rfl⟩⟩
  rintro ⟨d, hd, rfl⟩
  exact hd

/-- Below any pair `X`, the cells of the grade cut at `g` are the cells of the scheme below the
pair `(X.1, min X.2 g)`, lowered to the grade `g`. -/
theorem image_val_below_gradeCut_eq (X : Finset α × ℕ) :
    Subtype.val '' (D.gradeCut g).below X = D.below (X.1, min X.2 g) := by
  ext d
  refine ⟨?_, fun hd ↦ ⟨⟨d, hd.2.trans (min_le_right _ _)⟩,
    ⟨hd.1, hd.2.trans (min_le_left _ _)⟩, rfl⟩⟩
  rintro ⟨d, hd, rfl⟩
  exact ⟨hd.1, le_min hd.2 d.2⟩

/-- Below a pair of grade at most `g`, the cells of the grade cut at `g` and those of the scheme,
identified by the inclusion. -/
noncomputable def gradeCutBelowEquiv (hX : X.2 ≤ g) : (D.gradeCut g).below X ≃ D.below X :=
  (IsLowerEmbedding.gradeCut D g).belowEquiv (D.image_val_below_gradeCut hX)

/-- The identification of the cells below a pair, in the grade cut and in the scheme, is the
inclusion. -/
@[simp] theorem coe_gradeCutBelowEquiv (hX : X.2 ≤ g) (d : (D.gradeCut g).below X) :
    (D.gradeCutBelowEquiv hX d : ι) = d.1.1 :=
  rfl

/-- A well-formed scheme has a well-formed grade cut. -/
theorem IsWellFormed.gradeCut [DecidableEq α] {D : CellScheme ι α} (hD : D.IsWellFormed)
    (g : ℕ) : (D.gradeCut g).IsWellFormed :=
  have := hD.finite
  hD.reindex _

/-- **The grade `0`**: the grade cut at `0` of a well-formed scheme has no cells, since every cell
has a positive grade. -/
theorem IsWellFormed.isEmpty_gradeCut_zero [DecidableEq α] {D : CellScheme ι α}
    (hD : D.IsWellFormed) : IsEmpty {d // D.grade d ≤ 0} :=
  ⟨fun d ↦ (hD.grade_pos d.1).ne' (Nat.le_zero.mp d.2)⟩

/-- **Completeness below the grade of the cut**: in a complete scheme, every graded face of grade
at most `g` is the graded index of a cell of the grade cut at `g`.  It is used in the one-grade
step to find, at a prescribed graded face, the cells among which its owner is chosen. -/
theorem IsComplete.exists_gradedIndex_gradeCut {D : CellScheme ι α} (hD : D.IsComplete)
    (hX : X ∈ D.gradedFaces) (hXg : X.2 ≤ g) :
    ∃ d : {d // D.grade d ≤ g}, (D.gradeCut g).gradedIndex d = X := by
  obtain ⟨d, hd⟩ := hD X hX
  exact ⟨⟨d, (congrArg Prod.snd hd).le.trans hXg⟩, hd⟩

/-! ### The rows of a grade cut -/

namespace Rows

variable {D} (R : D.Rows.{u})

/-- The rows of the grade cut at `g`: the rows of the cells of grade at most `g`, read literally. -/
def gradeCut (g : ℕ) : (D.gradeCut g).Rows := R.comap (IsLowerEmbedding.gradeCut D g)

/-- **Literal restriction of rows**: the row of a cell of the grade cut is its row in the scheme. -/
@[simp] theorem gradeCut_row (s : {d // D.grade d ≤ g})
    (t : (D.gradeCut g).below ((D.gradeCut g).gradedIndex s)) :
    (R.gradeCut g).row s t = R.row s ⟨t.1, t.2⟩ :=
  rfl

/-- The bottom rows cut to the bottom rows. -/
@[simp] theorem gradeCut_bot : (bot D : D.Rows.{u}).gradeCut g = bot (D.gradeCut g) := rfl

variable {R} {p : ι → Label.{u}}

/-- **Lawful sections restrict to the grade cut**: a lawful section of `R` is, on the cells of
grade at most `g`, a lawful section of the rows of the grade cut.  It is used in the one-grade
step to read the scheme reached after the grade `g` inside the next one. -/
theorem IsLawful.gradeCut (hp : R.IsLawful p) (g : ℕ) :
    (R.gradeCut g).IsLawful fun d ↦ p d :=
  hp.comap (IsLowerEmbedding.gradeCut D g)

/-- **Lawfulness below a pair of grade at most `g`** is the same for the scheme and for its grade
cut at `g`, along the identification of the cells below the pair.  It is used to carry lawful
sections of the scheme reached after the grade `g` into the next one, and back. -/
theorem isLawfulBelow_gradeCut_iff (hX : X.2 ≤ g) {r : D.below X → Label.{u}} :
    (R.gradeCut g).IsLawfulBelow X (r ∘ D.gradeCutBelowEquiv hX) ↔ R.IsLawfulBelow X r :=
  isLawfulBelow_comap_iff _ (D.image_val_below_gradeCut hX)

/-- **Consistent rows have consistent grade cuts.** -/
theorem IsConsistent.gradeCut (hR : R.IsConsistent) (g : ℕ) : (R.gradeCut g).IsConsistent :=
  hR.comap (IsLowerEmbedding.gradeCut D g)

/-- **Coded rows have coded grade cuts.** -/
theorem IsCoded.gradeCut (hR : R.IsCoded) (g : ℕ) : (R.gradeCut g).IsCoded :=
  hR.comap (IsLowerEmbedding.gradeCut D g)

/-- **Strongly coded rows have strongly coded grade cuts**, since the grades are kept. -/
theorem IsStronglyCoded.gradeCut (hR : R.IsStronglyCoded) (g : ℕ) :
    (R.gradeCut g).IsStronglyCoded :=
  hR.comap (IsLowerEmbedding.gradeCut D g)

/-- **Coding across the cut**: the grade cut at `g` is coded exactly when the rows of the cells of
grade at most `g` are.  It is used in the recursion on the grade to obtain the coding of the
scheme reached after each grade from the coding of its rows grade by grade. -/
theorem isCoded_gradeCut_iff :
    (R.gradeCut g).IsCoded ↔
      ∀ s, D.grade s ≤ g → ∀ t, R.row s t < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}) :=
  ⟨fun h s hs t ↦ h (s := ⟨s, hs⟩) (t := ⟨⟨t.1, t.2.2.trans hs⟩, t.2⟩), fun h s _ ↦ h s s.2 _⟩

/-- **Strongly coded normal forms on a grade cut.**  On finitely many cells, a lawful section of
the grade cut at `g` has a lawful normal form strongly coded at `g`, with values in the coded
alphabet with block bound `2 · #cells + 1` and offset bound `g + 1`, from which a witness bounded
by grade `g` recovers it (`CellScheme.Rows.IsLawful.exists_stronglyCoded`, with the grade bound
`gradeCut_grade_le`).  It is used in the one-grade step to give a new cell of grade `g` a strongly
coded row.  `CellScheme.Rows.IsLawfulBelow.exists_stronglyCoded` gives the same normal form below a
pair; this form is for a whole lawful section of the grade cut, the input of the section theorem on
the scheme reached after the grade `g`, whose cells need not all lie below one pair.  The normal
form is strongly coded at `g`, not short at `g`; whether a row taken from it is short at its grade,
as the section theorem needs for a new owner, is a property of the construction of that row. -/
theorem IsLawful.exists_stronglyCoded_gradeCut [Finite {d // D.grade d ≤ g}]
    {w : {d // D.grade d ≤ g} → Label.{u}} (hw : (R.gradeCut g).IsLawful w) :
    ∃ w' : {d // D.grade d ≤ g} → Label.{u}, (R.gradeCut g).IsLawful w' ∧
      (∀ d, Label.IsStronglyCoded g (w' d)) ∧
      (∀ d, w' d ∈ codedAlphabet (2 * Nat.card {d // D.grade d ≤ g} + 1) (g + 1)) ∧
      TransformsTo (D.gradeCut g).grade w w' ∧ TransformsTo (D.gradeCut g).grade w' w ∧
      ∃ ν, IsWitness (stepSuppressor g) ν ∧ ∀ d, ν (w' d) = w d :=
  hw.exists_stronglyCoded (D.gradeCut_grade_le)

/-! ### Lifts across a grade cut -/

/-- **Lifts below the grade of the cut**: between pairs of grade at most `g`, the rows lift capped
exactly when the rows of the grade cut at `g` do.  It is used in the recursion on the grade to
obtain the lifts below the grade being built from those of the scheme reached after the previous
grade. -/
theorem cappedLift_gradeCut_iff (h : X ≤ Y) (hY : Y.2 ≤ g) :
    (R.gradeCut g).CappedLift h ↔ R.CappedLift h :=
  cappedLift_comap_iff (IsLowerEmbedding.gradeCut D g) (D.image_val_below_gradeCut (h.2.trans hY))
    (D.image_val_below_gradeCut hY) rfl

/-- **Lifts of the grade cut from lifts lowered to the grade of the cut.**  A capped lift of the
rows between the pairs `X` and `Y` lowered to the grade `g`, `(X.1, min X.2 g)` and
`(Y.1, min Y.2 g)`, is a capped lift of the grade cut at `g` from `X` to `Y`: the cells of the
grade cut below `X` and `Y` are the cells of the scheme below the lowered pairs, and a cap
self-visible at the grade of `Y` is self-visible at the lower grade. -/
theorem CappedLift.gradeCut (h : X ≤ Y)
    (hl : R.CappedLift (X := (X.1, min X.2 g)) (Y := (Y.1, min Y.2 g))
      ⟨h.1, min_le_min_right g h.2⟩) :
    (R.gradeCut g).CappedLift h :=
  hl.comap (IsLowerEmbedding.gradeCut D g) (D.image_val_below_gradeCut_eq X)
    (D.image_val_below_gradeCut_eq Y) (min_le_left _ _)

/-- **Bountiful rows have bountiful grade cuts** at every positive grade `g`: a capped lift of the
grade cut between graded faces is a capped lift of the scheme between the graded faces lowered to
the grade `g`.  The grade `g` is positive so that the lowered pairs are graded faces; at the grade
`0` a well-formed scheme has an empty grade cut (`IsWellFormed.isEmpty_gradeCut_zero`). -/
theorem IsBountiful.gradeCut (hR : R.IsBountiful) (hg : 0 < g) : (R.gradeCut g).IsBountiful := by
  intro X Y hX hY h
  refine CappedLift.gradeCut h (hR ?_ ?_ _)
  · exact ⟨hX.1, lt_min hX.2.1 hg, (min_le_left _ _).trans hX.2.2⟩
  · exact ⟨hY.1, lt_min hY.2.1 hg, (min_le_left _ _).trans hY.2.2⟩

end Rows

end VaughtConjecture.CellScheme

end

-- VaughtConjecture.Extension.SourcePrefix
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CompletionBelowFullGrade
-- import VaughtConjecture.Extension.GradeCut

/-!
# Source prefixes

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (carrying lawful sections across source prefixes);
Layer 3, 3.1 (the section theorem: a source section of the constructed scheme below a grade);
semantic contract, item 3.

The completion of the coatom amalgam reads the sections it needs in smaller schemes: the amalgam
itself, at every pair whose face is not the ground set, and the scheme reached after the previous
grade, at every pair below that grade.  A **source prefix** at a pair `Z`
(`CellScheme.IsSourcePrefix E D φ Z`) is a lower embedding `φ` of a cell scheme `E` (the source)
into a cell scheme `D` over the same points that keeps scopes and whose image contains every cell
of `D` below `Z`.  Below every pair `X ≤ Z` the cells of `D` are then exactly the images of the
cells of `E` (`IsSourcePrefix.image_below`), identified by `IsSourcePrefix.belowEquiv`, and the rows
of `D` pulled back along `φ` are the rows of `E` there.  The source of a source prefix is the
scheme in which sections are read; it is not the source section of the section theorem (roadmap,
Layer 3, 3.1), which is a section of the constructed scheme, nor a coded source section of the
owner alignment.

* **Carrying lawful sections**: below `X ≤ Z` a labelling is lawful for `D` exactly when its
  transport is lawful for the pulled-back rows (`IsSourcePrefix.isLawfulBelow_iff`), so a
  labelling lawful below `X` in the source is carried to one lawful below `X` in `D` that reads it
  literally at every image cell (`IsSourcePrefix.exists_isLawfulBelow`).  In the other direction,
  along any lower embedding that keeps scopes, a labelling lawful below any pair restricts to one
  lawful below the same pair in the source (`CellScheme.Rows.IsLawfulBelow.comap_of_scope_eq`).
* **Carrying lifts**: between pairs below `Z` the rows of `D` lift capped exactly when the
  pulled-back rows do (`IsSourcePrefix.cappedLift_iff`), with the cap kept at every cell below the
  target, not only at the prescribed cells (`IsSourcePrefix.exists_lift`); bountiful pulled-back
  rows give every lift of `D` between graded faces of the source below `Z`
  (`IsSourcePrefix.cappedLift_of_isBountiful`).
* **Instances**: the identity (`IsSourcePrefix.id`), composites (`IsSourcePrefix.comp`), smaller
  pairs (`IsSourcePrefix.mono`), a lower embedding whose image contains the cells of grade at most
  `g`, at every pair of grade `g` (`IsSourcePrefix.of_grade_le`); the grade cut at `g`, at every
  pair of grade `g` (`isSourcePrefix_gradeCut`), and the inclusion of one grade cut in a higher
  one (`isSourcePrefix_gradeCut_mono`); and the old cells of a completion below the full grade of
  a seed, at every pair whose face is not the ground set
  (`CompletionBelowFullGrade.isSourcePrefix`).  For the last, the completion lifts capped at every
  pair of graded faces off the full face, because the amalgam does
  (`CompletionBelowFullGrade.cappedLift_iff`, `CompletionBelowFullGrade.cappedLift_of_ne_univ`):
  bountifulness of a completion is a statement about lifts to pairs on the full face only.

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Semantic rows and lawful sections are [Kni26, Definitions 2.5.3 and 2.5.4], and bountifulness is
[Kni26, Definition 2.5.14]; the amalgam is [Kni26, Definition 4.3.1], with its bountifulness
[Kni26, Lemma 4.3.2].
-/

universe u

namespace VaughtConjecture.CellScheme

open Finset Label

variable {ι κ μ α : Type*} {D : CellScheme ι α} {E : CellScheme κ α} {F : CellScheme μ α}
  {φ : κ → ι} {ψ : μ → κ} {X Y Z Z' : Finset α × ℕ} {g : ℕ}

/-- A **source prefix** at the pair `Z`: a lower embedding `φ` of the source `E` into `D`, over
the same points, that keeps scopes and whose image contains every cell of `D` below `Z`.  Below
every pair `X ≤ Z` the cells of `D` are then the images of the cells of `E`. -/
structure IsSourcePrefix (E : CellScheme κ α) (D : CellScheme ι α) (φ : κ → ι)
    (Z : Finset α × ℕ) : Prop where
  /-- The cell map is a lower embedding. -/
  isLowerEmbedding : E.IsLowerEmbedding D φ
  /-- The cell map keeps scopes. -/
  scope_eq (t : κ) : D.scope (φ t) = E.scope t
  /-- Every cell of `D` below `Z` is the image of a cell of the source. -/
  mem_range (d : ι) : D.gradedIndex d ≤ Z → d ∈ Set.range φ

namespace IsSourcePrefix

variable (h : E.IsSourcePrefix D φ Z)
include h

/-- A source prefix keeps graded indices. -/
theorem gradedIndex_eq (t : κ) : D.gradedIndex (φ t) = E.gradedIndex t :=
  Prod.ext (h.scope_eq t) (h.isLowerEmbedding.grade_eq t)

/-- The image of a cell lies below a pair exactly when the cell does. -/
theorem mem_below_iff (t : κ) : φ t ∈ D.below X ↔ t ∈ E.below X := by
  rw [mem_below, mem_below, h.gradedIndex_eq]

/-- The images of the cells of the source below any pair lie below that pair. -/
theorem image_below_subset (X : Finset α × ℕ) : φ '' E.below X ⊆ D.below X := by
  rintro _ ⟨t, ht, rfl⟩
  exact (h.mem_below_iff t).mpr ht

/-- **Below a pair `X ≤ Z`, the cells are those of the source**: the cells of `D` below `X` are
exactly the images of the cells of the source below `X`. -/
theorem image_below (hX : X ≤ Z) : φ '' E.below X = D.below X := by
  refine (h.image_below_subset X).antisymm fun d hd ↦ ?_
  obtain ⟨t, rfl⟩ := h.mem_range d (le_trans hd hX)
  exact ⟨t, (h.mem_below_iff t).mp hd, rfl⟩

/-- A source prefix at `Z` is a source prefix at every smaller pair. -/
protected theorem mono (hZ : Z' ≤ Z) : E.IsSourcePrefix D φ Z' :=
  ⟨h.isLowerEmbedding, h.scope_eq, fun d hd ↦ h.mem_range d (le_trans hd hZ)⟩

omit h in
/-- The identity is a source prefix at every pair. -/
protected theorem id (D : CellScheme ι α) (Z : Finset α × ℕ) : D.IsSourcePrefix D id Z :=
  ⟨IsLowerEmbedding.id D, fun _ ↦ rfl, fun d _ ↦ ⟨d, rfl⟩⟩

/-- **Composition**: a source prefix of a source prefix at `Z` is a source prefix at `Z`.  It is
used in the recursion on the grade to read the amalgam inside every scheme reached. -/
theorem comp (hψ : F.IsSourcePrefix E ψ Z) : F.IsSourcePrefix D (φ ∘ ψ) Z where
  isLowerEmbedding := h.isLowerEmbedding.comp hψ.isLowerEmbedding
  scope_eq t := (h.scope_eq (ψ t)).trans (hψ.scope_eq t)
  mem_range d hd := by
    obtain ⟨t, rfl⟩ := h.mem_range d hd
    obtain ⟨s, rfl⟩ := hψ.mem_range t (h.gradedIndex_eq t ▸ hd)
    exact ⟨s, rfl⟩

omit h in
/-- **A prefix at a grade.**  A lower embedding that keeps scopes and whose image contains every
cell of grade at most `g` is a source prefix at every pair of grade `g`.  It is used for the
scheme reached after the grade `g` inside every later scheme of the recursion on the grade. -/
theorem of_grade_le (hφ : E.IsLowerEmbedding D φ) (hscope : ∀ t, D.scope (φ t) = E.scope t)
    (hrange : ∀ d, D.grade d ≤ g → d ∈ Set.range φ) (C : Finset α) :
    E.IsSourcePrefix D φ (C, g) :=
  ⟨hφ, hscope, fun d hd ↦ hrange d hd.2⟩

/-! ### Carrying lawful sections and lifts -/

/-- Below a pair `X ≤ Z`, the cells of the source and those of `D`, identified by the cell map. -/
noncomputable def belowEquiv (hX : X ≤ Z) : E.below X ≃ D.below X :=
  h.isLowerEmbedding.belowEquiv (h.image_below hX)

/-- The identification of the cells below a pair `X ≤ Z` is the cell map. -/
@[simp] theorem coe_belowEquiv (hX : X ≤ Z) (t : E.below X) : (h.belowEquiv hX t : ι) = φ t :=
  rfl

variable {R : D.Rows.{u}}

/-- **Lawfulness below a pair `X ≤ Z`** is the same for `D` and for the source with the
pulled-back rows, along the identification of the cells below `X`.  It is used to carry a lawful
section between the scheme reached after a grade and the next one. -/
theorem isLawfulBelow_iff (hX : X ≤ Z) {r : D.below X → Label.{u}} :
    (R.comap h.isLowerEmbedding).IsLawfulBelow X (r ∘ h.belowEquiv hX) ↔ R.IsLawfulBelow X r :=
  Rows.isLawfulBelow_comap_iff _ _

/-- **Carrying a lawful section across a source prefix.**  A labelling lawful below `X ≤ Z` for
the pulled-back rows is carried to a labelling lawful below `X` for `D` that reads it literally at
the image of every cell.  It is used in the one-grade step to place a prescription of the scheme
reached after the previous grade in the next one. -/
theorem exists_isLawfulBelow (hX : X ≤ Z) {s : E.below X → Label.{u}}
    (hs : (R.comap h.isLowerEmbedding).IsLawfulBelow X s) :
    ∃ r : D.below X → Label.{u}, R.IsLawfulBelow X r ∧ ∀ t, r (h.belowEquiv hX t) = s t := by
  refine ⟨s ∘ (h.belowEquiv hX).symm, (h.isLawfulBelow_iff hX).mp ?_, fun t ↦ ?_⟩
  · simpa [Function.comp_assoc] using hs
  · simp

/-- **Lifts across a source prefix**: between pairs `X ≤ Y ≤ Z`, the rows of `D` lift capped
exactly when the pulled-back rows do.  It is used in the recursion on the grade to obtain the
lifts of each scheme below the grade being built from those of the scheme reached before. -/
theorem cappedLift_iff (hXY : X ≤ Y) (hY : Y ≤ Z) :
    (R.comap h.isLowerEmbedding).CappedLift hXY ↔ R.CappedLift hXY :=
  Rows.cappedLift_comap_iff _ (h.image_below (hXY.trans hY)) (h.image_below hY) rfl

/-- **A lift across a source prefix, coordinate by coordinate.**  If the pulled-back rows lift
capped from `X` to `Y ≤ Z`, then for a cap `c` self-visible at the grade of `Y`, a prescription `p`
lawful below `X`, and an ambient `q` lawful below `Y` with the same observation at `c` below `X`,
some `r` lawful below `Y` for `D` reads `p` literally below `X` and keeps the observation of `q` at
`c` at every cell below `Y`, not only at the cells of `X`.  It is the form in which the recursion on
the grade uses the lifts of the scheme reached before. -/
theorem exists_lift (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hl : (R.comap h.isLowerEmbedding).CappedLift hXY)
    {c : Label.{u}} (hc : IsSelfVisible Y.2 c) {p : D.below X → Label.{u}}
    {q : D.below Y → Label.{u}} (hp : R.IsLawfulBelow X p) (hq : R.IsLawfulBelow Y q)
    (hpq : ∀ d, min (q (Set.inclusion (D.below_mono hXY) d)) c = min (p d) c) :
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧ (∀ d, min (r d) c = min (q d) c) ∧
      ∀ d, r (Set.inclusion (D.below_mono hXY) d) = p d :=
  (Rows.cappedLift_iff_forall_exists hXY).mp ((h.cappedLift_iff hXY hYZ).mp hl) c hc p q hp hq hpq

/-- **Lifts from a bountiful source**: if the pulled-back rows are bountiful, the rows of `D` lift
capped between any two graded faces `X ≤ Y` of the source with `Y ≤ Z`. -/
theorem cappedLift_of_isBountiful (hE : (R.comap h.isLowerEmbedding).IsBountiful)
    (hX : X ∈ E.gradedFaces) (hY : Y ∈ E.gradedFaces) (hXY : X ≤ Y) (hYZ : Y ≤ Z) :
    R.CappedLift hXY :=
  (h.cappedLift_iff hXY hYZ).mp (hE hX hY hXY)

end IsSourcePrefix

/-! ### Restricting lawful sections to the source -/

/-- A lower embedding that keeps scopes keeps graded indices. -/
theorem IsLowerEmbedding.gradedIndex_eq_of_scope_eq (hφ : E.IsLowerEmbedding D φ)
    (hscope : ∀ t, D.scope (φ t) = E.scope t) (t : κ) : D.gradedIndex (φ t) = E.gradedIndex t :=
  Prod.ext (hscope t) (hφ.grade_eq t)

/-- Along a lower embedding that keeps scopes, the image of a cell below a pair lies below it. -/
theorem IsLowerEmbedding.mem_below_of_scope_eq (hφ : E.IsLowerEmbedding D φ)
    (hscope : ∀ t, D.scope (φ t) = E.scope t) {t : κ} (ht : t ∈ E.below X) : φ t ∈ D.below X :=
  (show D.gradedIndex (φ t) ≤ X from hφ.gradedIndex_eq_of_scope_eq hscope t ▸ ht)

/-- Along a lower embedding that keeps scopes, the induced map of the cells below a pair is a lower
embedding of the schemes of cells below it. -/
theorem IsLowerEmbedding.below_of_scope_eq (hφ : E.IsLowerEmbedding D φ)
    (hscope : ∀ t, D.scope (φ t) = E.scope t) (X : Finset α × ℕ) :
    (E.reindex ((↑) : E.below X → κ)).IsLowerEmbedding (D.reindex ((↑) : D.below X → ι))
      (fun t ↦ ⟨φ t, hφ.mem_below_of_scope_eq hscope t.2⟩) := by
  refine ⟨fun a b hab ↦ Subtype.ext (hφ.injective (Subtype.mk.inj hab)), fun t ↦ hφ.grade_eq t,
    fun a b ↦ hφ.le_iff a b, fun t d hd ↦ ?_⟩
  obtain ⟨s, hs⟩ := hφ.mem_range t d hd
  have hsX : E.gradedIndex s ≤ X := by
    rw [← hφ.gradedIndex_eq_of_scope_eq hscope s, hs]
    exact d.2
  exact ⟨⟨s, hsX⟩, Subtype.ext hs⟩

/-- **Restricting a lawful labelling to the source**: along a lower embedding that keeps scopes, a
labelling lawful below any pair restricts to one lawful below the same pair for the pulled-back
rows.  It is used in the one-grade step to read an ambient section of the scheme being built in
the scheme reached before. -/
theorem Rows.IsLawfulBelow.comap_of_scope_eq {R : D.Rows.{u}} (hφ : E.IsLowerEmbedding D φ)
    (hscope : ∀ t, D.scope (φ t) = E.scope t) {r : D.below X → Label.{u}}
    (hr : R.IsLawfulBelow X r) :
    (R.comap hφ).IsLawfulBelow X fun t ↦ r ⟨φ t, hφ.mem_below_of_scope_eq hscope t.2⟩ :=
  (Rows.isLawfulBelow_iff.mp hr).comap (hφ.below_of_scope_eq hscope X)

/-! ### Instances -/

variable (D) in
/-- **The grade cut is a source prefix** at every pair of its grade. -/
theorem isSourcePrefix_gradeCut (C : Finset α) (g : ℕ) :
    (D.gradeCut g).IsSourcePrefix D Subtype.val (C, g) :=
  ⟨IsLowerEmbedding.gradeCut D g, fun _ ↦ rfl, fun d hd ↦ ⟨⟨d, hd.2⟩, rfl⟩⟩

variable (D) in
/-- **Nested grade cuts**: for `g ≤ g'`, the grade cut at `g` is a source prefix of the grade cut
at `g'` at every pair of grade `g`. -/
theorem isSourcePrefix_gradeCut_mono {g g' : ℕ} (hgg : g ≤ g') (C : Finset α) :
    (D.gradeCut g).IsSourcePrefix (D.gradeCut g')
      (fun d : {d // D.grade d ≤ g} ↦ (⟨d.1, d.2.trans hgg⟩ : {d // D.grade d ≤ g'})) (C, g) :=
  ⟨IsLowerEmbedding.gradeCut_mono D hgg, fun _ ↦ rfl, fun d hd ↦ ⟨⟨d.1, hd.2⟩, rfl⟩⟩

end VaughtConjecture.CellScheme

namespace VaughtConjecture.CompletionBelowFullGrade

open Finset CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} (F : CompletionBelowFullGrade I)
  {X Y : Finset (Fin (m + 2)) × ℕ}

/-- **The amalgam is a source prefix of a completion** at every pair whose face is not the ground
set: the cells below such a pair have proper scope, so they are old. -/
theorem isSourcePrefix (hX : X.1 ≠ univ) :
    I.amalgam.toCellScheme.IsSourcePrefix F.scheme.toCellScheme F.embed X :=
  ⟨F.isLowerEmbedding, F.scope_embed, fun d hd ↦ F.mem_range_embed d fun he ↦
    hX (univ_subset_iff.mp (he ▸ (hd.1 : F.scheme.toCellScheme.scope d ⊆ X.1)))⟩

/-- **Lifts off the full face**: between pairs `X ≤ Y` whose larger face is not the ground set, the
rows of a completion lift capped exactly when those of the amalgam do. -/
theorem cappedLift_iff (hXY : X ≤ Y) (hY : Y.1 ≠ univ) :
    F.scheme.rows.CappedLift hXY ↔ I.amalgam.rows.CappedLift hXY := by
  rw [← F.comap_rows]
  exact ((F.isSourcePrefix hY).cappedLift_iff hXY le_rfl).symm

/-- **A completion lifts off the full face**: between graded faces `X ≤ Y` with `Y` not on the
ground set, the rows of a completion below the full grade lift capped, since those of the amalgam
are bountiful.  With `CellScheme.Rows.isBountiful_of_coatoms`, bountifulness of a completion
reduces to the lifts from each coatom to the full face at every grade; it is used in the recursion
on the grade to reduce the bountifulness of each scheme reached to those lifts. -/
theorem cappedLift_of_ne_univ (hX : X ∈ F.scheme.toCellScheme.gradedFaces)
    (hY : Y ∈ F.scheme.toCellScheme.gradedFaces) (hXY : X ≤ Y) (hYne : Y.1 ≠ univ) :
    F.scheme.rows.CappedLift hXY :=
  (F.cappedLift_iff hXY hYne).mpr (I.isBountiful ⟨F.faces_eq ▸ hX.1, hX.2⟩
    ⟨F.faces_eq ▸ hY.1, hY.2⟩ hXY)

end VaughtConjecture.CompletionBelowFullGrade

end

-- VaughtConjecture.Extension.Restoration
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Extension.SourcePrefix

/-!
# Restoration of lower prescriptions, and the one-grade lift

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.4 (the restoration of lower prescriptions, the prescribed
labels at the grades below the one being built; each lift preserves its cap on every coordinate);
Layer 1 (bountifulness, cap by cap); semantic contract, item 3 (capped observations need not be
lawful).

Everything here holds for arbitrary semantic rows `R` of a cell scheme `D`; no consistency,
bountifulness, or completeness is assumed unless it is a hypothesis.  The completion of the coatom
amalgam builds the cells of each grade `j + 1` after those of the grades `≤ j`, and must lift a
lawful prescription `p` below a pair `X = (C, j + 1)` to a lawful labelling below `Y = (B, j + 1)`,
`C ⊆ B`, keeping at a cap `c` the observation of a labelling `q` lawful below `Y` (the **ambient**
labelling of the lift).

**Caps, coordinate by coordinate.**  Agreement of two labels capped at `M` gives their agreement
capped at every `c ≤ M` (`Label.min_eq_min_of_le`).  Every lift below states its cap at every cell
below the target pair (the prescribed cells, the other old cells, and the new cells alike), not
only at the target cell.

**The splice** (`CellScheme.splice`).  For a grade `j` and labellings `q` (upper) and `v` (lower)
of the cells, `D.splice j q v` is `v` at the cells of grade at most `j` and `q` above.  If `q` is
lawful below `(B, J)`, `v` is lawful below `(B, j)`, the values of `q` above the grade `j` are at
most `M`, and `v` agrees with `q` capped at `M` below `(B, j)`, the splice is lawful below
`(B, J)` (`CellScheme.Rows.IsLawfulBelow.splice`) and agrees with `q` capped at `M` at every cell
below `(B, J)` (`CellScheme.min_splice_eq`).  Availability stays on one side of the splice, since
its witnesses have the grade of the requesting cell; no visibility of `M` is used.

**Owners.**  An owner is a cell together with its row (roadmap, Layer 3, 3.1).  Below a graded
face `X` at which some cell sits, on finitely many cells, a lawful prescription has an **owner of
the prescription** (`CellScheme.Rows.IsLawfulBelow.exists_owner`): an owner of graded index `X`
whose label is at least that of every prescribed cell of the grade of `X`, by availability.  Its
label is self-visible at that grade
(`CellScheme.Rows.IsLawfulBelow.isSelfVisible_of_gradedIndex_eq`), and its locality reads the
prescription capped at its label.  An **owner-capped lift** is a lawful
labelling below `Y` that reads the prescription capped at the owner label below `X` and keeps the
ambient observation at the cap at every cell below `Y`; the rows **have owner-capped lifts** at a
cap `c` (`CellScheme.Rows.HasOwnerCappedLifts`) when one exists for every prescription, ambient,
and owner whose label exceeds `c`.  At the cap `⊥` the ambient condition is empty, and an
owner-capped lift is a lawful extension of the prescription capped at the owner label.

**Restoration** (`CellScheme.Rows.exists_restoration`).  Let `X ≤ Y`, `j ≤ X.2`, and suppose
the rows lift capped from `(X.1, j)` to `(Y.1, j)` (the **lift at the lower grade**; in the
recursion on the grade, it is the lift of the scheme reached after the grade `j`,
`CellScheme.Rows.cappedLift_gradeCut_iff`).  Let `p` be lawful below `X`, `w` lawful below `Y` with
`w = min p M` on the cells below `X` (an owner-capped lift when `M` is the owner label), `M`
self-visible at the grade of `Y`, and `p` at most `M` at the cells of grade above `j`.  Then some
`r` lawful below `Y` restores `p` literally on the cells below `X`, agrees with `w` capped at `M`
at every cell below `Y`, and is at most `M` above the grade `j`: cap `w` at `M`, lift its lower
part with the prescription below `(X.1, j)` by the lift at the lower grade, and splice.  The lower
prescribed labels may exceed `M`, be pairwise distinct, be the formal top, and need not be
self-visible at the grade of `Y` (`VaughtConjecture.Extension.LiftingExamples` restores the formal
top below a cap `2`).

**The lift below the cap** (`CellScheme.Rows.exists_lift_of_le_cap`): when the prescription is at
most the cap `c` above the grade `j`, the lift at the lower grade alone gives the capped lift from
`X` to `Y` (restoration with `w = min q c`).

**The one-grade lift** (`CellScheme.Rows.cappedLift_of_ownerCappedLift`): from the lift at the
lower grade `j` and owner-capped lifts at every cap self-visible at `j + 1`, the rows lift capped
from `(C, j + 1)` to `(B, j + 1)`.  When the owner label is at most the cap, the lift is the lift
below the cap and no owner-capped lift is used; otherwise the owner-capped lift is restored at the
owner label.  The owner-capped lifts themselves depend on the rows of the new cells; they are the
subject of the owner alignment of the completion (`VaughtConjecture.Extension.OwnerCappedLift`),
under hypotheses on those rows.

## Placement

Checkpoint 2.4 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Lawful sections are [Kni26, Definition 2.5.4], with availability its second clause; bountifulness
is [Kni26, Definition 2.5.14]; capping is [Kni26, Lemma 2.5.8].
-/

universe u

namespace VaughtConjecture

open Label

/-! ### Caps, coordinate by coordinate -/

/-- **Agreement at a cap gives agreement at every smaller cap**, label by label: if `x` and `y`
agree capped at `M`, they agree capped at every `c ≤ M`.  It is used to pass from the cap of a
restoration to the cap of a lift, at every coordinate. -/
theorem Label.min_eq_min_of_le {x y M c : Label.{u}} (h : min x M = min y M) (hc : c ≤ M) :
    min x c = min y c := by
  simpa only [min_assoc, min_eq_right hc] using congrArg (fun z ↦ min z c) h

namespace CellScheme

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}} {X Y : Finset α × ℕ}
  {B : Finset α} {j J : ℕ}

/-! ### The splice -/

variable (D) in
/-- The **splice** at the grade `j` of an upper labelling `q` and a lower labelling `v` of the
cells: `v` at the cells of grade at most `j`, and `q` above. -/
def splice (j : ℕ) (q v : ι → Label.{u}) (d : ι) : Label.{u} :=
  if D.grade d ≤ j then v d else q d

/-- The splice is the lower labelling at the cells of grade at most `j`. -/
theorem splice_of_le {q v : ι → Label.{u}} {d : ι} (h : D.grade d ≤ j) :
    D.splice j q v d = v d :=
  ite_eq_left h

/-- The splice is the upper labelling at the cells of grade above `j`. -/
theorem splice_of_lt {q v : ι → Label.{u}} {d : ι} (h : j < D.grade d) :
    D.splice j q v d = q d :=
  ite_eq_right h.not_ge

/-- **The splice keeps the cap at every cell**: if the lower labelling agrees with the upper one
capped at `M` at the cells below `(B, j)`, the splice agrees with the upper labelling capped at
`M` at every cell whose scope lies in `B`. -/
theorem min_splice_eq {q v : ι → Label.{u}} {M : Label.{u}}
    (hag : ∀ d ∈ D.below (B, j), min (v d) M = min (q d) M) {d : ι} (hd : D.scope d ⊆ B) :
    min (D.splice j q v d) M = min (q d) M := by
  by_cases h : D.grade d ≤ j
  · rw [splice_of_le h]
    exact hag d ⟨hd, h⟩
  · rw [splice_of_lt (not_le.mp h)]

namespace Rows

/-- **The splice is lawful.**  Let `q` be lawful below `(B, J)` and `v` lawful below `(B, j)`.  If
the values of `q` at the cells of grade above `j` are at most `M` and `v` agrees with `q` capped
at `M` below `(B, j)`, the splice of `q` and `v` at `j` is lawful below `(B, J)`.  It places a
lower lift inside a lawful upper labelling without changing any upper locality, and is used to
restore the lower prescriptions of a lift in the one-grade step. -/
theorem IsLawfulBelow.splice {q v : ι → Label.{u}} {M : Label.{u}}
    (hq : R.IsLawfulBelow (B, J) fun d ↦ q d) (hv : R.IsLawfulBelow (B, j) fun d ↦ v d)
    (hbound : ∀ d ∈ D.below (B, J), j < D.grade d → q d ≤ M)
    (hag : ∀ d ∈ D.below (B, j), min (v d) M = min (q d) M) :
    R.IsLawfulBelow (B, J) fun d ↦ D.splice j q v d := by
  obtain ⟨hoq, hlq, haq⟩ := isLawfulBelow_iff_forall.mp hq
  obtain ⟨hov, hlv, hav⟩ := isLawfulBelow_iff_forall.mp hv
  refine isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · by_cases h : D.grade d ≤ j
    · rw [splice_of_le h]
      exact hov d ⟨hd.1, h⟩
    · rw [splice_of_lt (not_le.mp h)]
      exact hoq d hd
  · by_cases h : D.grade s ≤ j
    · -- Every cell below a low cell is low: the locality of `v`.
      have he : (fun d : D.below (D.gradedIndex s) ↦ min (D.splice j q v d) (D.splice j q v s)) =
          fun d : D.below (D.gradedIndex s) ↦ min (v d) (v s) := by
        funext d
        rw [splice_of_le h, splice_of_le ((d.2.2 : D.grade d.1 ≤ D.grade s).trans h)]
      rw [he]
      exact hlv s ⟨hs.1, h⟩
    · -- Above `j` the locality is that of `q`: below the label of `s`, which is at most `M`,
      -- the lower values read as the upper ones.
      have hsM : q s ≤ M := hbound s hs (not_le.mp h)
      have he : (fun d : D.below (D.gradedIndex s) ↦ min (D.splice j q v d) (D.splice j q v s)) =
          fun d : D.below (D.gradedIndex s) ↦ min (q d) (q s) := by
        funext d
        rw [splice_of_lt (not_le.mp h)]
        exact Label.min_eq_min_of_le (min_splice_eq hag ((d.2.1 : D.scope d.1 ⊆ D.scope s).trans
          hs.1)) hsM
      rw [he]
      exact hlq s hs
  · by_cases h : D.grade t ≤ j
    · have hsj : D.grade s ≤ j := hg ▸ h
      obtain ⟨w, hw, hle⟩ := hav s t ⟨ht.1, h⟩ hst hg
      have hwj : D.grade w ≤ j := (congrArg Prod.snd hw).le.trans h
      refine ⟨w, hw, ?_⟩
      rwa [splice_of_le hsj, splice_of_le hwj]
    · have hsj : j < D.grade s := hg ▸ not_le.mp h
      obtain ⟨w, hw, hle⟩ := haq s t ht hst hg
      have hwj : j < D.grade w := by
        rw [show D.grade w = D.grade t from congrArg Prod.snd hw]
        exact not_le.mp h
      refine ⟨w, hw, ?_⟩
      rwa [splice_of_lt hsj, splice_of_lt hwj]

/-! ### Restoration -/

/-- **Restoration of the lower prescriptions.**  Let `X ≤ Y` be pairs and `j` at most the grade of
`X`, and suppose the rows lift capped from `(X.1, j)` to `(Y.1, j)` (the lift at the lower
grade).  Let `p` be lawful below `X` (the prescription), `M` self-visible at the grade of `Y`, and
`w` lawful below `Y` reading `p` capped at `M` on the cells below `X` (an owner-capped lift), with
`p` at most `M` at the prescribed cells of grade above `j`.  Then some `r` lawful below `Y`

* reads `p` literally on the cells below `X`,
* agrees with `w` capped at `M` at every cell below `Y`, and
* is at most `M` at the cells of grade above `j`.

The prescribed labels of grade at most `j` may exceed `M`, be pairwise distinct, be the formal top,
and need not be self-visible at the grade of `Y`.  It is used in the one-grade step to restore the
prescribed labels at the grades below the one being built after an owner-capped lift. -/
theorem exists_restoration (hXY : X ≤ Y) (hj : j ≤ X.2)
    (hlift : R.CappedLift (X := (X.1, j)) (Y := (Y.1, j)) ⟨hXY.1, le_rfl⟩)
    {p : D.below X → Label.{u}} (hp : R.IsLawfulBelow X p)
    {w : D.below Y → Label.{u}} (hw : R.IsLawfulBelow Y w)
    {M : Label.{u}} (hM : IsSelfVisible Y.2 M)
    (hread : ∀ e, w (Set.inclusion (D.below_mono hXY) e) = min (p e) M)
    (hhigh : ∀ e : D.below X, j < D.grade e → p e ≤ M) :
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ e, r (Set.inclusion (D.below_mono hXY) e) = p e) ∧
      (∀ d, min (r d) M = min (w d) M) ∧
      ∀ d : D.below Y, j < D.grade d → r d ≤ M := by
  classical
  have hjY : j ≤ Y.2 := hj.trans hXY.2
  -- Cap the owner-capped lift at `M`, and lift its lower part with the lower prescription.
  set v : D.below Y → Label.{u} := fun d ↦ min (w d) M with hv_def
  have hv : R.IsLawfulBelow Y v := hw.min_const_of_isSelfVisible hM
  have hXl : ((X.1, j) : Finset α × ℕ) ≤ X := ⟨subset_rfl, hj⟩
  have hYl : ((Y.1, j) : Finset α × ℕ) ≤ Y := ⟨subset_rfl, hjY⟩
  have hl : ((X.1, j) : Finset α × ℕ) ≤ (Y.1, j) := ⟨hXY.1, le_rfl⟩
  -- The lower prescription agrees with the capped lift at `M`.
  have hagree (d : D.below (X.1, j)) :
      min ((p ∘ Set.inclusion (D.below_mono hXl)) d) M =
        min ((v ∘ Set.inclusion (D.below_mono hYl)) (Set.inclusion (D.below_mono hl) d)) M := by
    have h := hread ⟨d.1, le_trans d.2 hXl⟩
    -- Unfold the compositions with the inclusions of lower sets.
    change min (p ⟨d.1, _⟩) M = min (min (w ⟨d.1, _⟩) M) M
    rw [h, min_assoc, min_self, min_assoc, min_self]
  obtain ⟨s, ⟨hs, hsM⟩, hsp⟩ := hlift M (hM.mono hjY) (v ∘ Set.inclusion (D.below_mono hYl))
    (hv.mono hYl) ⟨hp.mono hXl, hagree⟩
  -- Splice the lower lift into the capped lift.
  have hag (d : ι) (hd : d ∈ D.below (Y.1, j)) :
      min (Rows.extendBot (Y.1, j) s d) M = min (Rows.extendBot Y v d) M := by
    rw [extendBot_of_mem s hd, extendBot_of_mem v (le_trans hd hYl)]
    exact hsM ⟨d, hd⟩
  have hsplice := IsLawfulBelow.splice (R := R) (B := Y.1) (J := Y.2) (j := j) (M := M)
    (q := Rows.extendBot Y v) (v := Rows.extendBot (Y.1, j) s)
    (isLawfulBelow_extendBot.mpr hv) (isLawfulBelow_extendBot.mpr hs)
    (fun d hd _ ↦ by rw [extendBot_of_mem v hd]; exact min_le_right _ _) hag
  refine ⟨fun d ↦ D.splice j (Rows.extendBot Y v) (Rows.extendBot (Y.1, j) s) d, hsplice,
    fun e ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · -- The labelling at the inclusion of `e` is the splice at the cell `e`.
    change D.splice j (Rows.extendBot Y v) (Rows.extendBot (Y.1, j) s) e.1 = p e
    by_cases he : D.grade e.1 ≤ j
    · have heX : e.1 ∈ D.below (X.1, j) := ⟨e.2.1, he⟩
      rw [splice_of_le he, extendBot_of_mem s (le_trans heX hl)]
      exact congrFun hsp ⟨e.1, heX⟩
    · rw [splice_of_lt (not_le.mp he), extendBot_of_mem v (D.below_mono hXY e.2)]
      -- Unfold `v` at the inclusion of `e`.
      change min (w (Set.inclusion (D.below_mono hXY) e)) M = p e
      rw [hread e, min_assoc, min_self, min_eq_left (hhigh e (not_le.mp he))]
  · have h := min_splice_eq (D := D) (B := Y.1) (j := j) (M := M) hag d.2.1
    rw [extendBot_of_mem v d.2] at h
    exact h.trans (min_assoc _ _ _ |>.trans (by rw [min_self]))
  · -- The labelling at `d` is the splice at the cell `d`.
    change D.splice j (Rows.extendBot Y v) (Rows.extendBot (Y.1, j) s) d.1 ≤ M
    rw [splice_of_lt hd, extendBot_of_mem v d.2]
    exact min_le_right _ _

/-- **The lift below the cap.**  Let `X ≤ Y`, `j` at most the grade of `X`, and suppose the rows
lift capped from `(X.1, j)` to `(Y.1, j)`.  For a cap `c` self-visible at the grade of `Y`, a
prescription `p` lawful below `X` that is at most `c` at its cells of grade above `j`, and a lawful
`q` below `Y` with the same observation at `c` below `X`, some `r` lawful below `Y` reads `p`
literally below `X` and has the observation of `q` at `c` at every cell below `Y`.  It is the
one-grade lift when the owner label is at most the cap. -/
theorem exists_lift_of_le_cap (hXY : X ≤ Y) (hj : j ≤ X.2)
    (hlift : R.CappedLift (X := (X.1, j)) (Y := (Y.1, j)) ⟨hXY.1, le_rfl⟩)
    {p : D.below X → Label.{u}} (hp : R.IsLawfulBelow X p)
    {q : D.below Y → Label.{u}} (hq : R.IsLawfulBelow Y q)
    {c : Label.{u}} (hc : IsSelfVisible Y.2 c)
    (hag : ∀ e, min (q (Set.inclusion (D.below_mono hXY) e)) c = min (p e) c)
    (hhigh : ∀ e : D.below X, j < D.grade e → p e ≤ c) :
    ∃ r : D.below Y → Label.{u}, R.IsLawfulBelow Y r ∧
      (∀ d, min (r d) c = min (q d) c) ∧
      ∀ e, r (Set.inclusion (D.below_mono hXY) e) = p e := by
  obtain ⟨r, hr, hrp, hrc, -⟩ := exists_restoration hXY hj hlift hp
    (hq.min_const_of_isSelfVisible hc) hc (fun e ↦ (hag e).trans rfl) hhigh
  exact ⟨r, hr, fun d ↦ (hrc d).trans (by rw [min_assoc, min_self]), hrp⟩

/-! ### Owners, and the one-grade lift -/

/-- **The owner of a prescription.**  Below a graded face `X` at which some cell sits, on finitely
many cells, a lawful prescription `p` has an owner: a cell of graded index `X` whose label is at
least that of every prescribed cell of the grade of `X`.  It is a cell of graded index `X` of
largest label; availability bounds every prescribed label of that grade by the label of a cell of
graded index `X`.  It is used in the one-grade step to choose the cap of the restoration. -/
theorem IsLawfulBelow.exists_owner [Finite (D.below X)] {p : D.below X → Label.{u}}
    (hp : R.IsLawfulBelow X p) (hX : ∃ c, D.gradedIndex c = X) :
    ∃ o : D.below X, D.gradedIndex o = X ∧ ∀ e : D.below X, D.grade e = X.2 → p e ≤ p o := by
  classical
  have := Fintype.ofFinite (D.below X)
  obtain ⟨c, hc⟩ := hX
  set S : Finset (D.below X) := Finset.univ.filter fun o ↦ D.gradedIndex o = X
  have hcS : (⟨c, hc.le⟩ : D.below X) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  obtain ⟨o, hoS, ho⟩ := Finset.exists_max_image S p ⟨_, hcS⟩
  refine ⟨o, (Finset.mem_filter.mp hoS).2, fun e he ↦ ?_⟩
  obtain ⟨u, hu, hle⟩ := (isLawfulBelow_iff.mp hp).availability e ⟨c, hc.le⟩
    ((e.2.1 : D.scope e ⊆ X.1).trans (congrArg Prod.fst hc).ge)
    (he.trans (congrArg Prod.snd hc).symm)
  exact hle.trans (ho u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans hc⟩))

/-- The label of an owner is self-visible at the grade of the pair. -/
theorem IsLawfulBelow.isSelfVisible_of_gradedIndex_eq {p : D.below X → Label.{u}}
    (hp : R.IsLawfulBelow X p) {o : D.below X} (ho : D.gradedIndex o = X) :
    IsSelfVisible X.2 (p o) :=
  (congrArg Prod.snd ho) ▸ (isLawfulBelow_iff.mp hp).orderly o

/-- The rows **have owner-capped lifts** from `(C, j + 1)` to `(B, j + 1)` at the cap `c`: for
every prescription `p` lawful below `(C, j + 1)`, every ambient `q` lawful below `(B, j + 1)` with
the same observation at `c` below `(C, j + 1)`, and every owner `o` of `p` (of graded index
`(C, j + 1)`, with label at least that of every prescribed cell of the grade `j + 1`) whose label
exceeds `c`, some labelling lawful below `(B, j + 1)` reads `p` capped at the label of `o` below
`(C, j + 1)` and has the observation of `q` at `c` at every cell below `(B, j + 1)`.  At the cap
`⊥` the condition on the ambient is empty.  It is the hypothesis of the one-grade lift that the
owner alignment of the completion proves. -/
def HasOwnerCappedLifts (R : D.Rows.{u}) {C : Finset α} (hCB : C ⊆ B) (j : ℕ) (c : Label.{u}) :
    Prop :=
  ∀ (p : D.below (C, j + 1) → Label.{u}) (q : D.below (B, j + 1) → Label.{u}),
    R.IsLawfulBelow (C, j + 1) p → R.IsLawfulBelow (B, j + 1) q →
    (∀ e, min (q (Set.inclusion (D.below_mono
      (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) e)) c = min (p e) c) →
    ∀ o : D.below (C, j + 1), D.gradedIndex o = (C, j + 1) →
    (∀ e : D.below (C, j + 1), D.grade e = j + 1 → p e ≤ p o) → c < p o →
    ∃ w : D.below (B, j + 1) → Label.{u}, R.IsLawfulBelow (B, j + 1) w ∧
      (∀ e, w (Set.inclusion (D.below_mono
        (show ((C, j + 1) : Finset α × ℕ) ≤ (B, j + 1) from ⟨hCB, le_rfl⟩)) e) =
          min (p e) (p o)) ∧
      ∀ d, min (w d) c = min (q d) c

/-- **The one-grade lift.**  Let `C ⊆ B`, with finitely many cells below `(C, j + 1)`, some cell of
graded index `(C, j + 1)`, and a capped lift of the rows from `(C, j)` to `(B, j)` (the lift at
the lower grade).  If the rows have owner-capped lifts from `(C, j + 1)` to `(B, j + 1)` at every
cap self-visible at `j + 1`, they lift capped from `(C, j + 1)` to `(B, j + 1)`.  An owner label at
most the cap needs no owner-capped lift (the lift below the cap); otherwise the owner-capped lift is
restored at the owner label.  It is the step of the recursion on the grade that proves the lifts
to the pairs of the grade being built. -/
theorem cappedLift_of_ownerCappedLift {C : Finset α} [Finite (D.below (C, j + 1))]
    (hCB : C ⊆ B) (hX : ∃ c, D.gradedIndex c = (C, j + 1))
    (hlift : R.CappedLift (X := (C, j)) (Y := (B, j)) ⟨hCB, le_rfl⟩)
    (hown : ∀ c : Label.{u}, IsSelfVisible (j + 1) c → R.HasOwnerCappedLifts hCB j c) :
    R.CappedLift (X := (C, j + 1)) (Y := (B, j + 1)) ⟨hCB, le_rfl⟩ := by
  refine (cappedLift_iff_forall_exists _).mpr fun c hc p q hp hq hag ↦ ?_
  obtain ⟨o, ho, hop⟩ := hp.exists_owner hX
  -- A prescribed cell of grade above `j` below `(C, j + 1)` has the grade `j + 1`.
  have hgrade (e : D.below (C, j + 1)) (he : j < D.grade e) : D.grade e = j + 1 :=
    le_antisymm e.2.2 he
  rcases le_or_gt (p o) c with hoc | hoc
  · -- The lift below the cap.
    obtain ⟨r, hr, hrc, hrp⟩ := exists_lift_of_le_cap (X := (C, j + 1)) (Y := (B, j + 1))
      ⟨hCB, le_rfl⟩ (Nat.le_succ j) hlift hp hq hc hag
      fun e he ↦ (hop e (hgrade e he)).trans hoc
    exact ⟨r, hr, hrc, hrp⟩
  · -- The owner-capped lift, restored at the owner label.
    obtain ⟨w, hw, hwp, hwc⟩ := hown c hc p q hp hq hag o ho hop hoc
    obtain ⟨r, hr, hrp, hrM, -⟩ := exists_restoration (X := (C, j + 1)) (Y := (B, j + 1))
      ⟨hCB, le_rfl⟩ (Nat.le_succ j) hlift hp hw (hp.isSelfVisible_of_gradedIndex_eq ho) hwp
      fun e he ↦ hop e (hgrade e he)
    exact ⟨r, hr, fun d ↦ (Label.min_eq_min_of_le (hrM d) hoc.le).trans (hwc d), hrp⟩

end Rows

end CellScheme

end VaughtConjecture

end

-- VaughtConjecture.Extension.CanonicalCode
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CapTransport
-- import VaughtConjecture.Extension.Coding
-- import VaughtConjecture.Extension.Restoration
-- import VaughtConjecture.Extension.SectionTheorem

/-!
# The canonical code, the grid, and agreement heights

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.5 (the two small arities: the catalogue of the field
layer); semantic contract, item 3.

The scalar part of the field layer (`VaughtConjecture.Extension.FieldLayer`): the canonical code of
a labelling whose values are self-visible at a grade `k`, its literal-reading decoder, the grid of
the field layer, and agreement heights.  The orbit code of
`VaughtConjecture.Extension.OrbitCode`, which also handles values that are not self-visible at
`k`, agrees with the canonical code on labellings whose values are self-visible at `k`.

**The canonical code** (`Label.canonicalCode k w`).  The **canonical point** of rank `r` at grade
`k` is the grid point `ω * (2 r - 1) + k` (`Label.canonicalPoint`, `Label.gridPoint`); the
**value rank** of a label `x` for a labelling `w` is the number of distinct values of `w` other
than bottom that are at most `x` (`Label.valueRank`).  The canonical code sends bottom to bottom
and every other value of `w` to the canonical point of its value rank, so the values of rank
`1, 2, 3, …` occupy the blocks `1, 3, 5, …`; a labelling is **canonical** when it is its own
canonical code.  On values self-visible at `k`:

* it is lawful when `w` is (`CellScheme.Rows.IsLawful.canonicalCode`: the canonical map is a
  witness bounded by grade `k` that sends only bottom to bottom), short at `k`, never the formal
  top, bottom exactly where `w` is, and keeps the order of the values;
* **N1, idempotence** (`Label.canonicalCode_canonicalCode`);
* **N2, prefix stability** (`Label.canonicalCode_eq_of_min_eq`): labellings that agree capped at a
  label `h` have the same code at the cells below `h`;
* **N3, relative room** (`Label.min_canonicalCode_eq`): if `w` agrees with a canonical `a` capped
  at `h`, so does the canonical code of `w`.  The values of `w` below `h` are those of `a`, with
  the same ranks; a value of `w` at least `h` has a larger rank than all of them, so its code is at
  least the least value of `a` at least `h`, which is canonical of that rank.  This is what a
  catalogue of all short coded labellings lacks
  (`VaughtConjecture.Extension.SmallArityExamples`, R1).

The flattened source `Label.flattenedSource (univ.image w) k w` of
`VaughtConjecture.Extension.FlattenedSource` is short, lawful and read literally, but its ranks
count the successor blocks of the block coding, which coincide with value blocks when two values
of `w` lie in consecutive spread blocks, so it is not idempotent: at grade `1` the values `ω + 2`
and `ω + 3` have the codes `ω + 1` and `ω * 2 + 1`, whose codes are `ω + 1` and `ω * 3 + 1`.  It
is not used as the canonical code.

**The literal-reading decoder** (`Label.literalDecoder k w h`): a label `x` goes to the larger of
`min x h` and the largest value of `w` at a cell whose canonical code lies between `h` and
`vr k k x`.  For a cap `h` self-visible at `k` other than bottom it is a witness bounded by grade
`k` (`Label.isWitness_literalDecoder`); it reads the canonical code of `w` literally as `w`, the
formal top included, whenever the code agrees with `w` capped at `h` (N4, the literal reading,
`Label.literalDecoder_canonicalCode`); and it keeps the cap at every label self-visible at `k`
(`Label.min_literalDecoder_eq`).  It need not be the identity below `h`: visibility
replacement at `k` sends the start `ω * c` of the block of a cap `h = ω * c + k` to `h`, so a
decoder fixing `ω * c` reads `h` as `h`, while the least code at least `h` may be `h` itself and
must be read as a value above `h` (`VaughtConjecture.Extension.SmallArityExamples`, R4).

**The grid and agreement heights.**  The **grid** at grade `k` with block bound `B`
(`Label.grid k B`) is bottom together with the grid points `ω * b + k`, `b ≤ B`.  The
**agreement height** of two labellings in a finite set `G` of labels (`Label.agreementHeight`) is
the largest member of `G` at which they agree capped.  Agreement heights satisfy the ultrametric
inequality (`Label.min_agreementHeight_le`, `Label.agreementHeight_tri`), and two labellings with
values in `G` that agree capped at `h` are equal or have agreement height at least `h`, so their
agreement heights with any third labelling agree capped at `h`
(`Label.min_agreementHeight_eq`).

## Placement

Checkpoint 2.5 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Witnesses are [Kni26, Definition 2.3.9] and lawful sections [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture.Label

open Finset Ordinal

variable {k : ℕ} {x y h : Label.{u}}

/-! ### Grid points -/

/-- The **grid point** `ω * b + k` of the block `b` at grade `k`. -/
noncomputable def gridPoint (k b : ℕ) : Label.{u} :=
  ((ω * (b : Ordinal.{u}) + (k : Ordinal.{u}) : Ordinal.{u}) : Label.{u})

/-- Grid points of one grade compare as their blocks. -/
theorem gridPoint_le_gridPoint {a b : ℕ} : gridPoint.{u} k a ≤ gridPoint k b ↔ a ≤ b := by
  rw [gridPoint, gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe,
    omega0_mul_add_natCast_le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact_mod_cast h.le
    · exact (Nat.cast_inj.mp h).le
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact .inl (by exact_mod_cast h)
    · exact .inr ⟨rfl, le_rfl⟩

/-- Grid points of one grade compare strictly as their blocks. -/
theorem gridPoint_lt_gridPoint {a b : ℕ} : gridPoint.{u} k a < gridPoint k b ↔ a < b := by
  rw [lt_iff_not_ge, gridPoint_le_gridPoint, not_le]

/-- A grid point is not bottom. -/
theorem gridPoint_ne_bot (k b : ℕ) : gridPoint.{u} k b ≠ ⊥ := WithBot.coe_ne_bot

/-- A grid point is not the formal top. -/
theorem gridPoint_ne_top (k b : ℕ) : gridPoint.{u} k b ≠ ⊤ := fun h ↦
  WithTop.coe_ne_top (WithBot.coe_injective h)

/-- Grid points of any grades compare lexicographically in block and grade. -/
theorem gridPoint_le_gridPoint_iff_lex {k k' a b : ℕ} :
    gridPoint.{u} k a ≤ gridPoint k' b ↔ a < b ∨ a = b ∧ k ≤ k' := by
  rw [gridPoint, gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe,
    omega0_mul_add_natCast_le_iff]
  simp only [Nat.cast_lt, Nat.cast_inj]

/-- Grid points of any grades compare strictly lexicographically in block and grade. -/
theorem gridPoint_lt_gridPoint_iff_lex {k k' a b : ℕ} :
    gridPoint.{u} k a < gridPoint k' b ↔ a < b ∨ a = b ∧ k < k' := by
  rw [lt_iff_not_ge, gridPoint_le_gridPoint_iff_lex]
  omega

/-- A grid point of grade `1` is fixed by the visibility replacement at the threshold `3` with
value `1`: its finite part is `1`. -/
theorem visibilityReplace_three_one_gridPoint_one (b : ℕ) :
    visibilityReplace 3 1 (gridPoint.{u} 1 b) = gridPoint 1 b := by
  rw [gridPoint, visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast]
  simp

/-- A grid point at grade `k` is self-visible at `k`: its finite part is `k`. -/
theorem isSelfVisible_gridPoint (k b : ℕ) : IsSelfVisible k (gridPoint.{u} k b) :=
  isSelfVisible_coe.mpr (by rw [omega0_mul_add_natCast_mod])

/-- A grid point at grade `k` is short at `k`. -/
theorem isShort_gridPoint (k b : ℕ) : IsShort k (gridPoint.{u} k b) :=
  isShort_coe.mpr (by rw [omega0_mul_add_natCast_mod])

/-- Grid points lie below `ω ^ 2`. -/
theorem gridPoint_lt_omega0_sq (k b : ℕ) :
    gridPoint.{u} k b < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) :=
  lt_omega0_sq_iff.mpr (.inr ⟨b, k, rfl⟩)

/-- A label below `h` that agrees with `y` capped at `h` is `y`. -/
theorem eq_of_min_eq_of_lt (hxy : min x h = min y h) (hx : x < h) : y = x := by
  rw [min_eq_left hx.le] at hxy
  rcases le_total y h with hy | hy
  · rw [min_eq_left hy] at hxy
    exact hxy.symm
  · rw [min_eq_right hy] at hxy
    exact absurd hxy hx.ne

/-- A label at least `h` that agrees with `y` capped at `h` has `h ≤ y`. -/
theorem le_of_min_eq_of_le (hxy : min x h = min y h) (hx : h ≤ x) : h ≤ y := by
  rw [min_eq_right hx] at hxy
  exact min_eq_right_iff.mp hxy.symm

/-! ### The canonical code -/

/-- The **canonical point** of rank `r` at grade `k`: the grid point `ω * (2 * r - 1) + k`.  The
canonical points of the ranks `1, 2, 3, …` occupy the blocks `1, 3, 5, …`, so that between two of
them a whole block is free. -/
noncomputable def canonicalPoint (k r : ℕ) : Label.{u} := gridPoint k (2 * r - 1)

/-- Canonical points compare as their ranks. -/
theorem canonicalPoint_le_canonicalPoint {r r' : ℕ} :
    canonicalPoint.{u} k r ≤ canonicalPoint k r' ↔ r ≤ r' := by
  rw [canonicalPoint, canonicalPoint, gridPoint_le_gridPoint]
  omega

variable {ι : Type*} [Fintype ι] {w w' a : ι → Label.{u}}

/-- The **value rank** of a label `x` for a labelling `w`: the number of distinct values of `w`,
other than bottom, that are at most `x`. -/
noncomputable def valueRank (w : ι → Label.{u}) (x : Label.{u}) : ℕ :=
  #{y ∈ univ.image w | y ≠ ⊥ ∧ y ≤ x}

/-- The value rank is monotone in the label. -/
theorem monotone_valueRank (w : ι → Label.{u}) : Monotone (valueRank w) := fun _ _ hxy ↦
  card_le_card fun _ hy ↦ by
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.1, hy.2.2.trans hxy⟩

/-- A value of `w` other than bottom has a larger rank than every label below it. -/
theorem valueRank_lt_valueRank {d : ι} (hd : w d ≠ ⊥) (hx : x < w d) :
    valueRank w x < valueRank w (w d) := by
  refine card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.1, hy.2.2.trans hx.le⟩
  · have hmem : w d ∈ {y ∈ univ.image w | y ≠ ⊥ ∧ y ≤ w d} :=
      mem_filter.mpr ⟨mem_image_of_mem w (mem_univ d), hd, le_rfl⟩
    exact absurd (mem_filter.mp (hsub hmem)).2.2 (not_le.mpr hx)

/-- The value rank is at most the number of cells. -/
theorem valueRank_le_card (w : ι → Label.{u}) (x : Label.{u}) :
    valueRank w x ≤ Fintype.card ι :=
  (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)

/-- The **canonical map** of a labelling `w` at grade `k`: bottom is fixed, and every other label
`x` goes to the canonical point whose rank is the value rank of its replacement `vr k k x`. -/
noncomputable def canonicalMap (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Label.{u} :=
  if x = ⊥ then ⊥ else canonicalPoint k (valueRank w (visibilityReplace k k x))

/-- The **canonical code** of a labelling `w` at grade `k`: the canonical map applied to its
values.  For values self-visible at `k`, the value of rank `r` goes to the canonical point of rank
`r`, and bottom is kept.  A value not self-visible at `k` is ranked by its replacement `vr k k x`:
at grade `1` the labelling `(ω, ω + 1)` has `ω` of rank `1` but code of rank `2`. -/
noncomputable def canonicalCode (k : ℕ) (w : ι → Label.{u}) : ι → Label.{u} :=
  canonicalMap k w ∘ w

/-- The canonical map fixes bottom. -/
theorem canonicalMap_bot : canonicalMap k w ⊥ = ⊥ := ite_eq_left rfl

/-- The canonical map at a label other than bottom. -/
theorem canonicalMap_of_ne_bot (hx : x ≠ ⊥) :
    canonicalMap k w x = canonicalPoint k (valueRank w (visibilityReplace k k x)) := ite_eq_right hx

/-- The canonical map sends a label to bottom exactly when it is bottom. -/
@[simp] theorem canonicalMap_eq_bot_iff : canonicalMap k w x = ⊥ ↔ x = ⊥ := by
  by_cases hx : x = ⊥
  · simp [hx, canonicalMap_bot]
  · rw [canonicalMap_of_ne_bot hx]
    exact ⟨fun h ↦ absurd h (gridPoint_ne_bot _ _), fun h ↦ absurd h hx⟩

/-- The canonical code at a cell whose value is self-visible at `k` and not bottom. -/
theorem canonicalCode_of_ne_bot {d : ι} (hv : IsSelfVisible k (w d)) (hd : w d ≠ ⊥) :
    canonicalCode k w d = canonicalPoint k (valueRank w (w d)) := by
  rw [canonicalCode, Function.comp_apply, canonicalMap_of_ne_bot hd, hv]

/-- **The canonical code is bottom exactly where the labelling is.** -/
@[simp] theorem canonicalCode_eq_bot_iff {d : ι} : canonicalCode k w d = ⊥ ↔ w d = ⊥ :=
  canonicalMap_eq_bot_iff

/-- Every value of the canonical code is bottom or a canonical point. -/
theorem canonicalMap_eq_bot_or (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) :
    canonicalMap k w x = ⊥ ∨ ∃ r ≤ Fintype.card ι, canonicalMap k w x = canonicalPoint k r := by
  by_cases hx : x = ⊥
  · exact .inl (by rw [hx, canonicalMap_bot])
  · exact .inr ⟨_, valueRank_le_card w _, canonicalMap_of_ne_bot hx⟩

/-- **The canonical code is never the formal top.** -/
theorem canonicalCode_ne_top (d : ι) : canonicalCode k w d ≠ ⊤ := by
  rcases canonicalMap_eq_bot_or k w (w d) with h | ⟨r, -, h⟩ <;>
    simp only [canonicalCode, Function.comp_apply, h]
  exacts [bot_ne_top, gridPoint_ne_top _ _]

/-- **The canonical code is self-visible at `k`.** -/
theorem isSelfVisible_canonicalMap (x : Label.{u}) : IsSelfVisible k (canonicalMap k w x) := by
  rcases canonicalMap_eq_bot_or k w x with h | ⟨r, -, h⟩ <;> rw [h]
  exacts [isSelfVisible_bot k, isSelfVisible_gridPoint k _]

/-- **The canonical code is short at `k`.** -/
theorem isShort_canonicalMap (x : Label.{u}) : IsShort k (canonicalMap k w x) := by
  rcases canonicalMap_eq_bot_or k w x with h | ⟨r, -, h⟩ <;> rw [h]
  exacts [isShort_bot k, isShort_gridPoint k _]

/-- **The canonical code keeps the order of the values** self-visible at `k`. -/
theorem canonicalCode_le_canonicalCode_iff (hv : ∀ d, IsSelfVisible k (w d)) {d d' : ι} :
    canonicalCode k w d ≤ canonicalCode k w d' ↔ w d ≤ w d' := by
  by_cases hd : w d = ⊥
  · simp [hd, canonicalCode_eq_bot_iff.mpr hd]
  by_cases hd' : w d' = ⊥
  · rw [canonicalCode_eq_bot_iff.mpr hd', hd', le_bot_iff, le_bot_iff, canonicalCode_eq_bot_iff]
  rw [canonicalCode_of_ne_bot (hv d) hd, canonicalCode_of_ne_bot (hv d') hd',
    canonicalPoint_le_canonicalPoint]
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun h ↦ monotone_valueRank w h⟩
  exact (valueRank_lt_valueRank hd hlt).not_ge h

/-- **The canonical map is a witness bounded by grade `k`**: it is monotone, constant on the
labels with one replacement at `k`, and takes values self-visible at `k`. -/
theorem isWitness_canonicalMap (k : ℕ) (w : ι → Label.{u}) :
    IsWitness (stepSuppressor.{u} k) (canonicalMap k w) where
  antitone := (IsWitness.id_step k).antitone
  isSelfVisible := (IsWitness.id_step k).isSelfVisible
  map_bot := canonicalMap_bot
  monotone x y hxy := by
    by_cases hx : x = ⊥
    · rw [hx, canonicalMap_bot]
      exact bot_le
    have hy : y ≠ ⊥ := fun hy ↦ hx (le_bot_iff.mp (hy ▸ hxy))
    rw [canonicalMap_of_ne_bot hx, canonicalMap_of_ne_bot hy, canonicalPoint_le_canonicalPoint]
    exact monotone_valueRank w (monotone_visibilityReplace le_rfl hxy)
  visibilityReplace_comm x j hx i hi := by
    by_cases hj : j ≤ k
    · by_cases hx0 : x = ⊥
      · simp [hx0, canonicalMap_bot]
      have hx' : visibilityReplace j i x ≠ ⊥ := by simpa using hx0
      rw [canonicalMap_of_ne_bot hx', canonicalMap_of_ne_bot hx0,
        visibilityReplace_self_visibilityReplace_of_le hi hj]
      exact (((isSelfVisible_gridPoint k _).mono hj).visibilityReplace_eq i).symm
    · rw [stepSuppressor_of_lt (not_le.mp hj), le_bot_iff, canonicalMap_eq_bot_iff] at hx
      simp [hx, canonicalMap_bot]

/-- **N1, idempotence**: the canonical code of a canonical code is itself, for a labelling whose
values are self-visible at `k`. -/
theorem canonicalCode_canonicalCode (hv : ∀ d, IsSelfVisible k (w d)) :
    canonicalCode k (canonicalCode k w) = canonicalCode k w := by
  funext d
  by_cases hd : w d = ⊥
  · rw [canonicalCode_eq_bot_iff.mpr (canonicalCode_eq_bot_iff.mpr hd),
      canonicalCode_eq_bot_iff.mpr hd]
  have hd' : canonicalCode k w d ≠ ⊥ := by rwa [Ne, canonicalCode_eq_bot_iff]
  rw [canonicalCode_of_ne_bot (w := canonicalCode k w) (d := d) (isSelfVisible_canonicalMap _) hd']
  conv_rhs => rw [canonicalCode_of_ne_bot (hv d) hd]
  congr 1
  -- The values of the canonical code are the images of the values of `w`.
  have himage : (univ : Finset ι).image (canonicalCode k w) =
      ((univ : Finset ι).image w).image (canonicalMap k w) := by
    rw [image_image]
    rfl
  rw [valueRank, valueRank, himage, filter_image, card_image_of_injOn]
  · refine congrArg Finset.card (filter_congr fun z hz ↦ ?_)
    obtain ⟨e, -, rfl⟩ := mem_image.mp hz
    -- The canonical map at a value of `w` is the canonical code at its cell.
    change canonicalCode k w e ≠ ⊥ ∧ canonicalCode k w e ≤ canonicalCode k w d ↔ _
    rw [Ne, canonicalCode_eq_bot_iff, canonicalCode_le_canonicalCode_iff hv]
  · intro y hy z hz hyz
    obtain ⟨e, -, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    obtain ⟨e', -, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    -- The canonical map at values of `w` is the canonical code at their cells.
    change canonicalCode k w e = canonicalCode k w e' at hyz
    exact le_antisymm ((canonicalCode_le_canonicalCode_iff hv).mp hyz.le)
      ((canonicalCode_le_canonicalCode_iff hv).mp hyz.ge)

/-- **N2, prefix stability**: two labellings that agree capped at `h` have the same canonical code
at every cell whose value lies below `h`: the values below `h`, and so their ranks, are the same. -/
theorem canonicalCode_eq_of_min_eq (hv : ∀ d, IsSelfVisible k (w d))
    (hv' : ∀ d, IsSelfVisible k (w' d)) (hag : ∀ d, min (w d) h = min (w' d) h) {d : ι}
    (hd : w d < h) : canonicalCode k w d = canonicalCode k w' d := by
  have hwd : w' d = w d := eq_of_min_eq_of_lt (hag d) hd
  by_cases h0 : w d = ⊥
  · rw [canonicalCode_eq_bot_iff.mpr h0, canonicalCode_eq_bot_iff.mpr (hwd.trans h0)]
  rw [canonicalCode_of_ne_bot (hv d) h0, canonicalCode_of_ne_bot (hv' d) (hwd ▸ h0), hwd]
  simp only [valueRank]
  congr 2
  ext y
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, rfl⟩, hy0, hyd⟩
    exact ⟨⟨e, eq_of_min_eq_of_lt (hag e) (hyd.trans_lt hd)⟩, hy0, hyd⟩
  · rintro ⟨⟨e, rfl⟩, hy0, hyd⟩
    exact ⟨⟨e, eq_of_min_eq_of_lt (hag e).symm (hyd.trans_lt hd)⟩, hy0, hyd⟩

/-- A canonical labelling (a fixed point of the canonical code) has values self-visible at `k`. -/
theorem isSelfVisible_of_canonicalCode_eq (ha : canonicalCode k a = a) (d : ι) :
    IsSelfVisible k (a d) := by
  rw [← congrFun ha d]
  exact isSelfVisible_canonicalMap _

/-- **N3, relative room.**  Let `a` be canonical and let `w`, with values self-visible at `k`,
agree with `a` capped at `h`.  Then the canonical code of `w` agrees with `a` capped at `h`.  Below
`h` this is prefix stability; at a cell where `w` is at least `h`, the rank of its value exceeds
the number of values below `h`, so its code is at least the least value of `a` at least `h`, which
is canonical of that rank. -/
theorem min_canonicalCode_eq (hv : ∀ d, IsSelfVisible k (w d)) (ha : canonicalCode k a = a)
    (hag : ∀ d, min (w d) h = min (a d) h) (d : ι) :
    min (canonicalCode k w d) h = min (a d) h := by
  have hva := isSelfVisible_of_canonicalCode_eq ha
  rcases lt_or_ge (w d) h with hd | hd
  · rw [canonicalCode_eq_of_min_eq hv hva hag hd, ha]
  by_cases hbot : h = ⊥
  · simp [hbot]
  have had : h ≤ a d := le_of_min_eq_of_le (hag d) hd
  -- The least value of `a` at least `h`.
  obtain ⟨d₀, hd₀, hmin⟩ := exists_min_image ({e | h ≤ a e} : Finset ι) a
    ⟨d, mem_filter.mpr ⟨mem_univ d, had⟩⟩
  have hd₀' : h ≤ a d₀ := (mem_filter.mp hd₀).2
  have hne : a d₀ ≠ ⊥ := ne_bot_of_le_ne_bot hbot hd₀'
  have hwne : w d ≠ ⊥ := ne_bot_of_le_ne_bot hbot hd
  have hrank : valueRank a (a d₀) ≤ valueRank w (w d) := by
    set T : Finset Label.{u} := {y ∈ univ.image a | y ≠ ⊥ ∧ y < h}
    have h1 : {y ∈ univ.image a | y ≠ ⊥ ∧ y ≤ a d₀} ⊆ insert (a d₀) T := by
      intro y hy
      obtain ⟨hyimg, hy0, hyle⟩ := mem_filter.mp hy
      obtain ⟨e, -, rfl⟩ := mem_image.mp hyimg
      rcases lt_or_ge (a e) h with he | he
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hyimg, hy0, he⟩)
      · exact mem_insert.mpr (.inl (le_antisymm hyle (hmin e (mem_filter.mpr ⟨mem_univ e, he⟩))))
    have h2 : insert (w d) T ⊆ {y ∈ univ.image w | y ≠ ⊥ ∧ y ≤ w d} := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_filter.mpr ⟨mem_image_of_mem w (mem_univ d), hwne, le_rfl⟩
      · obtain ⟨hyimg, hy0, hylt⟩ := mem_filter.mp hy
        obtain ⟨e, -, rfl⟩ := mem_image.mp hyimg
        exact mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_univ e, eq_of_min_eq_of_lt (hag e).symm hylt⟩,
          hy0, (hylt.trans_le hd).le⟩
    have h3 : w d ∉ T := fun hmem ↦ (not_lt.mpr hd) (mem_filter.mp hmem).2.2
    calc valueRank a (a d₀) ≤ #(insert (a d₀) T) := card_le_card h1
      _ ≤ #T + 1 := card_insert_le _ _
      _ = #(insert (w d) T) := (card_insert_of_notMem h3).symm
      _ ≤ valueRank w (w d) := card_le_card h2
  have hle : h ≤ canonicalCode k w d :=
    calc h ≤ a d₀ := hd₀'
      _ = canonicalPoint k (valueRank a (a d₀)) := by
        rw [← canonicalCode_of_ne_bot (hva d₀) hne, ha]
      _ ≤ canonicalPoint k (valueRank w (w d)) := canonicalPoint_le_canonicalPoint.mpr hrank
      _ = canonicalCode k w d := (canonicalCode_of_ne_bot (hv d) hwne).symm
  rw [min_eq_right hle, min_eq_right had]

/-! ### The literal-reading decoder -/

omit [Fintype ι] in
/-- The supremum of labels self-visible at `k` is self-visible at `k`. -/
theorem isSelfVisible_sup (s : Finset ι) (hv : ∀ d, IsSelfVisible k (w d)) :
    IsSelfVisible k (s.sup w) :=
  Finset.sup_induction (isSelfVisible_bot k) (fun _ ha _ hb ↦ ha.max hb) fun d _ ↦ hv d

/-- The **literal-reading decoder** of a labelling `w` at grade `k` and cap `h`: a label `x` goes
to the larger of `min x h` and the largest value of `w` at a cell whose canonical code lies between
`h` and `vr k k x`.  It is the identity on the labels `x` with `vr k k x < h`, but it need not be
the identity on the labels `[ω * c, h)` of the strip of a cap `h = ω * c + k`, where
`vr k k x = h` (`VaughtConjecture.Extension.SmallArityExamples`, R4); at and above `h` it is at
least `h`; and it reads the canonical code of `w` literally when the code agrees with `w` capped
at `h`. -/
noncomputable def literalDecoder (k : ℕ) (w : ι → Label.{u}) (h x : Label.{u}) : Label.{u} :=
  max (min x h)
    (({d | h ≤ canonicalCode k w d ∧ canonicalCode k w d ≤ visibilityReplace k k x} :
      Finset ι).sup w)

/-- Below `h` (after the replacement at `k`), the literal-reading decoder caps at `h`. -/
theorem literalDecoder_of_lt (hx : visibilityReplace k k x < h) :
    literalDecoder k w h x = min x h := by
  rw [literalDecoder, (Finset.sup_eq_bot_iff _ _).mpr fun d hd ↦
    absurd ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2) (not_le.mpr hx)]
  exact max_eq_left bot_le

/-- The literal-reading decoder fixes bottom, at a cap other than bottom. -/
theorem literalDecoder_bot (hbot : h ≠ ⊥) : literalDecoder k w h ⊥ = ⊥ := by
  rw [literalDecoder_of_lt (by rw [visibilityReplace_bot]; exact bot_lt_iff_ne_bot.mpr hbot)]
  exact min_eq_left bot_le

/-- **The literal-reading decoder is a witness bounded by grade `k`**, for a cap `h` self-visible
at `k` other than bottom and a labelling with values self-visible at `k`. -/
theorem isWitness_literalDecoder (hv : ∀ d, IsSelfVisible k (w d)) (hh : IsSelfVisible k h)
    (hbot : h ≠ ⊥) : IsWitness (stepSuppressor.{u} k) (literalDecoder k w h) where
  antitone := (IsWitness.id_step k).antitone
  isSelfVisible := (IsWitness.id_step k).isSelfVisible
  map_bot := literalDecoder_bot hbot
  monotone x y hxy := max_le_max (min_le_min_right _ hxy) (sup_mono fun d hd ↦ by
    simp only [mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.1, hd.2.2.trans (monotone_visibilityReplace le_rfl hxy)⟩)
  visibilityReplace_comm x j hx i hi := by
    by_cases hj : j ≤ k
    · rw [literalDecoder, literalDecoder, visibilityReplace_self_visibilityReplace_of_le hi hj,
        visibilityReplace_max hi, visibilityReplace_min_of_isSelfVisible hi (hh.mono hj),
        ((isSelfVisible_sup _ hv).mono hj).visibilityReplace_eq i]
    · rw [stepSuppressor_of_lt (not_le.mp hj), le_bot_iff] at hx
      have hx0 : x = ⊥ := by
        have := le_bot_iff.mp ((le_max_left _ _).trans hx.le)
        rwa [min_eq_bot, or_iff_left hbot] at this
      rw [hx0, visibilityReplace_bot, literalDecoder_bot hbot, visibilityReplace_bot]

/-- **N4, the literal reading**: when the canonical code of `w` agrees with `w` capped at `h`, the
literal-reading decoder reads it literally as `w`, the formal top included. -/
theorem literalDecoder_canonicalCode (hv : ∀ d, IsSelfVisible k (w d))
    (hag : ∀ d, min (canonicalCode k w d) h = min (w d) h) (d : ι) :
    literalDecoder k w h (canonicalCode k w d) = w d := by
  have hvis : visibilityReplace k k (canonicalCode k w d) = canonicalCode k w d :=
    isSelfVisible_canonicalMap _
  rcases lt_or_ge (canonicalCode k w d) h with hd | hd
  · rw [literalDecoder_of_lt (by rwa [hvis]), min_eq_left hd.le]
    exact (eq_of_min_eq_of_lt (hag d) hd).symm
  have hwd : h ≤ w d := le_of_min_eq_of_le (hag d) hd
  have hsup : ({e | h ≤ canonicalCode k w e ∧
      canonicalCode k w e ≤ visibilityReplace k k (canonicalCode k w d)} : Finset ι).sup w =
      w d := by
    rw [hvis]
    refine le_antisymm (Finset.sup_le fun e he ↦ ?_)
      (le_sup (mem_filter.mpr ⟨mem_univ d, hd, le_rfl⟩))
    exact (canonicalCode_le_canonicalCode_iff hv).mp (mem_filter.mp he).2.2
  rw [literalDecoder, hsup, min_eq_right hd, max_eq_right hwd]

/-- **The cap is kept**: at a label self-visible at `k` the literal-reading decoder agrees with the
identity capped at `h`. -/
theorem min_literalDecoder_eq (hx : IsSelfVisible k x) :
    min (literalDecoder k w h x) h = min x h := by
  rcases lt_or_ge x h with hxh | hxh
  · rw [literalDecoder_of_lt (by rwa [hx]), min_assoc, min_self]
  · rw [min_eq_right hxh]
    exact min_eq_right ((min_eq_right hxh).ge.trans (le_max_left _ _))

/-! ### The grid and agreement heights -/

/-- The **grid** at grade `k` with block bound `B`: bottom and the grid points of the blocks
`b ≤ B`.  Its largest member, `ω * B + k`, is its ceiling. -/
noncomputable def grid (k B : ℕ) : Finset Label.{u} :=
  insert ⊥ ((range (B + 1)).image (gridPoint k))

/-- Membership in the grid. -/
theorem mem_grid {B : ℕ} : x ∈ grid k B ↔ x = ⊥ ∨ ∃ b ≤ B, x = gridPoint k b := by
  simp only [grid, mem_insert, mem_image, mem_range, Nat.lt_succ_iff]
  exact or_congr Iff.rfl ⟨fun ⟨b, hb, he⟩ ↦ ⟨b, hb, he.symm⟩, fun ⟨b, hb, he⟩ ↦ ⟨b, hb, he.symm⟩⟩

/-- Bottom lies in the grid. -/
theorem bot_mem_grid (k B : ℕ) : (⊥ : Label.{u}) ∈ grid k B := mem_insert_self _ _

/-- The grid points of the blocks `b ≤ B` lie in the grid. -/
theorem gridPoint_mem_grid {b B : ℕ} (hb : b ≤ B) : gridPoint.{u} k b ∈ grid k B :=
  mem_grid.mpr (.inr ⟨b, hb, rfl⟩)

/-- The members of the grid at grade `k` are self-visible at `k`. -/
theorem isSelfVisible_of_mem_grid {B : ℕ} (hx : x ∈ grid k B) : IsSelfVisible k x := by
  rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
  exacts [isSelfVisible_bot k, isSelfVisible_gridPoint k b]

/-- The members of the grid at grade `k` are short at `k`. -/
theorem isShort_of_mem_grid {B : ℕ} (hx : x ∈ grid k B) : IsShort k x := by
  rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
  exacts [isShort_bot k, isShort_gridPoint k b]

/-- The members of the grid are not the formal top. -/
theorem ne_top_of_mem_grid {B : ℕ} (hx : x ∈ grid k B) : x ≠ ⊤ := by
  rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
  exacts [bot_ne_top, gridPoint_ne_top k b]

/-- The members of the grid lie below `ω ^ 2`. -/
theorem lt_omega0_sq_of_mem_grid {B : ℕ} (hx : x ∈ grid k B) :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
  exacts [lt_omega0_sq_iff.mpr (.inl rfl), gridPoint_lt_omega0_sq k b]

/-- The members of the grid with block bound `B` are at most its ceiling `ω * B + k`. -/
theorem le_gridPoint_of_mem_grid {B : ℕ} (hx : x ∈ grid k B) : x ≤ gridPoint k B := by
  rcases mem_grid.mp hx with rfl | ⟨b, hb, rfl⟩
  exacts [bot_le, gridPoint_le_gridPoint.mpr hb]

/-- The canonical code lies in every grid whose block bound is at least `2 N - 1`, for `N` cells. -/
theorem canonicalMap_mem_grid {B : ℕ} (hB : 2 * Fintype.card ι - 1 ≤ B) (x : Label.{u}) :
    canonicalMap k w x ∈ grid k B := by
  rcases canonicalMap_eq_bot_or k w x with h | ⟨r, hr, h⟩ <;> rw [h]
  · exact bot_mem_grid k B
  · exact gridPoint_mem_grid (by omega)

/-- The **agreement height** of two labellings in a finite set `G` of labels: the largest member
`x` of `G` at which they agree capped, `min (a d) x = min (b d) x` at every cell. -/
noncomputable def agreementHeight (G : Finset Label.{u}) (a b : ι → Label.{u}) : Label.{u} :=
  {x ∈ G | ∀ d, min (a d) x = min (b d) x}.sup id

variable {G : Finset Label.{u}} {b c : ι → Label.{u}}

/-- The agreement height lies in `G` and the two labellings agree capped at it. -/
theorem agreementHeight_spec (hG : ⊥ ∈ G) (a b : ι → Label.{u}) :
    agreementHeight G a b ∈ G ∧ ∀ d, min (a d) (agreementHeight G a b) =
      min (b d) (agreementHeight G a b) := by
  have hne : ({x ∈ G | ∀ d, min (a d) x = min (b d) x}).Nonempty :=
    ⟨⊥, mem_filter.mpr ⟨hG, fun d ↦ by simp⟩⟩
  obtain ⟨x, hx, hsup⟩ := exists_mem_eq_sup _ hne id
  rw [agreementHeight, hsup]
  exact mem_filter.mp hx

/-- **An agreement height other than `⊥` keeps the bottoms**: where `a` is `⊥`, so is `b`. -/
theorem eq_bot_of_agreementHeight_ne_bot {G : Finset Label.{u}} {a b : ι → Label.{u}}
    (hG : ⊥ ∈ G) (h : agreementHeight G a b ≠ ⊥) {d : ι} (hd : a d = ⊥) : b d = ⊥ := by
  have hspec := (agreementHeight_spec hG a b).2 d
  rw [hd, min_eq_left bot_le] at hspec
  rcases min_eq_bot.mp hspec.symm with h' | h'
  · exact h'
  · exact absurd h' h

/-- Every member of `G` at which two labellings agree capped is at most their agreement height. -/
theorem le_agreementHeight (hx : x ∈ G) (hag : ∀ d, min (a d) x = min (b d) x) :
    x ≤ agreementHeight G a b :=
  le_sup (f := id) (mem_filter.mpr ⟨hx, hag⟩)

/-- An upper bound of `G` bounds every agreement height in `G`. -/
theorem agreementHeight_le (hc : ∀ x ∈ G, x ≤ y) : agreementHeight G a b ≤ y :=
  Finset.sup_le fun x hx ↦ hc x (mem_filter.mp hx).1

/-- The agreement height is symmetric. -/
theorem agreementHeight_comm (a b : ι → Label.{u}) :
    agreementHeight G a b = agreementHeight G b a := by
  unfold agreementHeight
  congr 1
  exact filter_congr fun _ _ ↦ ⟨fun h d ↦ (h d).symm, fun h d ↦ (h d).symm⟩

/-- A labelling has agreement height the largest member of `G` with itself. -/
theorem agreementHeight_self (hy : y ∈ G) (hmax : ∀ x ∈ G, x ≤ y) (a : ι → Label.{u}) :
    agreementHeight G a a = y :=
  le_antisymm (agreementHeight_le hmax) (le_agreementHeight hy fun _ ↦ rfl)

/-- **The ultrametric inequality** of agreement heights. -/
theorem min_agreementHeight_le (hG : ⊥ ∈ G) (a b c : ι → Label.{u}) :
    min (agreementHeight G a b) (agreementHeight G b c) ≤ agreementHeight G a c := by
  obtain ⟨hab, hab'⟩ := agreementHeight_spec hG a b
  obtain ⟨hbc, hbc'⟩ := agreementHeight_spec hG b c
  refine le_agreementHeight ?_ fun d ↦ ?_
  · rcases min_choice (agreementHeight G a b) (agreementHeight G b c) with h | h <;> rw [h]
    exacts [hab, hbc]
  · exact (min_eq_min_of_le (hab' d) (min_le_left _ _)).trans
      (min_eq_min_of_le (hbc' d) (min_le_right _ _))

/-- The two smallest of three agreement heights are equal, in the form used for locality. -/
theorem agreementHeight_tri (hG : ⊥ ∈ G) (a b c : ι → Label.{u}) :
    min (agreementHeight G a c) (agreementHeight G a b) =
      min (agreementHeight G b c) (agreementHeight G a b) := by
  apply le_antisymm
  · refine le_min ?_ (min_le_right _ _)
    calc min (agreementHeight G a c) (agreementHeight G a b)
        = min (agreementHeight G b a) (agreementHeight G a c) := by
          rw [agreementHeight_comm b a, min_comm]
      _ ≤ agreementHeight G b c := min_agreementHeight_le hG b a c
  · refine le_min ?_ (min_le_right _ _)
    calc min (agreementHeight G b c) (agreementHeight G a b)
        = min (agreementHeight G a b) (agreementHeight G b c) := min_comm _ _
      _ ≤ agreementHeight G a c := min_agreementHeight_le hG a b c

/-- Two labellings with values in `G` that agree capped at `h` are equal, or have agreement height
at least `h`: the least value at a cell where they differ is a member of `G` at least `h` at
which they agree capped. -/
theorem eq_or_le_agreementHeight (hval : ∀ d, a d ∈ G ∧ b d ∈ G)
    (hag : ∀ d, min (a d) h = min (b d) h) : a = b ∨ h ≤ agreementHeight G a b := by
  by_cases hab : a = b
  · exact .inl hab
  right
  obtain ⟨d₁, hd₁⟩ := Function.ne_iff.mp hab
  have hs : ({d | a d ≠ b d} : Finset ι).Nonempty := ⟨d₁, mem_filter.mpr ⟨mem_univ _, hd₁⟩⟩
  -- At a cell where they differ, both values are at least `h`.
  have hge (d : ι) (hd : a d ≠ b d) : h ≤ min (a d) (b d) := by
    refine le_min (not_lt.mp fun hlt ↦ hd ?_) (not_lt.mp fun hlt ↦ hd ?_)
    · exact (eq_of_min_eq_of_lt (hag d) hlt).symm
    · exact eq_of_min_eq_of_lt (hag d).symm hlt
  obtain ⟨d₂, hd₂, hg⟩ := exists_mem_eq_inf' hs fun d ↦ min (a d) (b d)
  have hgG : ({d | a d ≠ b d} : Finset ι).inf' hs (fun d ↦ min (a d) (b d)) ∈ G := by
    rw [hg]
    rcases min_choice (a d₂) (b d₂) with h | h <;> rw [h]
    exacts [(hval d₂).1, (hval d₂).2]
  refine (le_inf' hs _ fun d hd ↦ hge d (mem_filter.mp hd).2).trans (le_agreementHeight hgG ?_)
  intro d
  by_cases hd : a d = b d
  · rw [hd]
  have hle : ({d | a d ≠ b d} : Finset ι).inf' hs (fun d ↦ min (a d) (b d)) ≤ min (a d) (b d) :=
    inf'_le _ (mem_filter.mpr ⟨mem_univ d, hd⟩)
  rw [min_eq_right ((hle.trans (min_le_left _ _))), min_eq_right (hle.trans (min_le_right _ _))]

/-- **Agreement heights keep a capped agreement**: if `a` and `b`, with values in `G`, agree capped
at `h`, then so do their agreement heights with every labelling `c`. -/
theorem min_agreementHeight_eq (hG : ⊥ ∈ G) (hval : ∀ d, a d ∈ G ∧ b d ∈ G)
    (hag : ∀ d, min (a d) h = min (b d) h) (c : ι → Label.{u}) :
    min (agreementHeight G a c) h = min (agreementHeight G b c) h := by
  rcases eq_or_le_agreementHeight hval hag with rfl | hle
  · rfl
  calc min (agreementHeight G a c) h
      = min (min (agreementHeight G a c) (agreementHeight G a b)) h := by
        rw [min_assoc, min_eq_right hle]
    _ = min (min (agreementHeight G b c) (agreementHeight G a b)) h := by
        rw [agreementHeight_tri hG]
    _ = min (agreementHeight G b c) h := by rw [min_assoc, min_eq_right hle]

/-- The literal-reading decoder sends only bottom to bottom. -/
theorem eq_bot_of_literalDecoder_eq_bot (hbot : h ≠ ⊥) (hx : literalDecoder k w h x = ⊥) :
    x = ⊥ := by
  have := le_bot_iff.mp ((le_max_left _ _).trans hx.le)
  rwa [min_eq_bot, or_iff_left hbot] at this

/-- A label other than bottom, self-visible at `k`, is at least the grid point `ω * 0 + k`. -/
theorem gridPoint_zero_le (hx : IsSelfVisible k x) (hx0 : x ≠ ⊥) : gridPoint.{u} k 0 ≤ x := by
  have h0 : gridPoint.{u} k 0 = ((k : Ordinal.{u}) : Label.{u}) := by simp [gridPoint]
  rw [h0]
  exact natCast_le_of_isSelfVisible hx hx0

/-- The canonical code agrees with the labelling capped at the least grid point `ω * 0 + k`:
both are bottom at the same cells and at least that point elsewhere.  It gives the literal
reading at the cap `⊥`. -/
theorem min_canonicalCode_gridPoint_zero (hv : ∀ d, IsSelfVisible k (w d)) (d : ι) :
    min (canonicalCode k w d) (gridPoint k 0) = min (w d) (gridPoint k 0) := by
  by_cases hd : w d = ⊥
  · rw [canonicalCode_eq_bot_iff.mpr hd, hd]
  rw [min_eq_right (gridPoint_zero_le (hv d) hd), canonicalCode_of_ne_bot (hv d) hd,
    canonicalPoint, min_eq_right (gridPoint_le_gridPoint.mpr (Nat.zero_le _))]

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} [Fintype ι] {D : CellScheme ι α} {R : D.Rows.{u}} {k : ℕ}
  {w : ι → Label.{u}}

/-- **The canonical code of a lawful section is lawful** on cells of grade at most `k`: the
canonical map is a witness bounded by grade `k` that sends only bottom to bottom. -/
theorem IsLawful.canonicalCode (hw : R.IsLawful w) (hk : ∀ d, D.grade d ≤ k) :
    R.IsLawful (Label.canonicalCode k w) :=
  hw.map_of_bot_reflecting hk (isWitness_canonicalMap k w) fun _ ↦ canonicalMap_eq_bot_iff.mp

end VaughtConjecture.CellScheme.Rows

end

-- VaughtConjecture.Extension.OrbitCode
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CanonicalCode

/-!
# The orbit code

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.5 (the two small arities: the catalogue of the field
layer at a grade with cells of lower grades); semantic contract, item 3.

The canonical code of `VaughtConjecture.Extension.CanonicalCode` ranks a label `x` by its
replacement `vr k k x`, so it sends the labels `ω * c + 1` and `ω * c + 2` to one canonical point
at grade `2`.  A field layer at grade `2` over a scheme with cells of grade `1` must read both: a
new cell above a grade-`1` cell labelled `ω * 3 + 1` and a grade-`2` cell labelled `ω * 3 + 2`
needs a witness reading one code as `ω * 3 + 1` at grade `1` and as `ω * 3 + 2` at grade `2`, which
no antitone suppressor allows (`VaughtConjecture.Extension.SmallArityOneExamples`, R5).  The
**orbit code** keeps the finite parts below `k`.

**Keys and strips.**  The **key** of a label `x` at grade `k` is `vr k k x`; the labels with the
key `ω * b + k` form the **strip** `[ω * b, ω * b + k]` of the block `b`.  A key of a labelling `w`
is the key of one of its values other than bottom.  It is an **orbit key** (`Label.IsOrbitKey`)
when some value of `w` with that key is not self-visible at `k`, i.e. has finite part below `k`;
its strip then carries the values of `w` with their finite parts, the *orbit* of the key.  Every
other key of `w` carries exactly one value, the key itself.  The **key rank** of `x`
(`Label.keyRank`) is the number of keys of `w` at most the key of `x`.

**The code block** (`Label.codeBlock`) of a label `x` other than bottom, with `r` the key rank of
`x`, is the block in which the orbit code places it: `0` if the key of `x` is the orbit key `k`
(the **natural strip** `[0, k]`); `2 r - 1` if the key of `x` is a key of `w` and not an orbit key;
and `2 r` otherwise, that is, if the key of `x` is any other orbit key or not a key of `w` at all.

**The orbit code** (`Label.orbitMap`, `Label.orbitCode`).  Bottom is fixed.  A label whose key is
an orbit key keeps its finite part and moves to its code block (`Label.moveToBlock`, the **block
move** to the block of a label); every other label goes to the grid point `ω * b + k` of its code
block `b`.  So a key of rank `r` that is not an orbit key is coded by the canonical point
`ω * (2 r - 1) + k`, the orbit of an orbit key of rank `r` lies in the block `2 r` above it, the
natural strip stays in the block `0`, and a label whose key is not a key of `w` goes to the top
`ω * 2 r + k` of the block `2 r`.

* **N0**: the orbit map is a witness bounded by grade `k` (`Label.isWitness_orbitMap`), sends only
  bottom to bottom, is never the formal top, is short at `k`, and takes values in the **code grid**
  (`Label.codeGrid k B`: bottom and the points `ω * b + f`, `b ≤ B`, `f ≤ k`) for `B` at least
  twice the number of cells.  On a labelling whose values are self-visible at `k` the orbit code is
  the canonical code (`Label.orbitCode_eq_canonicalCode`).
* **N1, idempotence** (`Label.orbitCode_orbitCode`), with no hypothesis on the values.
* **N2, prefix stability** (`Label.orbitCode_eq_of_min_eq`): labellings that agree capped at a cap
  `h` self-visible at `k` have the same code at every cell whose value lies below `h`.
* **N3, relative room** (`Label.min_orbitCode_eq`): if `w` agrees with an orbit-canonical `a`
  (`orbitCode k a = a`) capped at a cap `h` self-visible and **short** at `k` (finite part exactly
  `k`, or the formal top), so does the orbit code of `w`.  It fails at caps that are not short:
  `a = (ω * 2 + 1)`, `w = (ω * 5 + 3)` and `h = ω + 7` at `k = 2`
  (`VaughtConjecture.Extension.SmallArityOneExamples`, R6).
* **The orbit decoder** (`Label.orbitDecoder k w h`, N4): a label `x` goes to the larger of
  `min x h` and the **readings** of the cells `d` whose code has key at least `h`
  (`Label.cellReading`): bottom below the key of the code of `d`, the block move back to the
  block of `w d` on its strip when its key is an orbit key, and the key of `w d` otherwise.  For a
  cap `h` self-visible at `k` other than bottom it is a witness bounded by grade `k`
  (`Label.isWitness_orbitDecoder`); it reads the orbit code literally as `w`, the formal top
  included, when the code agrees with `w` capped at `h` (`Label.orbitDecoder_orbitCode`); and it
  keeps the cap at every label self-visible at `k` (`Label.min_orbitDecoder_eq`).
* **The natural strip** (`Label.min_orbitCode_gridPoint_zero`): the orbit code agrees with `w`
  capped at the least grid point `k`.  Were the natural strip moved, a decoder reading it would
  send the grid points below the moved strip to bottom.

Capped agreements of labellings with values in the code grid pass to agreement heights in the grid
of the same bound at short caps (`Label.min_agreementHeight_eq_of_isShort`): such a cap is in the
grid or above every value.

## Placement

Checkpoint 2.5 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

Witnesses are [Kni26, Definition 2.3.9] and visibility replacement is [Kni26, Definition 2.2.3];
lawful sections are [Kni26, Definition 2.5.4].
-/

universe u

namespace VaughtConjecture.Label

open Finset Ordinal

variable {k : ℕ} {x y z h : Label.{u}}

/-! ### Points of a block -/

/-- The point `ω * b + n` of the block `b`, as a label. -/
private abbrev pt (b : Ordinal.{u}) (n : ℕ) : Label.{u} :=
  ((ω * b + n : Ordinal.{u}) : Label.{u})

/-- Visibility replacement of a point of a block replaces its finite part. -/
private theorem pt_visibilityReplace (b : Ordinal.{u}) (j i n : ℕ) :
    visibilityReplace j i (pt b n) = pt b (if n < j then i else n) := by
  rw [visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast]

/-- Points of blocks compare lexicographically in block and finite part. -/
private theorem pt_le_pt_iff {b b' : Ordinal.{u}} {n n' : ℕ} :
    pt b n ≤ pt b' n' ↔ b < b' ∨ b = b' ∧ n ≤ n' := by
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe, omega0_mul_add_natCast_le_iff]

/-- A point of a block determines its block and its finite part. -/
private theorem pt_inj {b b' : Ordinal.{u}} {n n' : ℕ} (h : pt b n = pt b' n') :
    b = b' ∧ n = n' := by
  rcases pt_le_pt_iff.mp h.le with hb | ⟨rfl, hn⟩
  · rcases pt_le_pt_iff.mp h.ge with hb' | ⟨rfl, -⟩
    · exact absurd (hb.trans hb') (lt_irrefl _)
    · exact absurd hb (lt_irrefl _)
  · rcases pt_le_pt_iff.mp h.ge with hb' | ⟨-, hn'⟩
    · exact absurd hb' (lt_irrefl _)
    · exact ⟨rfl, le_antisymm hn hn'⟩

/-- A point of a lower block lies below every point of a higher block. -/
private theorem pt_lt_pt_of_lt {b b' : Ordinal.{u}} (hb : b < b') (n n' : ℕ) :
    pt b n < pt b' n' :=
  lt_of_le_of_ne (pt_le_pt_iff.mpr (.inl hb)) fun h ↦ absurd (pt_inj h).1 hb.ne

/-- A point of a block is self-visible at `k` exactly when its finite part is at least `k`. -/
private theorem isSelfVisible_pt {b : Ordinal.{u}} {n : ℕ} :
    IsSelfVisible k (pt b n) ↔ k ≤ n := by
  rw [isSelfVisible_coe, omega0_mul_add_natCast_mod, Nat.cast_le]

/-- A point of a block is short at `k` exactly when its finite part is at most `k`. -/
private theorem isShort_pt {b : Ordinal.{u}} {n : ℕ} : IsShort k (pt b n) ↔ n ≤ k := by
  rw [isShort_coe, omega0_mul_add_natCast_mod, Nat.cast_le]

/-- Every label is bottom, the formal top, or a point of a block. -/
private theorem eq_bot_or_eq_top_or_eq_pt (x : Label.{u}) :
    x = ⊥ ∨ x = ⊤ ∨ ∃ b n, x = pt b n := by
  induction x using recBotCoeTop with
  | bot => exact .inl rfl
  | top => exact .inr (.inl rfl)
  | coe o =>
    obtain ⟨b, n, rfl⟩ := exists_eq_omega0_mul_add_natCast o
    exact .inr (.inr ⟨b, n, rfl⟩)

/-- A point of a block is not bottom. -/
private theorem pt_ne_bot (b : Ordinal.{u}) (n : ℕ) : pt b n ≠ ⊥ := WithBot.coe_ne_bot

/-- A point of a block is not the formal top. -/
private theorem pt_ne_top (b : Ordinal.{u}) (n : ℕ) : pt b n ≠ ⊤ := fun h ↦
  WithTop.coe_ne_top (WithBot.coe_injective h)

/-- A grid point is the point of its block with finite part `k`. -/
private theorem gridPoint_eq_pt (k b : ℕ) : gridPoint.{u} k b = pt (b : Ordinal.{u}) k := rfl

/-- The key of a point of a block: its finite part is raised to `k`. -/
private theorem visibilityReplace_self_pt (b : Ordinal.{u}) (n : ℕ) :
    visibilityReplace k k (pt b n) = pt b (max n k) := by
  rw [pt_visibilityReplace]
  congr 1
  split_ifs with hn <;> omega

/-! ### The block move -/

/-- The block index `o / ω` of an ordinal label `o` (zero at bottom and the formal top). -/
noncomputable def blockIndex (y : Label.{u}) : Ordinal.{u} :=
  WithTop.untopD 0 (WithBot.unbotD 0 y) / ω

/-- The block index (`Label.blockIndex`: `o / ω` at an ordinal `o`, `0` at `⊥` and `⊤`) of
`ω · c + i` is `c`: the code `c` of a value `ω · c + i`. -/
theorem blockIndex_omega0_mul_add (c : Ordinal.{u}) (i : ℕ) :
    blockIndex ((ω * c + i : Ordinal.{u}) : Label.{u}) = c :=
  omega0_mul_add_natCast_div c i

/-- The **block move** to the block of `y`: an ordinal label `o` goes to the point of the block of
`y` with the finite part of `o`; bottom and the formal top are fixed. -/
noncomputable def moveToBlock (y : Label.{u}) : Label.{u} → Label.{u} :=
  WithBot.map (WithTop.map fun o ↦ ω * blockIndex y + o % ω)

/-- The block index of a point is its block. -/
private theorem blockIndex_pt (b : Ordinal.{u}) (n : ℕ) : blockIndex (pt b n) = b :=
  omega0_mul_add_natCast_div b n

/-- The block move of a point keeps its finite part. -/
private theorem moveToBlock_pt (y : Label.{u}) (b : Ordinal.{u}) (n : ℕ) :
    moveToBlock y (pt b n) = pt (blockIndex y) n := by
  -- The block move of an ordinal label is the ordinal formula.
  change (((ω * blockIndex y + (ω * b + n) % ω : Ordinal.{u}) : WithTop Ordinal.{u}) :
    Label.{u}) = _
  rw [omega0_mul_add_natCast_mod]

/-- The block move of a point keeps its finite part, as ordinals. -/
theorem moveToBlock_omega0_mul_add (b b' : Ordinal.{u}) (n n' : ℕ) :
    moveToBlock ((ω * b + n : Ordinal.{u}) : Label.{u}) ((ω * b' + n' : Ordinal.{u}) : Label.{u}) =
      ((ω * b + n' : Ordinal.{u}) : Label.{u}) := by
  rw [moveToBlock_pt, blockIndex_pt]

/-- The block move fixes bottom. -/
@[simp] theorem moveToBlock_bot (y : Label.{u}) : moveToBlock y ⊥ = ⊥ := rfl

/-- The block move fixes the formal top. -/
@[simp] theorem moveToBlock_top (y : Label.{u}) : moveToBlock y ⊤ = ⊤ := rfl

/-- **The block move commutes with every visibility replacement.** -/
theorem moveToBlock_visibilityReplace (y x : Label.{u}) (j i : ℕ) :
    moveToBlock y (visibilityReplace j i x) = visibilityReplace j i (moveToBlock y x) := by
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · rfl
  · rfl
  · rw [pt_visibilityReplace, moveToBlock_pt, moveToBlock_pt, pt_visibilityReplace]

/-- Shifting a shifted label: only the last block counts. -/
theorem moveToBlock_moveToBlock (y y' x : Label.{u}) :
    moveToBlock y (moveToBlock y' x) = moveToBlock y x := by
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · rfl
  · rfl
  · rw [moveToBlock_pt, moveToBlock_pt, moveToBlock_pt]

/-- Two labels of one strip lie in one block. -/
private theorem blockIndex_eq_of_visibilityReplace_eq {b b' : Ordinal.{u}} {n n' : ℕ}
    (h : visibilityReplace k k (pt b n) = visibilityReplace k k (pt b' n')) : b = b' := by
  rw [visibilityReplace_self_pt, visibilityReplace_self_pt] at h
  exact (pt_inj h).1

/-- A label is fixed by the block move to the block of a label with the same key. -/
theorem moveToBlock_eq_self (hxy : visibilityReplace k k y = visibilityReplace k k x) :
    moveToBlock y x = x := by
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · rfl
  · rfl
  · rcases eq_bot_or_eq_top_or_eq_pt y with rfl | rfl | ⟨b', n', rfl⟩
    · rw [visibilityReplace_bot, eq_comm, visibilityReplace_eq_bot_iff] at hxy
      exact absurd hxy (pt_ne_bot _ _)
    · rw [visibilityReplace_top, eq_comm, visibilityReplace_eq_top_iff] at hxy
      exact absurd hxy (pt_ne_top _ _)
    · rw [moveToBlock_pt, blockIndex_pt, blockIndex_eq_of_visibilityReplace_eq hxy]

/-- The block move is monotone on a strip. -/
private theorem moveToBlock_le_moveToBlock (hxy : x ≤ y)
    (hk : visibilityReplace k k x = visibilityReplace k k y) :
    moveToBlock z x ≤ moveToBlock z y := by
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · exact bot_le
  · rw [top_le_iff.mp hxy]
  · rcases eq_bot_or_eq_top_or_eq_pt y with rfl | rfl | ⟨b', n', rfl⟩
    · exact absurd (le_bot_iff.mp hxy) (pt_ne_bot _ _)
    · exact le_top
    · have hb := blockIndex_eq_of_visibilityReplace_eq hk
      subst hb
      rw [moveToBlock_pt, moveToBlock_pt]
      rcases pt_le_pt_iff.mp hxy with h | ⟨-, h⟩
      · exact absurd h (lt_irrefl _)
      · exact pt_le_pt_iff.mpr (.inr ⟨rfl, h⟩)

/-! ### Keys and the code block -/

variable {ι : Type*} {w w' a : ι → Label.{u}}

/-- The key of `x` is a **key** of `w` at grade `k`: some value of `w` other than bottom has the
key of `x`. -/
def IsKey (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Prop :=
  ∃ d, w d ≠ ⊥ ∧ visibilityReplace k k (w d) = visibilityReplace k k x

/-- The key of `x` is an **orbit key** of `w` at grade `k`: some value of `w` with the key of `x`
is not self-visible at `k`. -/
def IsOrbitKey (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Prop :=
  ∃ d, visibilityReplace k k (w d) = visibilityReplace k k x ∧ ¬ IsSelfVisible k (w d)

/-- Being a key depends only on the key. -/
theorem isKey_congr (hxy : visibilityReplace k k x = visibilityReplace k k y) :
    IsKey k w x ↔ IsKey k w y := by
  rw [IsKey, IsKey, hxy]

/-- Being an orbit key depends only on the key. -/
theorem isOrbitKey_congr (hxy : visibilityReplace k k x = visibilityReplace k k y) :
    IsOrbitKey k w x ↔ IsOrbitKey k w y := by
  rw [IsOrbitKey, IsOrbitKey, hxy]

/-- The value of `w` at a cell has a key of `w` exactly when it is not bottom. -/
theorem isKey_apply_iff {d : ι} : IsKey k w (w d) ↔ w d ≠ ⊥ := by
  refine ⟨fun ⟨e, he, hed⟩ hd ↦ he ?_, fun hd ↦ ⟨d, hd, rfl⟩⟩
  rwa [hd, visibilityReplace_bot, visibilityReplace_eq_bot_iff] at hed

/-- A label whose key is a key of `w` is not bottom. -/
theorem IsKey.ne_bot (hx : IsKey k w x) : x ≠ ⊥ := by
  obtain ⟨d, hd, hdx⟩ := hx
  rintro rfl
  rw [visibilityReplace_bot, visibilityReplace_eq_bot_iff] at hdx
  exact hd hdx

/-- An orbit key is a key. -/
theorem IsOrbitKey.isKey (hx : IsOrbitKey k w x) : IsKey k w x := by
  obtain ⟨d, hdx, hd⟩ := hx
  exact ⟨d, fun h ↦ hd (h ▸ isSelfVisible_bot k), hdx⟩

/-- A value of `w` that is not self-visible at `k` has an orbit key. -/
theorem isOrbitKey_of_not_isSelfVisible {d : ι} (hd : ¬ IsSelfVisible k (w d)) :
    IsOrbitKey k w (w d) :=
  ⟨d, rfl, hd⟩

/-- A label whose key is an orbit key is a point `ω * b + n` with `n ≤ k`, of key `ω * b + k`. -/
private theorem IsOrbitKey.eq_pt (hx : IsOrbitKey k w x) :
    ∃ b n, n ≤ k ∧ x = pt b n ∧ visibilityReplace k k x = pt b k := by
  have hne := hx.isKey.ne_bot
  obtain ⟨d, hdx, hd⟩ := hx
  rcases eq_bot_or_eq_top_or_eq_pt (w d) with hw | hw | ⟨b', n', hw⟩
  · exact absurd (hw ▸ isSelfVisible_bot k) hd
  · exact absurd (hw ▸ isSelfVisible_top k) hd
  rw [hw, isSelfVisible_pt, not_le] at hd
  rw [hw, visibilityReplace_self_pt, max_eq_right hd.le] at hdx
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · exact absurd rfl hne
  · rw [visibilityReplace_top] at hdx
    exact absurd hdx (pt_ne_top _ _)
  · rw [visibilityReplace_self_pt] at hdx ⊢
    obtain ⟨rfl, hn⟩ := pt_inj hdx
    exact ⟨b', n, by omega, rfl, by rw [← hn]⟩

/-- A label whose key is an orbit key is not the formal top. -/
theorem IsOrbitKey.ne_top (hx : IsOrbitKey k w x) : x ≠ ⊤ := by
  obtain ⟨b, n, -, rfl, -⟩ := hx.eq_pt
  exact pt_ne_top _ _

variable [Fintype ι]

/-- The **key rank** of `x` for `w` at grade `k`: the number of distinct keys `vr k k (w d)` of the
values of `w` other than bottom that are at most the key `vr k k x` of `x`. -/
noncomputable def keyRank (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : ℕ :=
  valueRank (fun d ↦ visibilityReplace k k (w d)) (visibilityReplace k k x)

open Classical in
/-- The **code block** of `x` for `w` at grade `k`, with `r` the key rank of `x`: the block `0` of
the natural strip when the key of `x` is the orbit key `k`; the block `2 r` when it is any other
orbit key or not a key of `w`; and the block `2 r - 1` of the canonical point of rank `r` when it
is a key of `w` and not an orbit key. -/
noncomputable def codeBlock (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : ℕ :=
  if IsOrbitKey k w x ∧ visibilityReplace k k x = gridPoint k 0 then 0
  else 2 * keyRank k w x - if IsKey k w x ∧ ¬ IsOrbitKey k w x then 1 else 0

open Classical in
/-- The **orbit map** of a labelling `w` at grade `k`: bottom is fixed; a label whose key is an
orbit key of `w` moves to its code block with its finite part (the block move); every other label
goes to the grid point `ω * b + k` of its code block `b`. -/
noncomputable def orbitMap (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Label.{u} :=
  if x = ⊥ then ⊥
  else if IsOrbitKey k w x then moveToBlock (gridPoint k (codeBlock k w x)) x
  else gridPoint k (codeBlock k w x)

/-- The **orbit code** of a labelling `w` at grade `k`: the orbit map applied to its values. -/
noncomputable def orbitCode (k : ℕ) (w : ι → Label.{u}) : ι → Label.{u} :=
  orbitMap k w ∘ w

/-- The orbit code at a cell. -/
theorem orbitCode_apply (d : ι) : orbitCode k w d = orbitMap k w (w d) := rfl

/-- The key rank depends only on the key. -/
theorem keyRank_congr (hxy : visibilityReplace k k x = visibilityReplace k k y) :
    keyRank k w x = keyRank k w y := by
  rw [keyRank, keyRank, hxy]

/-- The code block depends only on the key. -/
theorem codeBlock_congr (hxy : visibilityReplace k k x = visibilityReplace k k y) :
    codeBlock k w x = codeBlock k w y := by
  unfold codeBlock
  rw [keyRank_congr hxy, propext (isKey_congr (w := w) hxy),
    propext (isOrbitKey_congr (w := w) hxy), hxy]

/-- The key rank is monotone in the key. -/
theorem keyRank_le_keyRank (hxy : visibilityReplace k k x ≤ visibilityReplace k k y) :
    keyRank k w x ≤ keyRank k w y :=
  monotone_valueRank _ hxy

/-- The key rank grows strictly up to a key of `w`. -/
theorem keyRank_lt_keyRank (hy : IsKey k w y)
    (hxy : visibilityReplace k k x < visibilityReplace k k y) :
    keyRank k w x < keyRank k w y := by
  obtain ⟨d, hd, hdy⟩ := hy
  rw [keyRank, keyRank, ← hdy]
  exact valueRank_lt_valueRank (w := fun d ↦ visibilityReplace k k (w d))
    (by rwa [Ne, visibilityReplace_eq_bot_iff]) (hdy ▸ hxy)

/-- The key rank is at most the number of cells. -/
theorem keyRank_le_card (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) :
    keyRank k w x ≤ Fintype.card ι :=
  valueRank_le_card _ _

/-- A key of `w` has positive key rank. -/
theorem one_le_keyRank (hx : IsKey k w x) : 1 ≤ keyRank k w x := by
  have h := keyRank_lt_keyRank (x := ⊥) hx (by
    rw [visibilityReplace_bot]
    exact bot_lt_iff_ne_bot.mpr (by rw [Ne, visibilityReplace_eq_bot_iff]; exact hx.ne_bot))
  omega

/-- The code block is at most twice the key rank. -/
theorem codeBlock_le (k : ℕ) (w : ι → Label.{u}) (x : Label.{u}) :
    codeBlock k w x ≤ 2 * keyRank k w x := by
  unfold codeBlock
  split_ifs <;> omega

/-- Off the natural strip, the code block is at least `2 r - 1`, for the key rank `r`. -/
theorem le_codeBlock (hx : ¬ (IsOrbitKey k w x ∧ visibilityReplace k k x = gridPoint k 0)) :
    2 * keyRank k w x - 1 ≤ codeBlock k w x := by
  unfold codeBlock
  rw [ite_eq_right hx]
  split_ifs <;> omega

/-- The code block of an orbit key off the natural strip is twice its key rank. -/
theorem codeBlock_of_isOrbitKey (hx : IsOrbitKey k w x)
    (hn : visibilityReplace k k x ≠ gridPoint k 0) :
    codeBlock k w x = 2 * keyRank k w x := by
  unfold codeBlock
  rw [ite_eq_right fun h ↦ hn h.2, ite_eq_right fun h ↦ h.2 hx]
  omega

/-- The code block of a key that is not an orbit key is `2 r - 1`, for its key rank `r`. -/
theorem codeBlock_of_not_isOrbitKey (hk : IsKey k w x) (hx : ¬ IsOrbitKey k w x) :
    codeBlock k w x = 2 * keyRank k w x - 1 := by
  unfold codeBlock
  rw [ite_eq_right fun h ↦ hx h.1, ite_eq_left ⟨hk, hx⟩]

/-- The natural strip has code block `0`. -/
theorem codeBlock_of_natural (hx : IsOrbitKey k w x)
    (hn : visibilityReplace k k x = gridPoint k 0) : codeBlock k w x = 0 := by
  unfold codeBlock
  rw [ite_eq_left ⟨hx, hn⟩]

/-- A label other than bottom has a key at least the least grid point. -/
theorem gridPoint_zero_le_visibilityReplace (hx : x ≠ ⊥) :
    gridPoint.{u} k 0 ≤ visibilityReplace k k x :=
  gridPoint_zero_le (isSelfVisible_visibilityReplace_self k x)
    (by rwa [Ne, visibilityReplace_eq_bot_iff])

/-- **The code block grows strictly up to a key of `w`.** -/
theorem codeBlock_lt_codeBlock (hx : x ≠ ⊥) (hy : IsKey k w y)
    (hxy : visibilityReplace k k x < visibilityReplace k k y) :
    codeBlock k w x < codeBlock k w y := by
  have hr := keyRank_lt_keyRank hy hxy
  have h1 := codeBlock_le k w x
  have hn : ¬ (IsOrbitKey k w y ∧ visibilityReplace k k y = gridPoint k 0) := fun h ↦
    absurd ((gridPoint_zero_le_visibilityReplace hx).trans_lt hxy) (by rw [h.2]; exact lt_irrefl _)
  have h2 := le_codeBlock hn
  omega

/-- **On the keys of `w` the code block is an order embedding.** -/
theorem codeBlock_le_codeBlock_iff (hx : IsKey k w x) (hy : IsKey k w y) :
    codeBlock k w x ≤ codeBlock k w y ↔ visibilityReplace k k x ≤ visibilityReplace k k y := by
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun h ↦ ?_⟩
  · exact absurd h (not_le.mpr (codeBlock_lt_codeBlock hy.ne_bot hx hlt))
  · rcases h.lt_or_eq with h | h
    · exact (codeBlock_lt_codeBlock hx.ne_bot hy h).le
    · exact (codeBlock_congr h).le

/-- On the keys of `w`, equal code blocks are equal keys. -/
theorem visibilityReplace_eq_of_codeBlock_eq (hx : IsKey k w x) (hy : IsKey k w y)
    (h : codeBlock k w x = codeBlock k w y) :
    visibilityReplace k k x = visibilityReplace k k y :=
  le_antisymm ((codeBlock_le_codeBlock_iff hx hy).mp h.le)
    ((codeBlock_le_codeBlock_iff hy hx).mp h.ge)

/-! ### The orbit map -/

/-- The orbit map fixes bottom. -/
@[simp] theorem orbitMap_bot : orbitMap k w ⊥ = ⊥ := ite_eq_left rfl

/-- The orbit map at a label whose key is an orbit key. -/
theorem orbitMap_of_isOrbitKey (hx : IsOrbitKey k w x) :
    orbitMap k w x = moveToBlock (gridPoint k (codeBlock k w x)) x := by
  rw [orbitMap, ite_eq_right hx.isKey.ne_bot, ite_eq_left hx]

/-- The orbit map at a label other than bottom whose key is not an orbit key. -/
theorem orbitMap_of_not_isOrbitKey (hx0 : x ≠ ⊥) (hx : ¬ IsOrbitKey k w x) :
    orbitMap k w x = gridPoint k (codeBlock k w x) := by
  rw [orbitMap, ite_eq_right hx0, ite_eq_right hx]

/-- **The shape of the orbit map**: a label other than bottom goes to a point of its code block
with finite part at most `k`, exactly `k` off the orbit keys, and the finite part of the label on
an orbit key. -/
private theorem orbitMap_eq_pt (hx0 : x ≠ ⊥) :
    ∃ n ≤ k, orbitMap k w x = pt (codeBlock k w x : Ordinal.{u}) n ∧
      (IsOrbitKey k w x → ∃ b, x = pt b n) ∧ (¬ IsOrbitKey k w x → n = k) := by
  by_cases hx : IsOrbitKey k w x
  · obtain ⟨b, n, hn, rfl, -⟩ := hx.eq_pt
    refine ⟨n, hn, ?_, fun _ ↦ ⟨b, rfl⟩, fun h ↦ absurd hx h⟩
    rw [orbitMap_of_isOrbitKey hx, moveToBlock_pt, gridPoint_eq_pt, blockIndex_pt]
  · exact ⟨k, le_rfl, orbitMap_of_not_isOrbitKey hx0 hx, fun h ↦ absurd h hx, fun _ ↦ rfl⟩

/-- The orbit map sends a label to bottom exactly when it is bottom. -/
@[simp] theorem orbitMap_eq_bot_iff : orbitMap k w x = ⊥ ↔ x = ⊥ := by
  refine ⟨fun h ↦ by_contra fun hx0 ↦ ?_, by rintro rfl; exact orbitMap_bot⟩
  obtain ⟨n, -, he, -⟩ := orbitMap_eq_pt (w := w) hx0
  exact pt_ne_bot _ _ (he ▸ h)

/-- **The orbit map is never the formal top.** -/
theorem orbitMap_ne_top (x : Label.{u}) : orbitMap k w x ≠ ⊤ := by
  by_cases hx0 : x = ⊥
  · rw [hx0, orbitMap_bot]
    exact bot_ne_top
  · obtain ⟨n, -, he, -⟩ := orbitMap_eq_pt (w := w) hx0
    rw [he]
    exact pt_ne_top _ _

/-- **The orbit map is short at `k`.** -/
theorem isShort_orbitMap (x : Label.{u}) : IsShort k (orbitMap k w x) := by
  by_cases hx0 : x = ⊥
  · rw [hx0, orbitMap_bot]
    exact isShort_bot k
  · obtain ⟨n, hn, he, -⟩ := orbitMap_eq_pt (w := w) hx0
    rw [he]
    exact isShort_pt.mpr hn

/-- **The key of the orbit map is the grid point of the code block.** -/
theorem visibilityReplace_orbitMap (hx0 : x ≠ ⊥) :
    visibilityReplace k k (orbitMap k w x) = gridPoint k (codeBlock k w x) := by
  obtain ⟨n, hn, he, -⟩ := orbitMap_eq_pt (w := w) hx0
  rw [he, visibilityReplace_self_pt, max_eq_right hn, gridPoint_eq_pt]

/-- The orbit map lies at or above the start of its code block. -/
private theorem pt_zero_le_orbitMap (hx0 : x ≠ ⊥) :
    pt (codeBlock k w x : Ordinal.{u}) 0 ≤ orbitMap k w x := by
  obtain ⟨n, -, he, -⟩ := orbitMap_eq_pt (w := w) hx0
  rw [he]
  exact pt_le_pt_iff.mpr (.inr ⟨rfl, Nat.zero_le n⟩)

/-- The orbit map lies at or below the grid point of its code block. -/
theorem orbitMap_le_gridPoint (x : Label.{u}) :
    orbitMap k w x ≤ gridPoint k (codeBlock k w x) := by
  by_cases hx0 : x = ⊥
  · rw [hx0, orbitMap_bot]
    exact bot_le
  · obtain ⟨n, hn, he, -⟩ := orbitMap_eq_pt (w := w) hx0
    rw [he, gridPoint_eq_pt]
    exact pt_le_pt_iff.mpr (.inr ⟨rfl, hn⟩)

/-- The orbit map keeps self-visibility at `k`, and keeps the lack of it on the orbit keys. -/
theorem isSelfVisible_orbitMap_iff (hx0 : x ≠ ⊥) :
    IsSelfVisible k (orbitMap k w x) ↔ ¬ IsOrbitKey k w x ∨ IsSelfVisible k x := by
  obtain ⟨n, -, he, hor, hnor⟩ := orbitMap_eq_pt (w := w) hx0
  rw [he, isSelfVisible_pt]
  by_cases hx : IsOrbitKey k w x
  · obtain ⟨b, rfl⟩ := hor hx
    rw [isSelfVisible_pt]
    exact ⟨fun h ↦ .inr h, fun h ↦ h.resolve_left (not_not.mpr hx)⟩
  · exact ⟨fun _ ↦ .inl hx, fun _ ↦ (hnor hx).ge⟩

/-- **The orbit map is monotone.** -/
theorem monotone_orbitMap (k : ℕ) (w : ι → Label.{u}) : Monotone (orbitMap k w) := by
  intro x y hxy
  by_cases hx0 : x = ⊥
  · rw [hx0, orbitMap_bot]
    exact bot_le
  have hy0 : y ≠ ⊥ := fun hy ↦ hx0 (le_bot_iff.mp (hy ▸ hxy))
  have hv := monotone_visibilityReplace (k := k) le_rfl hxy
  rcases hv.lt_or_eq with hlt | heq
  · -- A larger key: a larger code block, or the same block with the grid point.
    have hblock : codeBlock k w x < codeBlock k w y ∨
        codeBlock k w x = codeBlock k w y ∧ ¬ IsOrbitKey k w y := by
      by_cases hy : IsKey k w y
      · exact .inl (codeBlock_lt_codeBlock hx0 hy hlt)
      · have hyo : ¬ IsOrbitKey k w y := fun h ↦ hy h.isKey
        have hcy : codeBlock k w y = 2 * keyRank k w y := by
          unfold codeBlock
          rw [ite_eq_right fun h ↦ hyo h.1, ite_eq_right fun h ↦ hy h.1]
          omega
        have := keyRank_le_keyRank (w := w) hlt.le
        have := codeBlock_le k w x
        rcases (show codeBlock k w x ≤ codeBlock k w y by omega).lt_or_eq with h | h
        exacts [.inl h, .inr ⟨h, hyo⟩]
    rcases hblock with hb | ⟨hb, hyo⟩
    · refine (orbitMap_le_gridPoint x).trans (le_trans ?_ (pt_zero_le_orbitMap hy0))
      rw [gridPoint_eq_pt]
      exact (pt_lt_pt_of_lt (by exact_mod_cast hb) _ _).le
    · rw [orbitMap_of_not_isOrbitKey hy0 hyo, ← hb]
      exact orbitMap_le_gridPoint x
  · -- The same key: the same block, and the block move is monotone on a strip.
    by_cases hx : IsOrbitKey k w x
    · have hy : IsOrbitKey k w y := (isOrbitKey_congr heq).mp hx
      rw [orbitMap_of_isOrbitKey hx, orbitMap_of_isOrbitKey hy, codeBlock_congr heq]
      exact moveToBlock_le_moveToBlock hxy heq
    · have hy : ¬ IsOrbitKey k w y := fun h ↦ hx ((isOrbitKey_congr heq).mpr h)
      rw [orbitMap_of_not_isOrbitKey hx0 hx, orbitMap_of_not_isOrbitKey hy0 hy,
        codeBlock_congr heq]

/-- **N0: the orbit map is a witness bounded by grade `k`.** -/
theorem isWitness_orbitMap (k : ℕ) (w : ι → Label.{u}) :
    IsWitness (stepSuppressor.{u} k) (orbitMap k w) where
  antitone := (IsWitness.id_step k).antitone
  isSelfVisible := (IsWitness.id_step k).isSelfVisible
  map_bot := orbitMap_bot
  monotone := monotone_orbitMap k w
  visibilityReplace_comm x j hx i hi := by
    by_cases hj : j ≤ k
    · have hkey : visibilityReplace k k (visibilityReplace j i x) = visibilityReplace k k x :=
        visibilityReplace_self_visibilityReplace_of_le hi hj x
      by_cases hx0 : x = ⊥
      · simp [hx0]
      have hx0' : visibilityReplace j i x ≠ ⊥ := by rwa [Ne, visibilityReplace_eq_bot_iff]
      by_cases ho : IsOrbitKey k w x
      · rw [orbitMap_of_isOrbitKey ho, orbitMap_of_isOrbitKey ((isOrbitKey_congr hkey).mpr ho),
          codeBlock_congr hkey, moveToBlock_visibilityReplace]
      · rw [orbitMap_of_not_isOrbitKey hx0 ho,
          orbitMap_of_not_isOrbitKey hx0' fun h ↦ ho ((isOrbitKey_congr hkey).mp h),
          codeBlock_congr hkey]
        exact (((isSelfVisible_gridPoint k _).mono hj).visibilityReplace_eq i).symm
    · rw [stepSuppressor_of_lt (not_le.mp hj), le_bot_iff, orbitMap_eq_bot_iff] at hx
      simp [hx]

/-! ### The orbit code -/

/-- **The orbit code is bottom exactly where the labelling is.** -/
@[simp] theorem orbitCode_eq_bot_iff {d : ι} : orbitCode k w d = ⊥ ↔ w d = ⊥ :=
  orbitMap_eq_bot_iff

/-- **The orbit code is never the formal top.** -/
theorem orbitCode_ne_top (d : ι) : orbitCode k w d ≠ ⊤ := orbitMap_ne_top _

/-- **The orbit code is short at `k`.** -/
theorem isShort_orbitCode (d : ι) : IsShort k (orbitCode k w d) := isShort_orbitMap _

/-- **On the values of `w`, the keys of the orbit code are ordered as the keys of `w`.** -/
theorem visibilityReplace_orbitCode_le_iff {d e : ι} (hd : w d ≠ ⊥) (he : w e ≠ ⊥) :
    visibilityReplace k k (orbitCode k w e) ≤ visibilityReplace k k (orbitCode k w d) ↔
      visibilityReplace k k (w e) ≤ visibilityReplace k k (w d) := by
  rw [orbitCode_apply, orbitCode_apply, visibilityReplace_orbitMap he,
    visibilityReplace_orbitMap hd, gridPoint_le_gridPoint]
  exact codeBlock_le_codeBlock_iff (isKey_apply_iff.mpr he) (isKey_apply_iff.mpr hd)

/-- Grid points of one grade are equal exactly when their blocks are. -/
private theorem gridPoint_inj {b b' : ℕ} : gridPoint.{u} k b = gridPoint k b' ↔ b = b' :=
  ⟨fun h ↦ le_antisymm (gridPoint_le_gridPoint.mp h.le) (gridPoint_le_gridPoint.mp h.ge),
    fun h ↦ h ▸ rfl⟩

/-- The key of the orbit code at a cell. -/
private theorem visibilityReplace_orbitCode_eq (d : ι) :
    visibilityReplace k k (orbitCode k w d) =
      if w d = ⊥ then ⊥ else gridPoint k (codeBlock k w (w d)) := by
  by_cases hd : w d = ⊥
  · rw [ite_eq_left hd, orbitCode_eq_bot_iff.mpr hd, visibilityReplace_bot]
  · rw [ite_eq_right hd]
    exact visibilityReplace_orbitMap hd

/-- **The orbit code keeps the key ranks.** -/
theorem keyRank_orbitCode {d : ι} (hd : w d ≠ ⊥) :
    keyRank k (orbitCode k w) (orbitCode k w d) = keyRank k w (w d) := by
  classical
  have hvv (x : Label.{u}) :
      visibilityReplace k k (visibilityReplace k k x) = visibilityReplace k k x :=
    visibilityReplace_self_visibilityReplace le_rfl x
  set φ : Label.{u} → Label.{u} := fun K ↦ if K = ⊥ then ⊥ else gridPoint k (codeBlock k w K)
    with hφ_def
  have hφ (e : ι) :
      visibilityReplace k k (orbitCode k w e) = φ (visibilityReplace k k (w e)) := by
    rw [visibilityReplace_orbitCode_eq, hφ_def]
    simp only [visibilityReplace_eq_bot_iff]
    split_ifs
    · rfl
    · rw [codeBlock_congr (hvv (w e)).symm]
  -- A key of `w` has a key of `w`, and the grid point of its code block.
  have hkey {K : Label.{u}} (hK : K ∈ univ.image fun e ↦ visibilityReplace k k (w e))
      (hK0 : K ≠ ⊥) : IsKey k w K ∧ visibilityReplace k k K = K := by
    obtain ⟨e, -, rfl⟩ := mem_image.mp hK
    refine ⟨⟨e, fun he ↦ hK0 (by rw [he, visibilityReplace_bot]), (hvv _).symm⟩, hvv _⟩
  have hφne {K : Label.{u}} (hK0 : K ≠ ⊥) : φ K = gridPoint k (codeBlock k w K) := ite_eq_right hK0
  have hd' : visibilityReplace k k (w d) ≠ ⊥ := by rwa [Ne, visibilityReplace_eq_bot_iff]
  have hdkey := hkey (mem_image_of_mem _ (mem_univ d)) hd'
  have himage : (univ.image fun e ↦ visibilityReplace k k (orbitCode k w e)) =
      (univ.image fun e ↦ visibilityReplace k k (w e)).image φ := by
    rw [image_image]
    exact image_congr fun e _ ↦ hφ e
  rw [keyRank, keyRank, valueRank, valueRank, himage, filter_image, hφ d, card_image_of_injOn]
  · refine congrArg Finset.card (filter_congr fun K hK ↦ ?_)
    by_cases hK0 : K = ⊥
    · simp [hK0, φ]
    obtain ⟨hKk, hKv⟩ := hkey hK hK0
    rw [hφne hK0, hφne hd', gridPoint_le_gridPoint, codeBlock_le_codeBlock_iff hKk hdkey.1, hKv,
      hdkey.2]
    exact ⟨fun h ↦ ⟨hK0, h.2⟩, fun h ↦ ⟨gridPoint_ne_bot _ _, h.2⟩⟩
  · intro K hK K' hK' hKK'
    have hK0 : K ≠ ⊥ := fun h ↦ (mem_filter.mp hK).2.1 (by rw [h]; rfl)
    have hK0' : K' ≠ ⊥ := fun h ↦ (mem_filter.mp hK').2.1 (by rw [h]; rfl)
    obtain ⟨hKk, hKv⟩ := hkey (mem_filter.mp hK).1 hK0
    obtain ⟨hKk', hKv'⟩ := hkey (mem_filter.mp hK').1 hK0'
    have h := visibilityReplace_eq_of_codeBlock_eq hKk hKk'
      (gridPoint_inj.mp ((hφne hK0).symm.trans (hKK'.trans (hφne hK0'))))
    rwa [hKv, hKv'] at h

/-- **N1, idempotence**: the orbit code of an orbit code is itself. -/
theorem orbitCode_orbitCode : orbitCode k (orbitCode k w) = orbitCode k w := by
  funext d
  by_cases hd : w d = ⊥
  · have hc : orbitCode k w d = ⊥ := orbitCode_eq_bot_iff.mpr hd
    rw [hc, orbitCode_eq_bot_iff, hc]
  have hc : orbitCode k w d ≠ ⊥ := by rwa [Ne, orbitCode_eq_bot_iff]
  have hkey : IsKey k (orbitCode k w) (orbitCode k w d) := isKey_apply_iff.mpr hc
  have hdkey : IsKey k w (w d) := isKey_apply_iff.mpr hd
  have hvc : visibilityReplace k k (orbitCode k w d) = gridPoint k (codeBlock k w (w d)) :=
    visibilityReplace_orbitMap hd
  -- The codes with the key of the code of `d` are the codes of the values with the key of `w d`.
  have hsame {e : ι} (he : w e ≠ ⊥) :
      visibilityReplace k k (orbitCode k w e) = visibilityReplace k k (orbitCode k w d) ↔
        visibilityReplace k k (w e) = visibilityReplace k k (w d) := by
    rw [le_antisymm_iff, le_antisymm_iff, visibilityReplace_orbitCode_le_iff hd he,
      visibilityReplace_orbitCode_le_iff he hd]
  have horb : IsOrbitKey k (orbitCode k w) (orbitCode k w d) ↔ IsOrbitKey k w (w d) := by
    constructor
    · rintro ⟨e, hek, hesv⟩
      have he : w e ≠ ⊥ := fun he ↦ hesv (orbitCode_eq_bot_iff.mpr he ▸ isSelfVisible_bot k)
      have := (not_iff_not.mpr (isSelfVisible_orbitMap_iff he)).mp hesv
      push Not at this
      exact ⟨e, (hsame he).mp hek, this.2⟩
    · rintro ⟨e, hek, hesv⟩
      have he : w e ≠ ⊥ := fun he ↦ hesv (he ▸ isSelfVisible_bot k)
      refine ⟨e, (hsame he).mpr hek, fun h ↦ ?_⟩
      rcases (isSelfVisible_orbitMap_iff he).mp h with h | h
      · exact h (isOrbitKey_of_not_isSelfVisible hesv)
      · exact hesv h
  have hcb : codeBlock k (orbitCode k w) (orbitCode k w d) = codeBlock k w (w d) := by
    by_cases ho : IsOrbitKey k w (w d)
    · by_cases hn : visibilityReplace k k (w d) = gridPoint k 0
      · rw [codeBlock_of_natural ho hn, codeBlock_of_natural (horb.mpr ho)]
        rw [hvc, codeBlock_of_natural ho hn]
      · rw [codeBlock_of_isOrbitKey ho hn, codeBlock_of_isOrbitKey (horb.mpr ho),
          keyRank_orbitCode hd]
        rw [hvc, Ne, gridPoint_inj, codeBlock_of_isOrbitKey ho hn]
        have := one_le_keyRank hdkey
        omega
    · rw [codeBlock_of_not_isOrbitKey hdkey ho,
        codeBlock_of_not_isOrbitKey hkey (mt horb.mp ho), keyRank_orbitCode hd]
  -- Unfold both orbit codes at `d` to the orbit maps of the values.
  change orbitMap k (orbitCode k w) (orbitCode k w d) = orbitMap k w (w d)
  by_cases ho : IsOrbitKey k w (w d)
  · rw [orbitMap_of_isOrbitKey (horb.mpr ho), hcb, orbitCode_apply, orbitMap_of_isOrbitKey ho,
      moveToBlock_moveToBlock]
  · rw [orbitMap_of_not_isOrbitKey hc (mt horb.mp ho), hcb, orbitMap_of_not_isOrbitKey hd ho]

/-- The orbit map at `x` depends only on the key rank of `x` and on whether it is a key and an
orbit key. -/
theorem orbitMap_congr (hrank : keyRank k w x = keyRank k w' x) (hkey : IsKey k w x ↔ IsKey k w' x)
    (horb : IsOrbitKey k w x ↔ IsOrbitKey k w' x) : orbitMap k w x = orbitMap k w' x := by
  unfold orbitMap codeBlock
  rw [hrank, propext hkey, propext horb]

omit [Fintype ι] in
/-- Below a cap self-visible at `k`, a key at most the key of a value below the cap is a key of
every labelling agreeing capped at the cap. -/
private theorem exists_visibilityReplace_eq (hh : IsSelfVisible k h)
    (hag : ∀ d, min (w d) h = min (w' d) h) {d : ι} (hd : w d < h) {e : ι}
    (he : visibilityReplace k k (w e) ≤ visibilityReplace k k (w d)) :
    ∃ e', visibilityReplace k k (w' e') = visibilityReplace k k (w e) := by
  have hdh : visibilityReplace k k (w d) ≤ h :=
    (monotone_visibilityReplace le_rfl hd.le).trans_eq hh
  rcases lt_or_ge (w e) h with heh | heh
  · exact ⟨e, by rw [eq_of_min_eq_of_lt (hag e) heh]⟩
  · refine ⟨d, ?_⟩
    rw [eq_of_min_eq_of_lt (hag d) hd]
    exact (le_antisymm he (hdh.trans (heh.trans (le_visibilityReplace (Nat.le_succ k) _)))).symm

/-- **N2, prefix stability**: two labellings that agree capped at a cap `h` self-visible at `k`
have the same orbit code at every cell whose value lies below `h`. -/
theorem orbitCode_eq_of_min_eq (hh : IsSelfVisible k h) (hag : ∀ d, min (w d) h = min (w' d) h)
    {d : ι} (hd : w d < h) : orbitCode k w d = orbitCode k w' d := by
  have hwd : w' d = w d := eq_of_min_eq_of_lt (hag d) hd
  have hd' : w' d < h := hwd ▸ hd
  have hag' : ∀ e, min (w' e) h = min (w e) h := fun e ↦ (hag e).symm
  rw [orbitCode_apply, orbitCode_apply, hwd]
  by_cases hd0 : w d = ⊥
  · rw [hd0, orbitMap_bot, orbitMap_bot]
  have hdh : visibilityReplace k k (w d) ≤ h :=
    (monotone_visibilityReplace le_rfl hd.le).trans_eq hh
  refine orbitMap_congr ?_ ?_ ?_
  · rw [keyRank, keyRank, valueRank, valueRank]
    congr 1
    ext K
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, rfl⟩, hK0, hKd⟩
      exact ⟨exists_visibilityReplace_eq hh hag hd hKd, hK0, hKd⟩
    · rintro ⟨⟨e, rfl⟩, hK0, hKd⟩
      have hKd' : visibilityReplace k k (w' e) ≤ visibilityReplace k k (w' d) := hwd ▸ hKd
      obtain ⟨e', he'⟩ := exists_visibilityReplace_eq hh hag' hd' hKd'
      exact ⟨⟨e', he'⟩, hK0, hKd⟩
  · rw [isKey_apply_iff]
    exact ⟨fun _ ↦ ⟨d, hwd ▸ hd0, by rw [hwd]⟩, fun _ ↦ hd0⟩
  · -- An orbit witness lies below `h`, where the two labellings agree.
    have hlow {v v' : ι → Label.{u}} (hagv : ∀ e, min (v e) h = min (v' e) h) {e : ι}
        (hek : visibilityReplace k k (v e) = visibilityReplace k k (w d))
        (hesv : ¬ IsSelfVisible k (v e)) : v' e = v e := by
      refine eq_of_min_eq_of_lt (hagv e) (lt_of_le_of_ne ?_ fun h' ↦ hesv (h' ▸ hh))
      exact (le_visibilityReplace (Nat.le_succ k) _).trans (hek.trans_le hdh)
    constructor
    · rintro ⟨e, hek, hesv⟩
      exact ⟨e, by rw [hlow hag hek hesv, hek], by rwa [hlow hag hek hesv]⟩
    · rintro ⟨e, hek, hesv⟩
      exact ⟨e, by rw [hlow hag' hek hesv, hek], by rwa [hlow hag' hek hesv]⟩

/-- A cap self-visible and short at `k`, other than bottom and the formal top, is a grid point
`ω * c + k`. -/
private theorem exists_eq_pt_of_isShort (hh : IsSelfVisible k h) (hs : IsShort k h)
    (h0 : h ≠ ⊥) (htop : h ≠ ⊤) : ∃ c, h = pt c k := by
  rcases eq_bot_or_eq_top_or_eq_pt h with rfl | rfl | ⟨c, n, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl htop
  · exact ⟨c, by rw [le_antisymm (isShort_pt.mp hs) (isSelfVisible_pt.mp hh)]⟩

/-- **N3, relative room.**  Let `a` be orbit-canonical (`orbitCode k a = a`) and let `w` agree
with `a` capped at a cap `h` self-visible and short at `k`.  Then the orbit code of `w` agrees with
`a` capped at `h`.  Below `h` this is prefix stability.  At a cell where `w` is at least `h`, write
`h = ω * c + k` and let `R` be the number of keys of `w` below `h`, shared with `a`.  If some value
below `h` has the key `h`, it is a value of `a`, and canonical in `a`, so the orbit of `h` is in the
block `c`; the value `h` itself is coded by `h`, and any larger key by a larger code block.
Otherwise the least value of `a` at least `h` has key rank `R + 1` in `a`, so `c ≤ 2 R + 1`, while
every value of `w` at least `h` has code block at least `2 R + 1`, and exactly `2 R + 1` only off
the orbit keys, where its code is `ω * c + k`. -/
theorem min_orbitCode_eq (hh : IsSelfVisible k h) (hs : IsShort k h) (ha : orbitCode k a = a)
    (hag : ∀ d, min (w d) h = min (a d) h) (d : ι) :
    min (orbitCode k w d) h = min (a d) h := by
  classical
  have haa (e : ι) : orbitMap k a (a e) = a e := congrFun ha e
  rcases lt_or_ge (w d) h with hd | hd
  · rw [orbitCode_eq_of_min_eq hh hag hd, orbitCode_apply, haa]
  have had : h ≤ a d := le_of_min_eq_of_le (hag d) hd
  rw [min_eq_right had]
  refine min_eq_right ?_
  rw [orbitCode_apply]
  by_cases h0 : h = ⊥
  · rw [h0]
    exact bot_le
  by_cases htop : h = ⊤
  · -- At the formal top the two labellings are equal.
    have hwa : w = a := funext fun e ↦ by simpa [htop] using hag e
    subst hwa
    rw [haa]
    exact had
  obtain ⟨c, rfl⟩ := exists_eq_pt_of_isShort hh hs h0 htop
  have hx0 : w d ≠ ⊥ := ne_bot_of_le_ne_bot (pt_ne_bot _ _) hd
  have hxkey : IsKey k w (w d) := isKey_apply_iff.mpr hx0
  have hxh : pt c k ≤ visibilityReplace k k (w d) :=
    hd.trans (le_visibilityReplace (Nat.le_succ k) _)
  have hshare' (e : ι) (he : a e < pt c k) : w e = a e := eq_of_min_eq_of_lt (hag e).symm he
  by_cases hS : ∃ e, w e < pt c k ∧ visibilityReplace k k (w e) = pt c k
  · -- The orbit of the key `h`: its block is `c`.
    obtain ⟨e, he, hek⟩ := hS
    have he0 : w e ≠ ⊥ := fun h ↦ pt_ne_bot c k (by rw [← hek, h, visibilityReplace_bot])
    have hcode : orbitMap k w (w e) = w e := by
      have h' := orbitCode_eq_of_min_eq hh hag he
      rwa [orbitCode_apply, orbitCode_apply, haa, eq_of_min_eq_of_lt (hag e) he] at h'
    obtain ⟨m, hm, hwe⟩ : ∃ m, m < k ∧ w e = pt c m := by
      rcases eq_bot_or_eq_top_or_eq_pt (w e) with h' | h' | ⟨b, m, h'⟩
      · exact absurd h' he0
      · exact absurd (h' ▸ he) (not_lt.mpr le_top)
      · rw [h', visibilityReplace_self_pt] at hek
        obtain ⟨rfl, hmk⟩ := pt_inj hek
        refine ⟨m, lt_of_le_of_ne (by omega) fun hmk' ↦ ?_, h'⟩
        rw [h', hmk'] at he
        exact lt_irrefl _ he
    have heo : IsOrbitKey k w (w e) :=
      isOrbitKey_of_not_isSelfVisible (by rw [hwe, isSelfVisible_pt]; omega)
    have hcb : ((codeBlock k w (w e) : ℕ) : Ordinal.{u}) = c := by
      obtain ⟨n', -, hpt, -, -⟩ := orbitMap_eq_pt (w := w) he0
      exact (pt_inj (hwe.symm.trans (hcode.symm.trans hpt))).1.symm
    rcases (hek.trans_le hxh).lt_or_eq with hlt | heq
    · have hlt' := codeBlock_lt_codeBlock he0 hxkey hlt
      refine (pt_lt_pt_of_lt ?_ k 0).le.trans (pt_zero_le_orbitMap hx0)
      rw [← hcb]
      exact_mod_cast hlt'
    · have hxeq : w d = pt c k :=
        le_antisymm ((le_visibilityReplace (Nat.le_succ k) _).trans (heq.symm.trans hek).le) hd
      rw [orbitMap_of_isOrbitKey ((isOrbitKey_congr heq).mp heo), ← codeBlock_congr heq, hxeq,
        moveToBlock_pt, gridPoint_eq_pt, blockIndex_pt, hcb]
  · push Not at hS
    -- The keys of `w` below `h`, which are the keys of `a` below `h`.
    set L : Finset Label.{u} :=
      {y ∈ univ.image (fun e ↦ visibilityReplace k k (w e)) | y ≠ ⊥ ∧ y < pt c k} with hL
    have hxr : #L + 1 ≤ keyRank k w (w d) := by
      have hnot : visibilityReplace k k (w d) ∉ L := fun hm ↦
        not_lt.mpr hxh (mem_filter.mp hm).2.2
      have hsub : insert (visibilityReplace k k (w d)) L ⊆
          {y ∈ univ.image fun e ↦ visibilityReplace k k (w e) |
            y ≠ ⊥ ∧ y ≤ visibilityReplace k k (w d)} := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ d),
            by rwa [Ne, visibilityReplace_eq_bot_iff], le_rfl⟩
        · obtain ⟨hyimg, hy0, hylt⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hyimg, hy0, (hylt.trans_le hxh).le⟩
      calc #L + 1 = #(insert (visibilityReplace k k (w d)) L) := (card_insert_of_notMem hnot).symm
        _ ≤ keyRank k w (w d) := card_le_card hsub
    -- The least value of `a` at least `h` has key rank at most `#L + 1` in `a`.
    obtain ⟨e₀, he₀, hmin⟩ := exists_min_image ({e | pt c k ≤ a e} : Finset ι) a
      ⟨d, mem_filter.mpr ⟨mem_univ d, had⟩⟩
    have he₀h : pt c k ≤ a e₀ := (mem_filter.mp he₀).2
    have hv0 : a e₀ ≠ ⊥ := ne_bot_of_le_ne_bot (pt_ne_bot _ _) he₀h
    have hvr : keyRank k a (a e₀) ≤ #L + 1 := by
      have hsub : {y ∈ univ.image fun e ↦ visibilityReplace k k (a e) |
          y ≠ ⊥ ∧ y ≤ visibilityReplace k k (a e₀)} ⊆ insert (visibilityReplace k k (a e₀)) L := by
        intro y hy
        obtain ⟨hyimg, hy0, hyle⟩ := mem_filter.mp hy
        obtain ⟨e', -, rfl⟩ := mem_image.mp hyimg
        rcases lt_or_ge (a e') (pt c k) with hlt | hge
        · have hw' := hshare' e' hlt
          have hle : visibilityReplace k k (a e') ≤ pt c k :=
            (monotone_visibilityReplace le_rfl hlt.le).trans_eq hh
          have hne : visibilityReplace k k (a e') ≠ pt c k := by
            rw [← hw']
            exact hS e' (hw' ▸ hlt)
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨e', mem_univ _, by rw [hw']⟩,
            hy0, lt_of_le_of_ne hle hne⟩)
        · exact mem_insert.mpr (.inl (le_antisymm hyle
            (monotone_visibilityReplace le_rfl (hmin e' (mem_filter.mpr ⟨mem_univ _, hge⟩)))))
      exact (card_le_card hsub).trans (card_insert_le _ _)
    -- Hence `c ≤ 2 #L + 1`.
    obtain ⟨n₀, -, hpt₀, -, -⟩ := orbitMap_eq_pt (w := a) hv0
    rw [haa] at hpt₀
    have hcb₀ := codeBlock_le k a (a e₀)
    have hcle : c ≤ ((2 * #L + 1 : ℕ) : Ordinal.{u}) := by
      have hle := he₀h
      rw [hpt₀] at hle
      by_cases hcb : codeBlock k a (a e₀) ≤ 2 * #L + 1
      · rcases pt_le_pt_iff.mp hle with hlt | ⟨heq, -⟩
        · exact hlt.le.trans (by exact_mod_cast hcb)
        · exact heq.le.trans (by exact_mod_cast hcb)
      · -- The code block `2 #L + 2` is that of an orbit key, which cannot be the key `h`.
        have ho : IsOrbitKey k a (a e₀) := by
          by_contra ho
          rw [codeBlock_of_not_isOrbitKey (isKey_apply_iff.mpr hv0) ho] at hcb
          omega
        rcases pt_le_pt_iff.mp hle with hlt | ⟨heq, hkn⟩
        · have : codeBlock k a (a e₀) = 2 * #L + 1 + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one] at hlt
          exact Order.lt_add_one_iff.mp hlt
        · exfalso
          obtain ⟨b₀, n₁, hn₁, ha₀, hvk⟩ := ho.eq_pt
          rw [hpt₀] at ha₀
          obtain ⟨hb₀, hn₀⟩ := pt_inj ha₀
          have hvr₀ : visibilityReplace k k (a e₀) = pt c k := by
            rw [hvk, ← hb₀, heq]
          obtain ⟨e', he'k, he'sv⟩ := ho
          have hae' : a e' < pt c k := lt_of_le_of_ne
            ((le_visibilityReplace (Nat.le_succ k) _).trans (he'k.trans hvr₀).le)
            fun h' ↦ he'sv (h' ▸ hh)
          exact hS e' (by rw [hshare' e' hae']; exact hae') (by rw [hshare' e' hae', he'k, hvr₀])
    obtain ⟨c', rfl⟩ : ∃ c' : ℕ, c = c' :=
      Ordinal.lt_omega0.mp (hcle.trans_lt (Ordinal.natCast_lt_omega0 _))
    have hcle' : c' ≤ 2 * #L + 1 := by exact_mod_cast hcle
    -- The code block of `w d` is at least `2 #L + 1`, and exactly that only off the orbit keys.
    have hnx : ¬ (IsOrbitKey k w (w d) ∧ visibilityReplace k k (w d) = gridPoint k 0) := by
      rintro ⟨⟨e, hek, hesv⟩, hn⟩
      have hc0 : c' = 0 := by
        have := hxh.trans_eq hn
        rw [gridPoint_eq_pt] at this
        rcases pt_le_pt_iff.mp this with h' | ⟨h', -⟩
        · exact absurd h' (by exact_mod_cast Nat.not_lt_zero c')
        · exact_mod_cast h'
      subst hc0
      have hwe : w e < pt ((0 : ℕ) : Ordinal.{u}) k := lt_of_le_of_ne
        ((le_visibilityReplace (Nat.le_succ k) _).trans (hek.trans hn).le)
        fun h' ↦ hesv (h' ▸ hh)
      exact hS e hwe (by rw [hek, hn]; rfl)
    have hxb := le_codeBlock hnx
    rcases (show c' ≤ codeBlock k w (w d) by omega).lt_or_eq with hlt | heq
    · exact (pt_lt_pt_of_lt (by exact_mod_cast hlt) k 0).le.trans (pt_zero_le_orbitMap hx0)
    · have hxo : ¬ IsOrbitKey k w (w d) := fun ho ↦ by
        have := codeBlock_of_isOrbitKey ho fun hn ↦ hnx ⟨ho, hn⟩
        omega
      rw [orbitMap_of_not_isOrbitKey hx0 hxo, ← heq]
      exact le_rfl

/-- **On values self-visible at `k`, the orbit code is the canonical code.** -/
theorem orbitCode_eq_canonicalCode (hv : ∀ d, IsSelfVisible k (w d)) :
    orbitCode k w = canonicalCode k w := by
  funext d
  by_cases hd : w d = ⊥
  · rw [orbitCode_eq_bot_iff.mpr hd, canonicalCode_eq_bot_iff.mpr hd]
  have ho : ¬ IsOrbitKey k w (w d) := fun ⟨e, _, he⟩ ↦ he (hv e)
  have hvw : (fun e ↦ visibilityReplace k k (w e)) = w := funext hv
  rw [orbitCode_apply, orbitMap_of_not_isOrbitKey hd ho,
    codeBlock_of_not_isOrbitKey (isKey_apply_iff.mpr hd) ho, canonicalCode_of_ne_bot (hv d) hd,
    canonicalPoint, keyRank, hvw, hv d]

/-- **The natural strip is kept**: the orbit code agrees with the labelling capped at the least
grid point `ω * 0 + k`.  It gives the literal reading at the cap `⊥`. -/
theorem min_orbitCode_gridPoint_zero (d : ι) :
    min (orbitCode k w d) (gridPoint k 0) = min (w d) (gridPoint k 0) := by
  by_cases hd : w d = ⊥
  · rw [orbitCode_eq_bot_iff.mpr hd, hd]
  by_cases hn : IsOrbitKey k w (w d) ∧ visibilityReplace k k (w d) = gridPoint k 0
  · rw [orbitCode_apply, orbitMap_of_isOrbitKey hn.1, codeBlock_of_natural hn.1 hn.2,
      moveToBlock_eq_self (by rw [hn.2]; exact isSelfVisible_gridPoint k 0)]
  -- Off the natural strip both are at least the least grid point.
  have h1 : 1 ≤ codeBlock k w (w d) := by
    have := le_codeBlock hn
    have := one_le_keyRank (k := k) (isKey_apply_iff.mpr hd)
    omega
  have hcode : gridPoint k 0 ≤ orbitCode k w d := by
    refine le_trans ?_ (pt_zero_le_orbitMap hd)
    rw [gridPoint_eq_pt]
    exact (pt_lt_pt_of_lt (by exact_mod_cast h1) _ _).le
  have hw : gridPoint k 0 ≤ w d := by
    by_contra hlt
    rw [not_le, gridPoint_eq_pt] at hlt
    rcases eq_bot_or_eq_top_or_eq_pt (w d) with h' | h' | ⟨b, m, h'⟩
    · exact hd h'
    · exact absurd (h' ▸ hlt) (not_lt.mpr le_top)
    rw [h'] at hlt
    rcases (pt_le_pt_iff.mp hlt.le) with hb | ⟨hb, hm⟩
    · exact absurd hb (by simp)
    have hm' : m < k := by
      rcases Nat.lt_or_ge m k with h'' | h''
      · exact h''
      · exact absurd hlt (not_lt.mpr (pt_le_pt_iff.mpr (.inr ⟨hb.symm, h''⟩)))
    refine hn ⟨isOrbitKey_of_not_isSelfVisible (by rw [h', isSelfVisible_pt]; omega), ?_⟩
    rw [h', visibilityReplace_self_pt, max_eq_right hm'.le, hb, gridPoint_eq_pt]
  rw [min_eq_right hcode, min_eq_right hw]

/-! ### The code grid -/

/-- The **code grid** at grade `k` with block bound `B`: bottom and the points `ω * b + f` with
`b ≤ B` and `f ≤ k`.  It contains the grid of the same bound and the orbit codes. -/
noncomputable def codeGrid (k B : ℕ) : Finset Label.{u} :=
  insert ⊥ (((range (B + 1)) ×ˢ (range (k + 1))).image fun p ↦
    ((ω * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) : Ordinal.{u}) : Label.{u}))

/-- Membership in the code grid. -/
theorem mem_codeGrid {B : ℕ} :
    x ∈ codeGrid k B ↔ x = ⊥ ∨ ∃ b ≤ B, ∃ f ≤ k,
      x = ((ω * (b : Ordinal.{u}) + (f : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) := by
  simp only [codeGrid, mem_insert, mem_image, mem_product, mem_range, Nat.lt_succ_iff,
    Prod.exists]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, f, ⟨hb, hf⟩, rfl⟩
    exact ⟨b, hb, f, hf, rfl⟩
  · rintro ⟨b, hb, f, hf, rfl⟩
    exact ⟨b, f, ⟨hb, hf⟩, rfl⟩

/-- The grid lies in the code grid of the same bound. -/
theorem grid_subset_codeGrid (k B : ℕ) : grid.{u} k B ⊆ codeGrid k B := fun x hx ↦ by
  rcases mem_grid.mp hx with rfl | ⟨b, hb, rfl⟩
  · exact mem_insert_self _ _
  · exact mem_codeGrid.mpr (.inr ⟨b, hb, k, le_rfl, rfl⟩)

/-- The code grid grows with its bound. -/
theorem codeGrid_mono {B B' : ℕ} (hB : B ≤ B') : codeGrid.{u} k B ⊆ codeGrid k B' := fun x hx ↦ by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, hb, f, hf, rfl⟩
  · exact mem_insert_self _ _
  · exact mem_codeGrid.mpr (.inr ⟨b, hb.trans hB, f, hf, rfl⟩)

/-- The members of the code grid are short at `k`. -/
theorem isShort_of_mem_codeGrid {B : ℕ} (hx : x ∈ codeGrid k B) : IsShort k x := by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, -, f, hf, rfl⟩
  exacts [isShort_bot k, isShort_pt.mpr hf]

/-- The members of the code grid are not the formal top. -/
theorem ne_top_of_mem_codeGrid {B : ℕ} (hx : x ∈ codeGrid k B) : x ≠ ⊤ := by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, -, f, -, rfl⟩
  exacts [bot_ne_top, pt_ne_top _ _]

/-- The members of the code grid lie below `ω ^ 2`. -/
theorem lt_omega0_sq_of_mem_codeGrid {B : ℕ} (hx : x ∈ codeGrid k B) :
    x < ((ω ^ 2 : Ordinal.{u}) : Label.{u}) := by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, -, f, -, rfl⟩
  exacts [lt_omega0_sq_iff.mpr (.inl rfl), lt_omega0_sq_iff.mpr (.inr ⟨b, f, rfl⟩)]

/-- The members of the code grid with block bound `B` are at most the grid point `ω * B + k`. -/
theorem le_gridPoint_of_mem_codeGrid {B : ℕ} (hx : x ∈ codeGrid k B) : x ≤ gridPoint k B := by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, hb, f, hf, rfl⟩
  · exact bot_le
  · rw [gridPoint_eq_pt]
    rcases hb.lt_or_eq with hb | rfl
    · exact (pt_lt_pt_of_lt (by exact_mod_cast hb) _ _).le
    · exact pt_le_pt_iff.mpr (.inr ⟨rfl, hf⟩)

/-- **The orbit map takes values in the code grid** whose bound is at least twice the number of
cells. -/
theorem orbitMap_mem_codeGrid {B : ℕ} (hB : 2 * Fintype.card ι ≤ B) (x : Label.{u}) :
    orbitMap k w x ∈ codeGrid k B := by
  by_cases hx0 : x = ⊥
  · rw [hx0, orbitMap_bot]
    exact mem_insert_self _ _
  obtain ⟨n, hn, he, -⟩ := orbitMap_eq_pt (w := w) hx0
  have := codeBlock_le k w x
  have := keyRank_le_card k w x
  exact mem_codeGrid.mpr (.inr ⟨_, by omega, n, hn, he⟩)

/-- **Capped agreements pass to agreement heights at short caps.**  Let two labellings with values
in the code grid of bound `B` agree capped at a cap `h` self-visible and short at `k`.  Then, for
every third labelling, their agreement heights with it in the grid of bound `B` agree capped at
`h`: either `h` is a member of the grid, at which the two labellings agree, or `h` lies above every
value and the two labellings are equal. -/
theorem min_agreementHeight_eq_of_isShort {B : ℕ} {v v' : ι → Label.{u}}
    (hh : IsSelfVisible k h) (hs : IsShort k h)
    (hval : ∀ d, v d ∈ codeGrid k B ∧ v' d ∈ codeGrid k B)
    (hag : ∀ d, min (v d) h = min (v' d) h) (c : ι → Label.{u}) :
    min (agreementHeight (grid k B) v c) h = min (agreementHeight (grid k B) v' c) h := by
  have hG : ⊥ ∈ grid.{u} k B := bot_mem_grid k B
  have key : v = v' ∨ h ≤ agreementHeight (grid k B) v v' := by
    rcases eq_bot_or_eq_top_or_eq_pt h with rfl | rfl | ⟨c', n, rfl⟩
    · exact .inr bot_le
    · exact .inl (funext fun d ↦ by simpa using hag d)
    obtain rfl : k = n := le_antisymm (isSelfVisible_pt.mp hh) (isShort_pt.mp hs)
    by_cases hc : c' ≤ (B : Ordinal.{u})
    · obtain ⟨c'', rfl⟩ : ∃ c'' : ℕ, c' = c'' :=
        Ordinal.lt_omega0.mp (hc.trans_lt (Ordinal.natCast_lt_omega0 _))
      exact .inr (le_agreementHeight (gridPoint_mem_grid (by exact_mod_cast hc)) hag)
    · -- Above the code grid the two labellings are equal.
      refine .inl (funext fun d ↦ ?_)
      have hlt (y : Label.{u}) (hy : y ∈ codeGrid k B) : y < pt c' k :=
        (le_gridPoint_of_mem_codeGrid hy).trans_lt (pt_lt_pt_of_lt (not_le.mp hc) _ _)
      have h' := hag d
      rwa [min_eq_left (hlt _ (hval d).1).le, min_eq_left (hlt _ (hval d).2).le] at h'
  rcases key with rfl | hle
  · rfl
  calc min (agreementHeight (grid k B) v c) h
      = min (min (agreementHeight (grid k B) v c) (agreementHeight (grid k B) v v')) h := by
        rw [min_assoc, min_eq_right hle]
    _ = min (min (agreementHeight (grid k B) v' c) (agreementHeight (grid k B) v v')) h := by
        rw [agreementHeight_tri hG]
    _ = min (agreementHeight (grid k B) v' c) h := by rw [min_assoc, min_eq_right hle]

/-! ### The orbit decoder -/

open Classical in
/-- The **reading of the cell `d`** of a labelling `w` at grade `k`: bottom at the labels whose key
lies below the key of the orbit code of `d`; on the strip of that key, the block move back to the
block of `w d` when the key of `w d` is an orbit key; and the key of `w d` otherwise. -/
noncomputable def cellReading (k : ℕ) (w : ι → Label.{u}) (d : ι) (x : Label.{u}) : Label.{u} :=
  if visibilityReplace k k x < visibilityReplace k k (orbitCode k w d) then ⊥
  else if visibilityReplace k k x = visibilityReplace k k (orbitCode k w d) ∧
      IsOrbitKey k w (w d) then moveToBlock (w d) x
  else visibilityReplace k k (w d)

/-- The **orbit decoder** of a labelling `w` at grade `k` and cap `h`: a label `x` goes to the
larger of `min x h` and the readings at `x` of the cells whose orbit code has key at least `h`. -/
noncomputable def orbitDecoder (k : ℕ) (w : ι → Label.{u}) (h x : Label.{u}) : Label.{u} :=
  max (min x h)
    (({d | h ≤ visibilityReplace k k (orbitCode k w d)} : Finset ι).sup
      fun d ↦ cellReading k w d x)

/-- A label of the strip of a grid point is a point of its block with finite part at most `k`. -/
private theorem eq_pt_of_visibilityReplace_eq {c : Ordinal.{u}}
    (hx : visibilityReplace k k x = pt c k) : ∃ n ≤ k, x = pt c n := by
  rcases eq_bot_or_eq_top_or_eq_pt x with rfl | rfl | ⟨b, n, rfl⟩
  · exact absurd hx.symm (by rw [visibilityReplace_bot]; exact pt_ne_bot _ _)
  · exact absurd hx.symm (by rw [visibilityReplace_top]; exact pt_ne_top _ _)
  · rw [visibilityReplace_self_pt] at hx
    obtain ⟨rfl, hn⟩ := pt_inj hx
    exact ⟨n, by omega, rfl⟩

/-- On the strip of the code of a cell whose value has an orbit key, the block move back stays
at most the key of the value. -/
private theorem moveToBlock_le_visibilityReplace {d : ι} (hd : IsOrbitKey k w (w d))
    (hx : visibilityReplace k k x = visibilityReplace k k (orbitCode k w d)) :
    moveToBlock (w d) x ≤ visibilityReplace k k (w d) := by
  obtain ⟨b, n₀, -, hwd, hvd⟩ := hd.eq_pt
  rw [visibilityReplace_orbitCode_eq, ite_eq_right hd.isKey.ne_bot, gridPoint_eq_pt] at hx
  obtain ⟨n, hn, rfl⟩ := eq_pt_of_visibilityReplace_eq hx
  rw [moveToBlock_pt, hvd, hwd, blockIndex_pt]
  exact pt_le_pt_iff.mpr (.inr ⟨rfl, hn⟩)

/-- The reading of a cell is monotone. -/
theorem monotone_cellReading (k : ℕ) (w : ι → Label.{u}) (d : ι) :
    Monotone (cellReading k w d) := by
  intro x y hxy
  have hv := monotone_visibilityReplace (k := k) le_rfl hxy
  by_cases hx1 : visibilityReplace k k x < visibilityReplace k k (orbitCode k w d)
  · rw [cellReading, ite_eq_left hx1]
    exact bot_le
  have hy1 : ¬ visibilityReplace k k y < visibilityReplace k k (orbitCode k w d) :=
    fun h ↦ hx1 (hv.trans_lt h)
  by_cases hx2 : visibilityReplace k k x = visibilityReplace k k (orbitCode k w d) ∧
      IsOrbitKey k w (w d)
  · by_cases hy2 : visibilityReplace k k y = visibilityReplace k k (orbitCode k w d) ∧
        IsOrbitKey k w (w d)
    · rw [cellReading, cellReading, ite_eq_right hx1, ite_eq_left hx2, ite_eq_right hy1,
        ite_eq_left hy2]
      exact moveToBlock_le_moveToBlock hxy (hx2.1.trans hy2.1.symm)
    · rw [cellReading, cellReading, ite_eq_right hx1, ite_eq_left hx2, ite_eq_right hy1,
        ite_eq_right hy2]
      exact moveToBlock_le_visibilityReplace hx2.2 hx2.1
  · have hy2 : ¬ (visibilityReplace k k y = visibilityReplace k k (orbitCode k w d) ∧
        IsOrbitKey k w (w d)) := fun h ↦
      hx2 ⟨le_antisymm (hv.trans_eq h.1) (not_lt.mp hx1), h.2⟩
    rw [cellReading, cellReading, ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hy1,
      ite_eq_right hy2]

/-- The reading of a cell commutes with the visibility replacements at the thresholds at most
`k`. -/
theorem cellReading_visibilityReplace {j i : ℕ} (hi : i ≤ j) (hj : j ≤ k) (d : ι)
    (x : Label.{u}) :
    cellReading k w d (visibilityReplace j i x) = visibilityReplace j i (cellReading k w d x) := by
  have hkey : visibilityReplace k k (visibilityReplace j i x) = visibilityReplace k k x :=
    visibilityReplace_self_visibilityReplace_of_le hi hj x
  unfold cellReading
  rw [hkey]
  split_ifs
  · rfl
  · exact moveToBlock_visibilityReplace _ _ _ _
  · exact (((isSelfVisible_visibilityReplace_self k _).mono hj).visibilityReplace_eq i).symm

/-- The reading of a cell fixes bottom. -/
theorem cellReading_bot (d : ι) : cellReading k w d ⊥ = ⊥ := by
  by_cases hd : w d = ⊥
  · have ho : ¬ IsOrbitKey k w (w d) := fun h ↦ h.isKey.ne_bot hd
    rw [cellReading, ite_eq_right (by simp [hd]), ite_eq_right fun h ↦ ho h.2, hd,
      visibilityReplace_bot]
  · rw [cellReading, ite_eq_left]
    rw [visibilityReplace_bot, bot_lt_iff_ne_bot, Ne, visibilityReplace_eq_bot_iff,
      orbitCode_eq_bot_iff]
    exact hd

/-- The orbit decoder fixes bottom. -/
theorem orbitDecoder_bot : orbitDecoder k w h ⊥ = ⊥ := by
  rw [orbitDecoder, min_eq_left bot_le,
    (Finset.sup_eq_bot_iff _ _).mpr fun d _ ↦ cellReading_bot d, max_self]

/-- The orbit decoder sends only bottom to bottom, at a cap other than bottom. -/
theorem eq_bot_of_orbitDecoder_eq_bot (hbot : h ≠ ⊥) (hx : orbitDecoder k w h x = ⊥) :
    x = ⊥ := by
  have := le_bot_iff.mp ((le_max_left _ _).trans hx.le)
  rwa [min_eq_bot, or_iff_left hbot] at this

/-- **The orbit decoder is a witness bounded by grade `k`**, for a cap `h` self-visible at `k`
other than bottom. -/
theorem isWitness_orbitDecoder (hh : IsSelfVisible k h) (hbot : h ≠ ⊥) :
    IsWitness (stepSuppressor.{u} k) (orbitDecoder k w h) where
  antitone := (IsWitness.id_step k).antitone
  isSelfVisible := (IsWitness.id_step k).isSelfVisible
  map_bot := orbitDecoder_bot
  monotone x y hxy := max_le_max (min_le_min_right _ hxy)
    (Finset.sup_mono_fun fun d _ ↦ monotone_cellReading k w d hxy)
  visibilityReplace_comm x j hx i hi := by
    by_cases hj : j ≤ k
    · rw [orbitDecoder, orbitDecoder, visibilityReplace_max hi,
        visibilityReplace_min_of_isSelfVisible hi (hh.mono hj),
        Finset.apply_sup_eq_sup_comp (visibilityReplace j i) (visibilityReplace_max hi)
          (visibilityReplace_bot j i)]
      congr 1
      exact Finset.sup_congr rfl fun d _ ↦ cellReading_visibilityReplace hi hj d x
    · rw [stepSuppressor_of_lt (not_le.mp hj), le_bot_iff] at hx
      rw [eq_bot_of_orbitDecoder_eq_bot hbot hx, visibilityReplace_bot, orbitDecoder_bot,
        visibilityReplace_bot]

/-- The reading of a cell at the orbit code of a cell whose value has the same key is that value.
-/
private theorem cellReading_orbitCode_of_eq {d e : ι} (hd : w d ≠ ⊥) (he : w e ≠ ⊥)
    (heq : visibilityReplace k k (w e) = visibilityReplace k k (w d)) :
    cellReading k w e (orbitCode k w d) = w d := by
  have hc : visibilityReplace k k (orbitCode k w d) = visibilityReplace k k (orbitCode k w e) :=
    le_antisymm ((visibilityReplace_orbitCode_le_iff he hd).mpr heq.ge)
      ((visibilityReplace_orbitCode_le_iff hd he).mpr heq.le)
  rw [cellReading, ite_eq_right (not_lt.mpr hc.ge)]
  by_cases ho : IsOrbitKey k w (w d)
  · have hoe : IsOrbitKey k w (w e) := (isOrbitKey_congr heq).mpr ho
    rw [ite_eq_left ⟨hc, hoe⟩, orbitCode_apply, orbitMap_of_isOrbitKey ho, moveToBlock_moveToBlock,
      moveToBlock_eq_self heq]
  · have hoe : ¬ IsOrbitKey k w (w e) := fun h ↦ ho ((isOrbitKey_congr heq).mp h)
    rw [ite_eq_right fun h ↦ hoe h.2, heq]
    by_contra hnsv
    exact ho (isOrbitKey_of_not_isSelfVisible hnsv)

/-- The reading of a cell at the orbit code of a cell is at most the value there. -/
private theorem cellReading_orbitCode_le (d e : ι) :
    cellReading k w e (orbitCode k w d) ≤ w d := by
  by_cases h1 : visibilityReplace k k (orbitCode k w d) < visibilityReplace k k (orbitCode k w e)
  · rw [cellReading, ite_eq_left h1]
    exact bot_le
  by_cases he : w e = ⊥
  · have ho : ¬ IsOrbitKey k w (w e) := fun h ↦ h.isKey.ne_bot he
    rw [cellReading, ite_eq_right h1, ite_eq_right fun h ↦ ho h.2, he, visibilityReplace_bot]
    exact bot_le
  by_cases hd : w d = ⊥
  · refine absurd ?_ h1
    rw [orbitCode_eq_bot_iff.mpr hd, visibilityReplace_bot, bot_lt_iff_ne_bot, Ne,
      visibilityReplace_eq_bot_iff, orbitCode_eq_bot_iff]
    exact he
  have hkey := (visibilityReplace_orbitCode_le_iff hd he).mp (not_lt.mp h1)
  rcases hkey.lt_or_eq with hlt | heq
  · have h2 : ¬ (visibilityReplace k k (orbitCode k w d) =
        visibilityReplace k k (orbitCode k w e) ∧ IsOrbitKey k w (w e)) := fun h ↦
      (not_le.mpr hlt) ((visibilityReplace_orbitCode_le_iff he hd).mp h.1.le)
    rw [cellReading, ite_eq_right h1, ite_eq_right h2]
    by_contra hc
    exact (not_le.mpr hlt) (visibilityReplace_le_of_le le_rfl
      (isSelfVisible_visibilityReplace_self k _) (not_le.mp hc).le)
  · exact (cellReading_orbitCode_of_eq hd he heq).le

/-- **N4, the literal reading**: when the orbit code of `w` agrees with `w` capped at `h`, the orbit
decoder reads it literally as `w`, the formal top included. -/
theorem orbitDecoder_orbitCode (hag : ∀ d, min (orbitCode k w d) h = min (w d) h) (d : ι) :
    orbitDecoder k w h (orbitCode k w d) = w d := by
  have hsup : (({e | h ≤ visibilityReplace k k (orbitCode k w e)} : Finset ι).sup
      fun e ↦ cellReading k w e (orbitCode k w d)) ≤ w d :=
    Finset.sup_le fun e _ ↦ cellReading_orbitCode_le d e
  rcases le_or_gt h (orbitCode k w d) with hc | hc
  · have hwd : h ≤ w d := le_of_min_eq_of_le (hag d) hc
    by_cases hd : w d = ⊥
    · rw [hd] at hsup
      rw [orbitDecoder, le_bot_iff.mp hsup, max_bot_right, orbitCode_eq_bot_iff.mpr hd, hd]
      exact min_eq_left bot_le
    have hmem : d ∈ ({e | h ≤ visibilityReplace k k (orbitCode k w e)} : Finset ι) :=
      mem_filter.mpr ⟨mem_univ d, hc.trans (le_visibilityReplace (Nat.le_succ k) _)⟩
    have hge : w d ≤ ({e | h ≤ visibilityReplace k k (orbitCode k w e)} : Finset ι).sup
        fun e ↦ cellReading k w e (orbitCode k w d) :=
      (cellReading_orbitCode_of_eq hd hd rfl).symm.le.trans (le_sup (f := fun e ↦
        cellReading k w e (orbitCode k w d)) hmem)
    rw [orbitDecoder, le_antisymm hsup hge, min_eq_right hc]
    exact max_eq_right hwd
  · have hw : w d = orbitCode k w d := eq_of_min_eq_of_lt (hag d) hc
    rw [orbitDecoder, min_eq_left hc.le, max_eq_left (hsup.trans hw.le)]
    exact hw.symm

/-- **The cap is kept**: at a label self-visible at `k` the orbit decoder agrees with the identity
capped at `h`. -/
theorem min_orbitDecoder_eq (hx : IsSelfVisible k x) :
    min (orbitDecoder k w h x) h = min x h := by
  rcases lt_or_ge x h with hxh | hxh
  · have hsup : (({d | h ≤ visibilityReplace k k (orbitCode k w d)} : Finset ι).sup
        fun d ↦ cellReading k w d x) = ⊥ := (Finset.sup_eq_bot_iff _ _).mpr fun d hd ↦ by
      rw [cellReading, ite_eq_left]
      rw [hx]
      exact hxh.trans_le (mem_filter.mp hd).2
    rw [orbitDecoder, hsup, max_bot_right, min_eq_left hxh.le, min_eq_left hxh.le]
  · rw [min_eq_right hxh]
    exact min_eq_right ((min_eq_right hxh).ge.trans (le_max_left _ _))

end VaughtConjecture.Label

namespace VaughtConjecture.CellScheme.Rows

open Label

variable {ι α : Type*} [Fintype ι] {D : CellScheme ι α} {R : D.Rows.{u}} {k : ℕ}

/-- **The orbit code of a labelling lawful below a pair is lawful below it**, when the cells
below the pair have grade at most `k`: the orbit map is a witness bounded by grade `k` that sends
only bottom to bottom. -/
theorem IsLawfulBelow.orbitCode {X : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow X fun d ↦ w d) (hk : ∀ d : D.below X, D.grade d ≤ k) :
    R.IsLawfulBelow X fun d ↦ Label.orbitCode k w d :=
  hw.map_of_apply_eq_bot hk (isWitness_orbitMap k w) fun _ ↦ orbitMap_eq_bot_iff.mp

end VaughtConjecture.CellScheme.Rows

/-! ### The orbit code on one block -/

namespace VaughtConjecture.Label

open Ordinal

variable {ι : Type*} [Fintype ι] {w : ι → Label.{u}} {k : ℕ}

/-- **The orbit code keeps a block reading**: two values `ω · c + i` and `ω · c + n` of `w` with
`i, n < k` are coded as `ω · c' + i` and `ω · c' + n` for one `c'`: they have one key, an orbit
key, so they keep their finite parts and move to one code block. -/
theorem orbitCode_omega0_mul_add {x y : ι} {c : Ordinal.{u}} {i n : ℕ} (hi : i < k) (hn : n < k)
    (hx : w x = ((ω * c + i : Ordinal.{u}) : Label.{u}))
    (hy : w y = ((ω * c + n : Ordinal.{u}) : Label.{u})) :
    ∃ c' : Ordinal.{u}, orbitCode k w x = ((ω * c' + i : Ordinal.{u}) : Label.{u}) ∧
      orbitCode k w y = ((ω * c' + n : Ordinal.{u}) : Label.{u}) := by
  have hc : Order.IsSuccPrelimit (ω * c) :=
    Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)
  have hkey : visibilityReplace k k (w x) = visibilityReplace k k (w y) := by
    rw [hx, hy, visibilityReplace_coe_add_natCast hc hi, visibilityReplace_coe_add_natCast hc hn]
  have hxO : IsOrbitKey k w (w x) :=
    isOrbitKey_of_not_isSelfVisible (by rw [hx]; exact not_isSelfVisible_coe_add_natCast hc hi)
  have hyO : IsOrbitKey k w (w y) := (isOrbitKey_congr hkey).mp hxO
  have hblock : codeBlock k w (w x) = codeBlock k w (w y) := codeBlock_congr hkey
  -- the block move of an ordinal keeps its finite part
  have hmove (j : ℕ) (y' : Label.{u}) :
      moveToBlock y' ((ω * c + j : Ordinal.{u}) : Label.{u}) =
        ((ω * blockIndex y' + j : Ordinal.{u}) : Label.{u}) := by
    -- the block move of an ordinal label is the ordinal formula
    change (((ω * blockIndex y' + (ω * c + j) % ω : Ordinal.{u}) : WithTop Ordinal.{u}) :
      Label.{u}) = _
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 j)]
  refine ⟨blockIndex (gridPoint k (codeBlock k w (w x))), ?_, ?_⟩
  · rw [orbitCode_apply, orbitMap_of_isOrbitKey hxO, hx, hmove]
  · rw [orbitCode_apply, orbitMap_of_isOrbitKey hyO, ← hblock, hy, hmove]
open Finset
open scoped Ordinal
variable {ι : Type*} [Fintype ι] {k : ℕ} {W : ι → Label.{u}} {h x : Label.{u}}

/-- A value that is not an orbit key is coded in an odd block. -/
theorem orbitCode_ne_even_of_not_isOrbitKey {e : ι} (hWe : W e ≠ ⊥)
    (hno : ¬ IsOrbitKey k W (W e)) (r : ℕ) : orbitCode k W e ≠ gridPoint k (2 * r) := by
  intro h
  have hk : IsKey k W (W e) := isKey_apply_iff.mpr hWe
  have h1 := one_le_keyRank hk
  rw [orbitCode_apply, orbitMap_of_not_isOrbitKey hWe hno, codeBlock_of_not_isOrbitKey hk hno]
    at h
  have := gridPoint_le_gridPoint.mp h.le
  have := gridPoint_le_gridPoint.mp h.ge
  omega

end VaughtConjecture.Label

end

-- VaughtConjecture.Extension.UpperDecoderAt
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.OrbitCode

/-!
# The upper decoder: an orbit decoder that reads the gaps between codes upward

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at every arity;
here the label map behind the section operator of each level, with capped agreement at the caps
self-visible and short at a cap grade `K`).

The extension at the cap `⊥` through a canonical field layer at a grade `k` (the layer of one cell
of full scope and grade `k` for each catalogue entry, `Scheme.fieldLayer`;
`Scheme.exists_isLawfulBelow_fieldLayer`) reads the field row of the orbit code of a labelling `w`
by the orbit decoder at the least grid point (`Label.orbitDecoder`).  That decoder reads a label
strictly between the codes of two keys of `w` as the lower key: at an agreement height in such a
gap the decoded label lies below the next value of `w`, however far above it that value is.  Two
labellings that agree capped at a cap `h` self-visible and short at `K > k`, but not short at `k`,
can then decode one agreement height below `h` and the other above it.

**The upper decoder** (`Label.upperDecoderAt k K B w`) is the larger of the orbit decoder and the
*gap value* (`Label.gapValueAt`): at a label `x` other than bottom, the least, over the cells `d`
whose code has key at least the key of `x`, of the largest member of the code grid
`Label.codeGrid K B` self-visible at `K` and at most `w d` (`Label.admissibleBelowAt`), and at most
the grid point `ω * B + K`.  Compiled in this repository (theorem named):

* for `k ≤ K` it is a witness bounded by the grade `k` (`Label.isWitness_upperDecoderAt`), sends
  only bottom to bottom (`Label.eq_bot_of_upperDecoderAt_eq_bot`), and reads the orbit code
  literally (`Label.upperDecoderAt_orbitCode`); it takes values in the code grid
  (`Label.upperDecoderAt_mem_codeGrid`, `Label.upperDecoderAt_mem_codeGrid_of_mem`);
* **capped agreement**, for `k < K`, at every cap `h` self-visible and short at `K`
  (`Label.min_upperDecoderAt_agreementHeight_eq`, and `Label.min_upperDecoderAt_comp_eq` for any
  construction on the orbit codes keeping capped agreement at the caps self-visible and short at
  `k`): with `R` the number of keys of `w` below `h`, the grid point `Γ = ω * (2 R + 1) + k`
  separates the codes of the values below `h` from those of the values at least `h`, so below `Γ`
  the two decoders read the same cells, and at or above `Γ` the gap values are at least `h`;
* **readable labels** (`Label.IsReadableAt K`): a label is readable for `Q` when it is bottom,
  self-visible at `K`, or its key at `K` is an orbit key of `Q` or not a key of `Q`.  The orbit
  decoder at the grade `K` reads a readable label literally below its cap
  (`Label.min_orbitDecoder_eq_of_isReadableAt`), and the upper decoder keeps readability for an
  orbit-canonical `Q` (`Label.isReadableAt_upperDecoderAt`,
  `Label.isReadableAt_upperDecoderAt_of_mem`).

At the cap grade `3` it is the decoder of the tower section (`Seed.towerSection`); at the grade
`g + 2` it is the decoder of the level at the grade `g + 1` (`ProfileTower.Lvl.next`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.Label

open Finset
open Ordinal hiding univ

variable {ι : Type*} [Fintype ι] {k K B : ℕ} {w w' : ι → Label.{u}} {x y h v : Label.{u}}

/-! ### Admissible labels -/

open Classical in
/-- The **admissible label below `v`** at the grade `K`: the largest member of the code grid
`codeGrid K B` that is self-visible at `K` and at most `v` (bottom if there is none). -/
noncomputable def admissibleBelowAt (K B : ℕ) (v : Label.{u}) : Label.{u} :=
  ({y ∈ codeGrid K B | IsSelfVisible K y ∧ y ≤ v} : Finset Label.{u}).sup id

/-- The admissible label below `v` is at most `v`. -/
theorem admissibleBelowAt_le (K B : ℕ) (v : Label.{u}) : admissibleBelowAt K B v ≤ v := by
  classical
  unfold admissibleBelowAt
  exact Finset.sup_le fun y hy ↦ (mem_filter.mp hy).2.2

/-- The admissible label below `v` is self-visible at `K`. -/
theorem isSelfVisible_admissibleBelowAt (K B : ℕ) (v : Label.{u}) :
    IsSelfVisible K (admissibleBelowAt K B v) := by
  classical
  unfold admissibleBelowAt
  exact Finset.sup_induction (isSelfVisible_bot K) (fun a ha b hb ↦ ha.max hb)
    fun y hy ↦ (mem_filter.mp hy).2.1

/-- The admissible label below `v` is a member of the code grid. -/
theorem admissibleBelowAt_mem_codeGrid (K B : ℕ) (v : Label.{u}) :
    admissibleBelowAt K B v ∈ codeGrid K B := by
  classical
  unfold admissibleBelowAt
  refine Finset.sup_induction (p := fun z ↦ z ∈ codeGrid K B) (mem_insert_self _ _)
    (fun a ha b hb ↦ ?_) fun y hy ↦ (mem_filter.mp hy).1
  rcases le_total a b with hab | hab
  · rwa [show a ⊔ b = b from max_eq_right hab]
  · rwa [show a ⊔ b = a from max_eq_left hab]

/-- A member of the code grid self-visible at `K` and at most `v` is at most the admissible label
below `v`. -/
theorem le_admissibleBelowAt (hy : y ∈ codeGrid K B) (hv : IsSelfVisible K y) (hyv : y ≤ v) :
    y ≤ admissibleBelowAt K B v := by
  classical
  unfold admissibleBelowAt
  exact le_sup (f := id) (mem_filter.mpr ⟨hy, hv, hyv⟩)

/-! ### The gap value and the upper decoder -/

open Classical in
/-- The **gap value** of `w` at `x`: bottom at bottom; otherwise the least admissible label below
the values of `w` at the cells whose orbit code has key at least the key of `x`, at most
`ω * B + K`. -/
noncomputable def gapValueAt (k K B : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Label.{u} :=
  if x = ⊥ then ⊥ else min (gridPoint K B)
    (({d | visibilityReplace k k x ≤ visibilityReplace k k (orbitCode k w d)} : Finset ι).inf
      fun d ↦ admissibleBelowAt K B (w d))

/-- The **upper decoder** of `w` at grade `k` with block bound `B`: the larger of the orbit
decoder at the least grid point and the gap value. -/
noncomputable def upperDecoderAt (k K B : ℕ) (w : ι → Label.{u}) (x : Label.{u}) : Label.{u} :=
  max (orbitDecoder k w (gridPoint k 0) x) (gapValueAt k K B w x)

/-- The gap value at bottom. -/
@[simp] theorem gapValueAt_bot : gapValueAt k K B w ⊥ = ⊥ := by
  unfold gapValueAt
  exact ite_eq_left rfl

/-- The gap value off bottom. -/
theorem gapValueAt_of_ne_bot (hx : x ≠ ⊥) : gapValueAt k K B w x = min (gridPoint K B)
    (({d | visibilityReplace k k x ≤ visibilityReplace k k (orbitCode k w d)} : Finset ι).inf
      fun d ↦ admissibleBelowAt K B (w d)) := by
  unfold gapValueAt
  exact ite_eq_right hx

/-- The gap value is self-visible at `k`, for `k ≤ K`. -/
theorem isSelfVisible_gapValueAt (hk : k ≤ K) (x : Label.{u}) :
    IsSelfVisible k (gapValueAt k K B w x) := by
  by_cases hx : x = ⊥
  · rw [hx, gapValueAt_bot]
    exact isSelfVisible_bot k
  rw [gapValueAt_of_ne_bot hx]
  exact ((isSelfVisible_gridPoint K B).mono hk).min (Finset.inf_induction (isSelfVisible_top k)
    (fun a ha b hb ↦ ha.min hb) fun d _ ↦ (isSelfVisible_admissibleBelowAt K B (w d)).mono hk)

/-- The gap value is at most `ω * B + K`. -/
theorem gapValueAt_le_gridPoint (x : Label.{u}) : gapValueAt k K B w x ≤ gridPoint K B := by
  by_cases hx : x = ⊥
  · rw [hx, gapValueAt_bot]
    exact bot_le
  rw [gapValueAt_of_ne_bot hx]
  exact min_le_left _ _

/-- The gap value depends on the key of the label only. -/
theorem gapValueAt_visibilityReplace {j i : ℕ} (hi : i ≤ j) (hj : j ≤ k) (x : Label.{u}) :
    gapValueAt k K B w (visibilityReplace j i x) = gapValueAt k K B w x := by
  by_cases hx : x = ⊥
  · rw [hx, visibilityReplace_bot]
  have hx' : visibilityReplace j i x ≠ ⊥ := by rwa [Ne, visibilityReplace_eq_bot_iff]
  rw [gapValueAt_of_ne_bot hx, gapValueAt_of_ne_bot hx',
    visibilityReplace_self_visibilityReplace_of_le hi hj]

/-- The gap value is monotone. -/
theorem monotone_gapValueAt : Monotone (gapValueAt k K B w) := by
  classical
  intro x y hxy
  by_cases hx : x = ⊥
  · rw [hx, gapValueAt_bot]
    exact bot_le
  have hy : y ≠ ⊥ := ne_bot_of_le_ne_bot hx hxy
  rw [gapValueAt_of_ne_bot hx, gapValueAt_of_ne_bot hy]
  refine min_le_min_left _ (Finset.inf_mono fun d hd ↦ ?_)
  rw [mem_filter] at hd ⊢
  exact ⟨mem_univ d, (monotone_visibilityReplace le_rfl hxy).trans hd.2⟩

/-- At the code of a cell, the gap value is at most the value there. -/
theorem gapValueAt_orbitCode_le (d : ι) : gapValueAt k K B w (orbitCode k w d) ≤ w d := by
  classical
  by_cases hd : w d = ⊥
  · rw [orbitCode_eq_bot_iff.mpr hd, gapValueAt_bot]
    exact bot_le
  rw [gapValueAt_of_ne_bot (by rwa [Ne, orbitCode_eq_bot_iff])]
  have hmem : d ∈ ({e | visibilityReplace k k (orbitCode k w d) ≤
      visibilityReplace k k (orbitCode k w e)} : Finset ι) := mem_filter.mpr ⟨mem_univ d, le_rfl⟩
  exact (min_le_right _ _).trans ((Finset.inf_le hmem).trans (admissibleBelowAt_le K B (w d)))

/-- The orbit decoder at the least grid point is a witness bounded by the grade `k`. -/
private theorem isWitness_orbitDecoder_zero :
    IsWitness (stepSuppressor.{u} k) (orbitDecoder k w (gridPoint k 0)) :=
  isWitness_orbitDecoder (isSelfVisible_gridPoint k 0) (gridPoint_ne_bot k 0)

/-- The upper decoder sends only bottom to bottom. -/
theorem eq_bot_of_upperDecoderAt_eq_bot (hx : upperDecoderAt k K B w x = ⊥) : x = ⊥ :=
  eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot k 0)
    (le_bot_iff.mp ((le_max_left _ _).trans hx.le))

/-- The upper decoder fixes bottom. -/
@[simp] theorem upperDecoderAt_bot : upperDecoderAt k K B w ⊥ = ⊥ := by
  rw [upperDecoderAt, orbitDecoder_bot, gapValueAt_bot, max_self]

/-- **The upper decoder is a witness bounded by the grade `k`**, for `k ≤ K`. -/
theorem isWitness_upperDecoderAt (hk : k ≤ K) :
    IsWitness (stepSuppressor.{u} k) (upperDecoderAt k K B w) where
  antitone := (IsWitness.id_step k).antitone
  isSelfVisible := (IsWitness.id_step k).isSelfVisible
  map_bot := upperDecoderAt_bot
  monotone _ _ hxy :=
    max_le_max (isWitness_orbitDecoder_zero.monotone hxy) (monotone_gapValueAt hxy)
  visibilityReplace_comm x j hx i hi := by
    by_cases hj : j ≤ k
    · rw [upperDecoderAt, upperDecoderAt, visibilityReplace_max hi,
        isWitness_orbitDecoder_zero.visibilityReplace_comm x j
          (by rw [stepSuppressor_of_le hj]; exact le_top) i hi,
        gapValueAt_visibilityReplace hi hj,
        ((isSelfVisible_gapValueAt hk x).mono hj).visibilityReplace_eq]
    · rw [stepSuppressor_of_lt (not_le.mp hj), le_bot_iff] at hx
      rw [eq_bot_of_upperDecoderAt_eq_bot hx, visibilityReplace_bot, upperDecoderAt_bot,
        visibilityReplace_bot]

/-- **The upper decoder reads the orbit code literally.** -/
theorem upperDecoderAt_orbitCode (d : ι) : upperDecoderAt k K B w (orbitCode k w d) = w d := by
  rw [upperDecoderAt, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e)]
  exact max_eq_left (gapValueAt_orbitCode_le d)

/-! ### Values in the code grid -/

/-- The larger of two members of a finite set of labels is a member. -/
private theorem max_mem {S : Finset Label.{u}} (hx : x ∈ S) (hy : y ∈ S) : max x y ∈ S := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- A block point with finite part at most `K` and block at most `B` is in the code grid. -/
private theorem block_mem_codeGrid {b f : ℕ} (hb : b ≤ B) (hf : f ≤ K) :
    ((ω * (b : Ordinal.{u}) + (f : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) ∈ codeGrid K B :=
  mem_codeGrid.mpr (.inr ⟨b, hb, f, hf, rfl⟩)

omit [Fintype ι] in
/-- A least admissible label over a set of cells is the formal top or in the code grid. -/
private theorem inf_admissibleBelowAt_cases (w : ι → Label.{u}) (S : Finset ι) :
    S.inf (fun d ↦ admissibleBelowAt K B (w d)) = ⊤ ∨
      S.inf (fun d ↦ admissibleBelowAt K B (w d)) ∈ codeGrid K B := by
  refine Finset.inf_induction (p := fun z ↦ z = ⊤ ∨ z ∈ codeGrid K B) (.inl rfl)
    (fun a ha b hb ↦ ?_) fun d _ ↦ .inr (admissibleBelowAt_mem_codeGrid K B (w d))
  rcases ha with rfl | ha
  · rw [show (⊤ : Label.{u}) ⊓ b = b from top_inf_eq b]; exact hb
  rcases hb with rfl | hb
  · rw [show a ⊓ (⊤ : Label.{u}) = a from inf_top_eq a]; exact .inr ha
  rcases le_total a b with h | h
  · rw [show a ⊓ b = a from min_eq_left h]; exact .inr ha
  · rw [show a ⊓ b = b from min_eq_right h]; exact .inr hb

/-- **On the grid of grade `k`, the upper decoder takes values in the code grid** when `w` does,
for `k ≤ K`. -/
theorem upperDecoderAt_mem_codeGrid (hk : k ≤ K) (hw : ∀ d, w d ∈ codeGrid K B) {B' : ℕ}
    (hx : x ∈ grid k B') : upperDecoderAt k K B w x ∈ codeGrid K B := by
  have hbot : (⊥ : Label.{u}) ∈ codeGrid K B := mem_insert_self _ _
  refine max_mem (max_mem ?_ ?_) ?_
  · -- The capped label: bottom or the least grid point.
    rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
    · rwa [min_eq_left bot_le]
    · rw [min_eq_right (gridPoint_le_gridPoint.mpr (Nat.zero_le b))]
      exact block_mem_codeGrid (Nat.zero_le B) hk
  · refine Finset.sup_induction (p := fun z ↦ z ∈ codeGrid K B) hbot
      (fun a ha b hb ↦ max_mem ha hb) fun d _ ↦ ?_
    unfold cellReading
    split_ifs with h1 h2
    · exact hbot
    · rcases mem_codeGrid.mp (hw d) with h0 | ⟨b, hb, f, -, he⟩
      · exact absurd h0 h2.2.isKey.ne_bot
      rcases mem_grid.mp hx with rfl | ⟨b', -, rfl⟩
      · rw [moveToBlock_bot]; exact hbot
      · rw [he, gridPoint, moveToBlock_omega0_mul_add]
        exact block_mem_codeGrid hb hk
    · rcases mem_codeGrid.mp (hw d) with h0 | ⟨b, hb, f, hf, he⟩
      · rw [h0, visibilityReplace_bot]; exact hbot
      · rw [he, visibilityReplace_block]
        exact block_mem_codeGrid hb (by split_ifs <;> omega)
  · by_cases hx0 : x = ⊥
    · rw [hx0, gapValueAt_bot]; exact hbot
    rw [gapValueAt_of_ne_bot hx0]
    have hT : gridPoint.{u} K B ∈ codeGrid K B := block_mem_codeGrid le_rfl le_rfl
    rcases inf_admissibleBelowAt_cases (K := K) (B := B) w (({d | visibilityReplace k k x ≤
      visibilityReplace k k (orbitCode k w d)} : Finset ι)) with htop | hmem
    · rw [htop, min_eq_left le_top]; exact hT
    · rcases le_total (gridPoint.{u} K B) _ with h | h
      · rw [min_eq_left h]; exact hT
      · rw [min_eq_right h]; exact hmem

/-! ### Keys below a cap self-visible and short at `K` -/

/-- A label self-visible and short at `K`, other than bottom and the formal top, is
`ω * γ + K`. -/
private theorem exists_eq_block_of_isShort (hh : IsSelfVisible K h) (hs : IsShort K h) (h0 : h ≠ ⊥)
    (ht : h ≠ ⊤) : ∃ γ : Ordinal.{u}, h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) :
      Label.{u}) := by
  obtain ⟨q, n, rfl⟩ := exists_block h0 ht
  have h1 := isSelfVisible_block.mp hh
  rw [isShort_coe, mul_add_mod_self, mod_eq_of_lt (natCast_lt_omega0 n)] at hs
  have h2 : n ≤ K := by exact_mod_cast hs
  exact ⟨q, by rw [show n = K by omega]⟩

/-- Block points compare strictly, lexicographically. -/
private theorem block_lt_block_iff {q γ : Ordinal.{u}} {n m : ℕ} :
    ((ω * q + n : Ordinal.{u}) : Label.{u}) < ((ω * γ + m : Ordinal.{u}) : Label.{u}) ↔
      q < γ ∨ q = γ ∧ n < m := by
  rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe, lt_iff_not_ge, omega0_mul_add_natCast_le_iff]
  rcases lt_trichotomy q γ with hlt | rfl | hgt
  · exact ⟨fun _ ↦ .inl hlt, fun _ ↦ by
      rintro (h | ⟨h, -⟩)
      exacts [lt_asymm hlt h, hlt.ne h.symm]⟩
  · exact ⟨fun h ↦ .inr ⟨rfl, by
      by_contra hc
      exact h (.inr ⟨rfl, by omega⟩)⟩, by
      rintro (h | ⟨-, h⟩) (h' | ⟨-, h'⟩)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h'
      · omega⟩
  · exact ⟨fun h ↦ absurd (.inl hgt) h, by
      rintro (h | ⟨h, -⟩)
      exacts [absurd (lt_asymm hgt) (not_not.mpr h), absurd h hgt.ne']⟩

/-- **Below a cap `ω * γ + K`, keys at a grade `k < K` stay below the cap.** -/
private theorem visibilityReplace_lt (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) (hy : y < h) :
    visibilityReplace k k y < h := by
  by_cases hy0 : y = ⊥
  · rw [hy0, visibilityReplace_bot]; exact hy0 ▸ hy
  have hyt : y ≠ ⊤ := ne_top_of_lt hy
  obtain ⟨q, n, rfl⟩ := exists_block hy0 hyt
  rw [hγ] at hy ⊢
  rw [visibilityReplace_block]
  rcases block_lt_block_iff.mp hy with h | ⟨rfl, h⟩
  · exact block_lt_block_iff.mpr (.inl h)
  · exact block_lt_block_iff.mpr (.inr ⟨rfl, by split_ifs <;> omega⟩)

open Classical in
/-- The **keys of `w` below `h`** at grade `k`. -/
private noncomputable def keysBelow (k : ℕ) (w : ι → Label.{u}) (h : Label.{u}) :
    Finset Label.{u} :=
  {y ∈ univ.image fun e ↦ visibilityReplace k k (w e) | y ≠ ⊥ ∧ y < h}

/-- There are at most as many keys below `h` as cells. -/
private theorem card_keysBelow_le (k : ℕ) (w : ι → Label.{u}) (h : Label.{u}) :
    #(keysBelow k w h) ≤ Fintype.card ι := by
  unfold keysBelow
  exact (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)

/-- Labellings that agree capped at `h` have the same keys below `h`. -/
private theorem keysBelow_congr (hag : ∀ d, min (w d) h = min (w' d) h) :
    keysBelow k w h = keysBelow k w' h := by
  classical
  have key {v v' : ι → Label.{u}} (hvv : ∀ d, min (v d) h = min (v' d) h) {y : Label.{u}}
      (hy : y ∈ keysBelow k v h) : y ∈ keysBelow k v' h := by
    unfold keysBelow at hy ⊢
    obtain ⟨hyi, hy0, hyh⟩ := mem_filter.mp hy
    obtain ⟨e, -, rfl⟩ := mem_image.mp hyi
    have hve : v e < h := (le_visibilityReplace (Nat.le_succ k) _).trans_lt hyh
    refine mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_univ e, ?_⟩, hy0, hyh⟩
    rw [eq_of_min_eq_of_lt (hvv e) hve]
  ext y
  exact ⟨key hag, key fun d ↦ (hag d).symm⟩

/-- A value below a cap `ω * γ + K` has key rank at most the number of keys below the cap. -/
private theorem keyRank_le_card_keysBelow (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) {d : ι}
    (hd : w d < h) : keyRank k w (w d) ≤ #(keysBelow k w h) := by
  classical
  unfold keyRank valueRank keysBelow
  refine card_le_card fun y hy ↦ ?_
  obtain ⟨hyi, hy0, hyle⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyi, hy0, hyle.trans_lt (visibilityReplace_lt hk hγ hd)⟩

/-- A value at least `h` has key rank above the number of keys below `h`. -/
private theorem card_lt_keyRank (h0 : h ≠ ⊥) {d : ι} (hd : h ≤ w d) :
    #(keysBelow k w h) + 1 ≤ keyRank k w (w d) := by
  classical
  have hxh : h ≤ visibilityReplace k k (w d) := hd.trans (le_visibilityReplace (Nat.le_succ k) _)
  have hnot : visibilityReplace k k (w d) ∉ keysBelow k w h := by
    unfold keysBelow
    exact fun hm ↦ not_lt.mpr hxh (mem_filter.mp hm).2.2
  have hsub : insert (visibilityReplace k k (w d)) (keysBelow k w h) ⊆
      {y ∈ univ.image fun e ↦ visibilityReplace k k (w e) |
        y ≠ ⊥ ∧ y ≤ visibilityReplace k k (w d)} := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ d),
        ne_bot_of_le_ne_bot h0 hxh, le_rfl⟩
    · unfold keysBelow at hy
      obtain ⟨hyimg, hy0, hylt⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyimg, hy0, (hylt.trans_le hxh).le⟩
  calc #(keysBelow k w h) + 1 = #(insert (visibilityReplace k k (w d)) (keysBelow k w h)) :=
        (card_insert_of_notMem hnot).symm
    _ ≤ keyRank k w (w d) := card_le_card hsub

/-- The least grid point lies below a cap `ω * γ + K`, at a grade `k < K`. -/
private theorem gridPoint_zero_lt (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) :
    gridPoint.{u} k 0 < h := by
  rw [hγ, gridPoint, Nat.cast_zero]
  rcases eq_or_ne γ 0 with rfl | hγ0
  · exact block_lt_block_iff.mpr (.inr ⟨rfl, hk⟩)
  · exact block_lt_block_iff.mpr (.inl (pos_iff_ne_zero.mpr hγ0))

/-- **The code blocks of the values at least `h` are at least `2 R + 1`**, `R` the number of keys
below `h`. -/
private theorem le_codeBlock_of_le (h0 : h ≠ ⊥) (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) {d : ι}
    (hd : h ≤ w d) : 2 * #(keysBelow k w h) + 1 ≤ codeBlock k w (w d) ∧
      ¬ (IsOrbitKey k w (w d) ∧ visibilityReplace k k (w d) = gridPoint k 0) := by
  have hn : ¬ (IsOrbitKey k w (w d) ∧ visibilityReplace k k (w d) = gridPoint k 0) := by
    rintro ⟨-, he⟩
    have := hd.trans ((le_visibilityReplace (Nat.le_succ k) _).trans_eq he)
    exact absurd (gridPoint_zero_lt hk hγ) (not_lt.mpr this)
  have h1 := le_codeBlock hn
  have h2 := card_lt_keyRank (k := k) h0 hd
  exact ⟨by omega, hn⟩

/-- (F1) The codes of the values below `h` have keys below `ω * (2 R + 1) + k`. -/
private theorem visibilityReplace_orbitCode_lt (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) {d : ι}
    (hd : w d < h) :
    visibilityReplace k k (orbitCode k w d) < gridPoint k (2 * #(keysBelow k w h) + 1) := by
  by_cases hd0 : w d = ⊥
  · rw [orbitCode_eq_bot_iff.mpr hd0, visibilityReplace_bot]
    exact bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot _ _)
  rw [orbitCode_apply, visibilityReplace_orbitMap hd0, gridPoint_lt_gridPoint]
  have := codeBlock_le k w (w d)
  have := keyRank_le_card_keysBelow hk hγ hd
  omega

/-- (F2) The codes of the values at least `h` have keys at least `ω * (2 R + 1) + k`. -/
private theorem le_visibilityReplace_orbitCode (h0 : h ≠ ⊥) (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) {d : ι}
    (hd : h ≤ w d) :
    gridPoint k (2 * #(keysBelow k w h) + 1) ≤ visibilityReplace k k (orbitCode k w d) := by
  rw [orbitCode_apply, visibilityReplace_orbitMap (ne_bot_of_le_ne_bot h0 hd),
    gridPoint_le_gridPoint]
  exact (le_codeBlock_of_le h0 hk hγ hd).1

/-- (F3) The codes of the values at least `h` are at least `ω * (2 R + 1) + k`. -/
private theorem le_orbitCode (h0 : h ≠ ⊥) (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})) {d : ι}
    (hd : h ≤ w d) : gridPoint k (2 * #(keysBelow k w h) + 1) ≤ orbitCode k w d := by
  have hd0 : w d ≠ ⊥ := ne_bot_of_le_ne_bot h0 hd
  obtain ⟨hcb, hn⟩ := le_codeBlock_of_le h0 hk hγ hd
  rcases hcb.lt_or_eq with hlt | heq
  · -- A code block above `2 R + 1`: the code lies in that block.
    have hkey := visibilityReplace_orbitMap (w := w) (k := k) hd0
    have hz0 : orbitMap k w (w d) ≠ ⊥ := by rwa [Ne, orbitMap_eq_bot_iff]
    obtain ⟨q, n, hz⟩ := exists_block hz0 (orbitMap_ne_top _)
    rw [hz, visibilityReplace_block, gridPoint, WithBot.coe_inj, WithTop.coe_inj] at hkey
    have hq : q = (codeBlock k w (w d) : Ordinal.{u}) := by
      have h1 := (omega0_mul_add_natCast_le_iff (a := q)).mp hkey.le
      have h2 := (omega0_mul_add_natCast_le_iff (b := q)).mp hkey.ge
      rcases h1 with h1 | ⟨h1, -⟩
      · rcases h2 with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact absurd (h2 ▸ h1) (lt_irrefl _)
      · exact h1
    rw [orbitCode_apply, hz, hq, gridPoint]
    exact (block_lt_block_iff.mpr (.inl (by exact_mod_cast hlt))).le
  · -- The code block `2 R + 1` is odd: not an orbit key, so the code is the grid point.
    have ho : ¬ IsOrbitKey k w (w d) := fun ho ↦ by
      have := codeBlock_of_isOrbitKey ho fun he ↦ hn ⟨ho, he⟩
      omega
    rw [orbitCode_apply, orbitMap_of_not_isOrbitKey hd0 ho, ← heq]

omit [Fintype ι] in
/-- Below a cap self-visible at `k`, the values with an orbit key are the same. -/
private theorem isOrbitKey_iff_of_lt (hh : IsSelfVisible k h)
    (hag : ∀ d, min (w d) h = min (w' d) h) {d : ι} (hd : w d < h) :
    IsOrbitKey k w (w d) ↔ IsOrbitKey k w' (w d) := by
  have hdh : visibilityReplace k k (w d) ≤ h :=
    (monotone_visibilityReplace le_rfl hd.le).trans_eq hh
  have hlow {v v' : ι → Label.{u}} (hvv : ∀ e, min (v e) h = min (v' e) h) {e : ι}
      (hek : visibilityReplace k k (v e) = visibilityReplace k k (w d))
      (hesv : ¬ IsSelfVisible k (v e)) : v' e = v e :=
    eq_of_min_eq_of_lt (hvv e) (lt_of_le_of_ne
      ((le_visibilityReplace (Nat.le_succ k) _).trans (hek.trans_le hdh)) fun h' ↦ hesv (h' ▸ hh))
  constructor
  · rintro ⟨e, hek, hesv⟩
    exact ⟨e, by rw [hlow hag hek hesv, hek], by rwa [hlow hag hek hesv]⟩
  · rintro ⟨e, hek, hesv⟩
    exact ⟨e, by rw [hlow (fun d ↦ (hag d).symm) hek hesv, hek],
      by rwa [hlow (fun d ↦ (hag d).symm) hek hesv]⟩

/-- Below a cap self-visible at `k`, the readings of a cell with a value below the cap agree. -/
private theorem cellReading_eq_of_lt (hh : IsSelfVisible k h)
    (hag : ∀ d, min (w d) h = min (w' d) h) {d : ι} (hd : w d < h) (x : Label.{u}) :
    cellReading k w d x = cellReading k w' d x := by
  have hwd : w' d = w d := eq_of_min_eq_of_lt (hag d) hd
  unfold cellReading
  rw [orbitCode_eq_of_min_eq hh hag hd, propext (isOrbitKey_iff_of_lt hh hag hd), hwd]

/-- **The orbit decoders agree below the separating grid point.** -/
private theorem orbitDecoder_le_of_lt (h0 : h ≠ ⊥) (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u}))
    (hag : ∀ d, min (w d) h = min (w' d) h)
    (hx : visibilityReplace k k x < gridPoint k (2 * #(keysBelow k w h) + 1)) :
    orbitDecoder k w (gridPoint k 0) x ≤ orbitDecoder k w' (gridPoint k 0) x := by
  classical
  have hh : IsSelfVisible k h := by
    rw [hγ]; exact isSelfVisible_block.mpr (by omega)
  unfold orbitDecoder
  refine max_le_max le_rfl (Finset.sup_le fun d hd ↦ ?_)
  rcases lt_or_ge (w d) h with hdh | hdh
  · rw [cellReading_eq_of_lt hh hag hdh x]
    refine le_sup (f := fun e ↦ cellReading k w' e x) (mem_filter.mpr ⟨mem_univ d, ?_⟩)
    rw [← orbitCode_eq_of_min_eq hh hag hdh]
    exact (mem_filter.mp hd).2
  · have hlt : visibilityReplace k k x < visibilityReplace k k (orbitCode k w d) :=
      hx.trans_le (le_visibilityReplace_orbitCode h0 hk hγ hdh)
    unfold cellReading
    rw [ite_eq_left hlt]
    exact bot_le

/-- **The gap values agree capped at `h`**, when `h` is a member of the code grid self-visible at
`K` and at `k`. -/
private theorem min_gapValueAt_le (hhB : h ∈ codeGrid K B) (hh3 : IsSelfVisible K h)
    (hhk : IsSelfVisible k h) (hag : ∀ d, min (w d) h = min (w' d) h) (x : Label.{u}) :
    min (gapValueAt k K B w x) h ≤ min (gapValueAt k K B w' x) h := by
  classical
  by_cases hx0 : x = ⊥
  · rw [hx0, gapValueAt_bot, gapValueAt_bot]
  rw [gapValueAt_of_ne_bot hx0, gapValueAt_of_ne_bot hx0]
  refine le_min (le_min ((min_le_left _ _).trans (min_le_left _ _)) (Finset.le_inf fun d hd ↦ ?_))
    (min_le_right _ _)
  rcases lt_or_ge (w d) h with hdh | hdh
  · have hmem : d ∈ ({e | visibilityReplace k k x ≤ visibilityReplace k k (orbitCode k w e)} :
        Finset ι) := by
      refine mem_filter.mpr ⟨mem_univ d, ?_⟩
      rw [orbitCode_eq_of_min_eq (hhk) hag hdh]
      exact (mem_filter.mp hd).2
    rw [eq_of_min_eq_of_lt (hag d) hdh]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (Finset.inf_le hmem))
  · exact (min_le_right _ _).trans
      (le_admissibleBelowAt hhB hh3 (le_of_min_eq_of_le (hag d) hdh))

/-- At or above the separating grid point the gap value is at least `h`. -/
private theorem le_gapValueAt (hk : k < K) {γ : Ordinal.{u}}
    (hγ : h = ((ω * γ + ((K : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u}))
    (hhB : h ∈ codeGrid K B) (hhT : h ≤ gridPoint K B)
    (hx : gridPoint k (2 * #(keysBelow k w h) + 1) ≤ visibilityReplace k k x) :
    h ≤ gapValueAt k K B w x := by
  classical
  have hx0 : x ≠ ⊥ := fun h' ↦ by
    rw [h', visibilityReplace_bot, le_bot_iff] at hx
    exact gridPoint_ne_bot _ _ hx
  rw [gapValueAt_of_ne_bot hx0]
  refine le_min hhT (Finset.le_inf fun d hd ↦ ?_)
  rcases lt_or_ge (w d) h with hdh | hdh
  · exact absurd ((mem_filter.mp hd).2.trans_lt ((visibilityReplace_orbitCode_lt hk hγ hdh)))
      (not_lt.mpr hx)
  · exact le_admissibleBelowAt hhB (by rw [hγ]; exact isSelfVisible_block.mpr le_rfl) hdh

/-- **Capped agreement of the decoded agreement heights.**  For a grade `k < K`, let `w` have
values at most `ω * B + K`, and let `w'` agree with `w` capped at a cap `h` self-visible and short
at `K`.  Then, for every labelling `e`, the upper decoders of `w` and `w'` at the agreement
heights of their orbit codes with `e`, in the grid of grade `k` with a block bound at least
`2 N + 1` for `N` cells, agree capped at `h`. -/
theorem min_upperDecoderAt_agreementHeight_eq (hk : k < K) {B' : ℕ}
    (hB' : 2 * Fintype.card ι + 1 ≤ B') (hh : IsSelfVisible K h) (hs : IsShort K h)
    (hw : ∀ d, w d ≤ gridPoint K B) (hag : ∀ d, min (w d) h = min (w' d) h) (e : ι → Label.{u}) :
    min (upperDecoderAt k K B w (agreementHeight (grid k B') (orbitCode k w) e)) h =
      min (upperDecoderAt k K B w' (agreementHeight (grid k B') (orbitCode k w') e)) h := by
  classical
  by_cases h0 : h = ⊥
  · rw [h0, min_bot_right, min_bot_right]
  by_cases hT : h ≤ gridPoint K B
  swap
  · -- Above every value the two labellings are equal.
    have : w' = w := funext fun d ↦ eq_of_min_eq_of_lt (hag d) ((hw d).trans_lt (not_le.mp hT))
    rw [this]
  have htop : h ≠ ⊤ := ne_top_of_le_ne_top (gridPoint_ne_top K B) hT
  obtain ⟨γ, hγ⟩ := exists_eq_block_of_isShort hh hs h0 htop
  have hhk : IsSelfVisible k h := by
    rw [hγ]; exact isSelfVisible_block.mpr (by omega)
  have hhB : h ∈ codeGrid K B := by
    have hle := hT
    rw [hγ, gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe,
      omega0_mul_add_natCast_le_iff] at hle
    have hγB : γ ≤ (B : Ordinal.{u}) := by
      rcases hle with hle | ⟨hle, -⟩
      exacts [hle.le, hle.le]
    obtain ⟨g, rfl⟩ : ∃ g : ℕ, γ = g :=
      Ordinal.lt_omega0.mp (hγB.trans_lt (Ordinal.natCast_lt_omega0 _))
    rw [hγ]
    exact mem_codeGrid.mpr (.inr ⟨g, by exact_mod_cast hγB, K, le_rfl, rfl⟩)
  have hag' : ∀ d, min (w' d) h = min (w d) h := fun d ↦ (hag d).symm
  have hL : keysBelow k w' h = keysBelow k w h := (keysBelow_congr hag).symm
  set Γ : Label.{u} := gridPoint k (2 * #(keysBelow k w h) + 1) with hΓ
  have hΓg : Γ ∈ grid k B' :=
    gridPoint_mem_grid (by have := card_keysBelow_le k w h; omega)
  -- The two orbit codes agree capped at `Γ`.
  have hcc (d : ι) : min (orbitCode k w d) Γ = min (orbitCode k w' d) Γ := by
    rcases lt_or_ge (w d) h with hdh | hdh
    · rw [orbitCode_eq_of_min_eq hhk hag hdh]
    · have h1 := le_orbitCode (k := k) h0 hk hγ hdh
      have h2 := le_orbitCode (k := k) h0 hk hγ (le_of_min_eq_of_le (hag d) hdh)
      rw [hL] at h2
      rw [min_eq_right h1, min_eq_right h2]
  set κ := agreementHeight (grid k B') (orbitCode k w) e with hκ
  set κ' := agreementHeight (grid k B') (orbitCode k w') e with hκ'
  have hG : (⊥ : Label.{u}) ∈ grid k B' := bot_mem_grid k B'
  have hle : Γ ≤ agreementHeight (grid k B') (orbitCode k w) (orbitCode k w') :=
    le_agreementHeight hΓg hcc
  have hκκ : min κ Γ = min κ' Γ := by
    set A := agreementHeight (grid k B') (orbitCode k w) (orbitCode k w') with hA
    calc min κ Γ = min (min κ A) Γ := by rw [min_assoc, min_eq_right hle]
      _ = min (min κ' A) Γ := by rw [hκ, hκ', hA, agreementHeight_tri hG]
      _ = min κ' Γ := by rw [min_assoc, min_eq_right hle]
  have hsv (z : Label.{u}) (hz : z ∈ grid k B') : visibilityReplace k k z = z :=
    isSelfVisible_of_mem_grid hz
  have hκg : κ ∈ grid k B' := (agreementHeight_spec hG _ _).1
  have hκg' : κ' ∈ grid k B' := (agreementHeight_spec hG _ _).1
  rcases lt_or_ge κ Γ with hlt | hge
  · -- Below `Γ`: one agreement height, read alike.
    have hκeq : κ' = κ := by
      rw [min_eq_left hlt.le] at hκκ
      rcases lt_or_ge κ' Γ with hlt' | hge'
      · rw [min_eq_left hlt'.le] at hκκ; exact hκκ.symm
      · rw [min_eq_right hge'] at hκκ; exact absurd hκκ hlt.ne
    rw [hκeq, upperDecoderAt, upperDecoderAt, min_max_distrib_right, min_max_distrib_right]
    have hx : visibilityReplace k k κ < Γ := by rw [hsv κ hκg]; exact hlt
    have hx' : visibilityReplace k k κ < gridPoint k (2 * #(keysBelow k w' h) + 1) := by
      rw [hL]; exact hx
    congr 1
    · rw [le_antisymm (orbitDecoder_le_of_lt h0 hk hγ hag hx)
        (orbitDecoder_le_of_lt h0 hk hγ hag' hx')]
    · exact le_antisymm (min_gapValueAt_le hhB hh hhk hag κ) (min_gapValueAt_le hhB hh hhk hag' κ)
  · -- At or above `Γ`: both decoded labels are at least `h`.
    have hge' : Γ ≤ κ' := by
      rw [min_eq_right hge] at hκκ
      exact min_eq_right_iff.mp hκκ.symm
    have hx : Γ ≤ visibilityReplace k k κ := by rw [hsv κ hκg]; exact hge
    have hx' : gridPoint k (2 * #(keysBelow k w' h) + 1) ≤ visibilityReplace k k κ' := by
      rw [hL, hsv κ' hκg']; exact hge'
    have h1 : h ≤ upperDecoderAt k K B w κ :=
      (le_gapValueAt hk hγ hhB hT hx).trans (le_max_right _ _)
    have h2 : h ≤ upperDecoderAt k K B w' κ' :=
      (le_gapValueAt hk hγ hhB hT hx').trans (le_max_right _ _)
    rw [min_eq_right h1, min_eq_right h2]

/-! ### Labels read literally by the orbit decoder at the grade `K` -/

/-- A label `x` is **readable** for `Q` when it is bottom, self-visible at `K`, or its key at `K`
is an orbit key of `Q` or not a key of `Q`: the orbit decoders at the grade `K` of the labellings
coded by `Q` read it literally below their cap (`Label.min_orbitDecoder_eq_of_isReadableAt`). -/
def IsReadableAt (K : ℕ) {κ : Type*} (Q : κ → Label.{u}) (x : Label.{u}) : Prop :=
  x = ⊥ ∨ IsSelfVisible K x ∨ IsOrbitKey K Q x ∨ ¬ IsKey K Q x

omit [Fintype ι] in
/-- Readability off the self-visible labels depends only on the key at `K`. -/
private theorem isReadableAt_of_key {κ : Type*} {Q : κ → Label.{u}} (hy : IsReadableAt K Q y)
    (hy3 : ¬ IsSelfVisible K y)
    (hxy : visibilityReplace K K x = visibilityReplace K K y) : IsReadableAt K Q x := by
  rcases hy with rfl | h | h | h
  · exact absurd (isSelfVisible_bot K) hy3
  · exact absurd h hy3
  · exact .inr (.inr (.inl ((isOrbitKey_congr hxy).mpr h)))
  · exact .inr (.inr (.inr fun h' ↦ h ((isKey_congr hxy).mp h')))

omit [Fintype ι] in
/-- The larger of two readable labels is readable. -/
private theorem IsReadableAt.max {κ : Type*} {Q : κ → Label.{u}} (hx : IsReadableAt K Q x)
    (hy : IsReadableAt K Q y) : IsReadableAt K Q (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

omit [Fintype ι] in
/-- The values of `Q` are readable for `Q`. -/
theorem isReadableAt_apply (Q : ι → Label.{u}) (d : ι) : IsReadableAt K Q (Q d) := by
  by_cases h3 : IsSelfVisible K (Q d)
  · exact .inr (.inl h3)
  · exact .inr (.inr (.inl (isOrbitKey_of_not_isSelfVisible h3)))

/-- In an orbit-canonical labelling, a value with the key `K` of the natural strip has an orbit
key: a key that is not an orbit key has a code block at least `1`. -/
private theorem isOrbitKey_of_key_natural {κ : Type*} [Fintype κ] {Q : κ → Label.{u}}
    (hQ : orbitCode K Q = Q) {d : κ}
    (hd : Q d ≠ ⊥) (hk : visibilityReplace K K (Q d) = gridPoint K 0) : IsOrbitKey K Q (Q d) := by
  by_contra ho
  have hcb := codeBlock_of_not_isOrbitKey (isKey_apply_iff.mpr hd) ho
  have h1 := one_le_keyRank (k := K) (isKey_apply_iff.mpr hd)
  have hkey := visibilityReplace_orbitMap (w := Q) (k := K) hd
  rw [← orbitCode_apply, hQ, hk, hcb] at hkey
  have := gridPoint_le_gridPoint.mp hkey.ge
  omega

/-- Block points are equal exactly when their blocks and finite parts are. -/
private theorem block_eq_block_iff {q γ : Ordinal.{u}} {n m : ℕ} :
    ((ω * q + n : Ordinal.{u}) : Label.{u}) = ((ω * γ + m : Ordinal.{u}) : Label.{u}) ↔
      q = γ ∧ n = m := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  rcases lt_trichotomy q γ with hlt | rfl | hgt
  · exact absurd h (block_lt_block_iff.mpr (.inl hlt)).ne
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact absurd h (block_lt_block_iff.mpr (.inr ⟨rfl, hlt⟩)).ne
    · rfl
    · exact absurd h.symm (block_lt_block_iff.mpr (.inr ⟨rfl, hgt⟩)).ne
  · exact absurd h.symm (block_lt_block_iff.mpr (.inl hgt)).ne

omit [Fintype ι] in
/-- A value of finite part `K` in the code grid has an orbit key at no grade `k < K`: its strip at
`k` is itself. -/
private theorem not_isOrbitKey_of_isSelfVisible_of_lt (hk : k < K)
    (hwB : ∀ d, w d ∈ codeGrid K B) {d : ι} (h3 : IsSelfVisible K (w d)) :
    ¬ IsOrbitKey k w (w d) := by
  rintro ⟨e, hek, hesv⟩
  rw [(h3.mono hk.le).visibilityReplace_eq k] at hek
  rcases mem_codeGrid.mp (hwB e) with he0 | ⟨b, -, f, -, he⟩
  · exact hesv (he0 ▸ isSelfVisible_bot k)
  rcases mem_codeGrid.mp (hwB d) with hd0 | ⟨b', -, f', hf', hd⟩
  · rw [hd0] at h3 hek
    rw [visibilityReplace_eq_bot_iff] at hek
    exact hesv (hek ▸ isSelfVisible_bot k)
  rw [hd] at h3 hek
  rw [he] at hek hesv
  have hf3 : K ≤ f' := isSelfVisible_block.mp h3
  rw [visibilityReplace_block, block_eq_block_iff] at hek
  exact hesv (isSelfVisible_block.mpr (by split_ifs at hek <;> omega))

/-- **The upper decoder keeps readability**: for `k < K`, if the values of `w` lie in the code grid
and are readable for an orbit-canonical `Q`, so is the upper decoder at every point of the grid of
grade `k`. -/
theorem isReadableAt_upperDecoderAt {κ : Type*} [Fintype κ] {Q : κ → Label.{u}}
    (hQ : orbitCode K Q = Q) (hk : k < K)
    (hwB : ∀ d, w d ∈ codeGrid K B) (hw : ∀ d, IsReadableAt K Q (w d)) {B' : ℕ}
    (hx : x ∈ grid k B') : IsReadableAt K Q (upperDecoderAt k K B w x) := by
  refine IsReadableAt.max (IsReadableAt.max ?_ ?_) ?_
  · -- The capped label: bottom or the least grid point `k`, of key `K`.
    rcases mem_grid.mp hx with rfl | ⟨b, -, rfl⟩
    · rw [min_eq_left bot_le]; exact .inl rfl
    rw [min_eq_right (gridPoint_le_gridPoint.mpr (Nat.zero_le b))]
    refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
    obtain ⟨d, hd0, hdk⟩ := hkey
    have hk3 : visibilityReplace K K (gridPoint.{u} k 0) = gridPoint K 0 := by
      rw [gridPoint, gridPoint, visibilityReplace_block, ite_eq_left (by omega)]
    exact (isOrbitKey_congr hdk).mp (isOrbitKey_of_key_natural hQ hd0 (hdk.trans hk3))
  · refine Finset.sup_induction (p := IsReadableAt K Q) (.inl rfl) (fun a ha b hb ↦ ha.max hb)
      fun d _ ↦ ?_
    unfold cellReading
    split_ifs with h1 h2
    · exact .inl rfl
    · -- The block move keeps the key at `K` of the value, which is not self-visible at `K`.
      have h3 : ¬ IsSelfVisible K (w d) := fun h3 ↦
        not_isOrbitKey_of_isSelfVisible_of_lt (by omega) hwB h3 h2.2
      rcases mem_grid.mp hx with rfl | ⟨b', -, rfl⟩
      · rw [moveToBlock_bot]; exact .inl rfl
      rcases mem_codeGrid.mp (hwB d) with hd0 | ⟨b, -, f, hf, he⟩
      · exact absurd hd0 h2.2.isKey.ne_bot
      have hf3 : f < K := by
        rw [he] at h3; exact not_le.mp fun h ↦ h3 (isSelfVisible_block.mpr h)
      refine isReadableAt_of_key (hw d) h3 ?_
      rw [he, gridPoint, moveToBlock_omega0_mul_add, visibilityReplace_block,
        visibilityReplace_block, ite_eq_left (by omega), ite_eq_left hf3]
    · by_cases h3 : IsSelfVisible K (w d)
      · rw [(h3.mono (by omega)).visibilityReplace_eq k]; exact .inr (.inl h3)
      · exact isReadableAt_of_key (hw d) h3 (visibilityReplace_self_visibilityReplace_of_le le_rfl
          (by omega) _)
  · -- The gap value is self-visible at `K`.
    by_cases hx0 : x = ⊥
    · rw [hx0, gapValueAt_bot]; exact .inl rfl
    rw [gapValueAt_of_ne_bot hx0]
    exact .inr (.inl ((isSelfVisible_gridPoint K B).min (Finset.inf_induction
      (isSelfVisible_top K) (fun a ha b hb ↦ ha.min hb)
      fun d _ ↦ isSelfVisible_admissibleBelowAt K B (w d))))

/-- **The orbit decoder at the grade `K` reads a readable label literally below its cap.**  Let
the orbit code of `W` at `K` agree with `W` capped at `h`, self-visible at `K`.  Then at every
label readable for that code the orbit decoder at `h` agrees with the identity capped at `h`. -/
theorem min_orbitDecoder_eq_of_isReadableAt {W : ι → Label.{u}} (hh : IsSelfVisible K h)
    (hag : ∀ d, min (orbitCode K W d) h = min (W d) h) (hx : IsReadableAt K (orbitCode K W) x) :
    min (orbitDecoder K W h x) h = min x h := by
  rcases le_or_gt h x with hhx | hxh
  · rw [min_eq_right hhx]
    exact min_eq_right ((min_eq_right hhx).ge.trans
      (show min x h ≤ orbitDecoder K W h x from le_max_left _ _))
  rcases hx with rfl | h3 | hrest
  · rw [orbitDecoder_bot]
  · exact min_orbitDecoder_eq h3
  have hh0 : h ≠ ⊥ := ne_bot_of_gt hxh
  have hxk : visibilityReplace K K x ≤ h := (monotone_visibilityReplace le_rfl hxh.le).trans_eq hh
  -- At a cell read at `x`, the key of the code is the key of `x`, and the value has that key.
  have key (d : ι) (hd : h ≤ visibilityReplace K K (orbitCode K W d))
      (h1 : ¬ visibilityReplace K K x < visibilityReplace K K (orbitCode K W d)) :
      visibilityReplace K K (orbitCode K W d) = visibilityReplace K K x ∧
        IsOrbitKey K W (W d) ∧ visibilityReplace K K (W d) = visibilityReplace K K x := by
    have hkd : visibilityReplace K K (orbitCode K W d) = visibilityReplace K K x :=
      le_antisymm (not_lt.mp h1) (hxk.trans hd)
    have hd0 : W d ≠ ⊥ := fun h0 ↦ by
      rw [orbitCode_eq_bot_iff.mpr h0, visibilityReplace_bot] at hd
      exact hh0 (le_bot_iff.mp hd)
    rcases hrest with ⟨e, hek, hesv⟩ | hnk
    · have hQe : orbitCode K W e < h := lt_of_le_of_ne
        ((le_visibilityReplace (Nat.le_succ K) _).trans (hek.trans_le hxk)) fun h' ↦ hesv (h' ▸ hh)
      have hWe : W e = orbitCode K W e := eq_of_min_eq_of_lt (hag e) hQe
      have he0 : W e ≠ ⊥ := fun h0 ↦ hesv (by rw [← hWe, h0]; exact isSelfVisible_bot K)
      have hWk : visibilityReplace K K (W e) = visibilityReplace K K (W d) := le_antisymm
        ((visibilityReplace_orbitCode_le_iff hd0 he0).mp (by rw [hkd, hek]))
        ((visibilityReplace_orbitCode_le_iff he0 hd0).mp (by rw [hkd, hek]))
      refine ⟨hkd, ⟨e, hWk, by rwa [hWe]⟩, ?_⟩
      rw [← hWk, hWe, hek]
    · exact absurd ⟨d, by rwa [Ne, orbitCode_eq_bot_iff], hkd⟩ hnk
  have hsup : (({d | h ≤ visibilityReplace K K (orbitCode K W d)} : Finset ι).sup
      fun d ↦ cellReading K W d x) ≤ x := by
    classical
    refine Finset.sup_le fun d hd ↦ ?_
    have hd' := (mem_filter.mp hd).2
    unfold cellReading
    split_ifs with h1 h2
    · exact bot_le
    · exact (moveToBlock_eq_self (key d hd' h1).2.2).le
    · obtain ⟨hkd, ho, -⟩ := key d hd' h1
      exact absurd ⟨hkd.symm, ho⟩ h2
  rw [orbitDecoder, min_eq_left hxh.le, max_eq_left hsup]
  exact min_eq_left hxh.le

/-! ### Capped agreement through a construction on the codes -/

/-- **Capped agreement of a construction on the orbit codes, decoded.**  For a grade `k < K`, let
`w` have values at most `ω * B + K` and `w'` agree with `w` capped at a cap `h` self-visible and
short at `K`.  Let `F` be any construction on labellings that keeps capped agreement at every cap
self-visible and short at `k`, for a first argument in the code grid.  Then the upper decoders of
`w` and `w'` applied to `F` of their orbit codes at `k` agree capped at `h`, at every point.  With
`R` the number of keys below `h` and `Γ = ω * (2 R + 1) + k` the separating grid point, the two
orbit codes agree capped at `Γ`, hence so do the two values of `F`; below the key `Γ` the two
decoders read the same cells, and from the key `Γ` on the gap values are at least `h`. -/
theorem min_upperDecoderAt_comp_eq (hk : k < K) (hh : IsSelfVisible K h) (hs : IsShort K h)
    (hw : ∀ d, w d ≤ gridPoint K B) (hag : ∀ d, min (w d) h = min (w' d) h) {ι' : Type*}
    (F : (ι → Label.{u}) → ι' → Label.{u})
    (hF : ∀ c c' : ι → Label.{u}, (∀ d, c d ∈ codeGrid k (2 * Fintype.card ι)) →
      (∀ d, c' d ∈ codeGrid k (2 * Fintype.card ι)) →
      ∀ Γ, IsSelfVisible k Γ → IsShort k Γ → (∀ d, min (c d) Γ = min (c' d) Γ) →
      ∀ z, min (F c z) Γ = min (F c' z) Γ) (z : ι') :
    min (upperDecoderAt k K B w (F (orbitCode k w) z)) h =
      min (upperDecoderAt k K B w' (F (orbitCode k w') z)) h := by
  classical
  by_cases h0 : h = ⊥
  · rw [h0, min_bot_right, min_bot_right]
  by_cases hT : h ≤ gridPoint K B
  swap
  · have : w' = w := funext fun d ↦ eq_of_min_eq_of_lt (hag d) ((hw d).trans_lt (not_le.mp hT))
    rw [this]
  have htop : h ≠ ⊤ := ne_top_of_le_ne_top (gridPoint_ne_top K B) hT
  obtain ⟨γ, hγ⟩ := exists_eq_block_of_isShort hh hs h0 htop
  have hhk : IsSelfVisible k h := by
    rw [hγ]; exact isSelfVisible_block.mpr (by omega)
  have hhB : h ∈ codeGrid K B := by
    have hle := hT
    rw [hγ, gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe,
      omega0_mul_add_natCast_le_iff] at hle
    have hγB : γ ≤ (B : Ordinal.{u}) := by
      rcases hle with hle | ⟨hle, -⟩
      exacts [hle.le, hle.le]
    obtain ⟨g, rfl⟩ : ∃ g : ℕ, γ = g :=
      Ordinal.lt_omega0.mp (hγB.trans_lt (Ordinal.natCast_lt_omega0 _))
    rw [hγ]
    exact mem_codeGrid.mpr (.inr ⟨g, by exact_mod_cast hγB, K, le_rfl, rfl⟩)
  have hag' : ∀ d, min (w' d) h = min (w d) h := fun d ↦ (hag d).symm
  have hL : keysBelow k w' h = keysBelow k w h := (keysBelow_congr hag).symm
  set Γ : Label.{u} := gridPoint k (2 * #(keysBelow k w h) + 1) with hΓ
  have hcc (d : ι) : min (orbitCode k w d) Γ = min (orbitCode k w' d) Γ := by
    rcases lt_or_ge (w d) h with hdh | hdh
    · rw [orbitCode_eq_of_min_eq hhk hag hdh]
    · have h1 := le_orbitCode (k := k) h0 hk hγ hdh
      have h2 := le_orbitCode (k := k) h0 hk hγ (le_of_min_eq_of_le (hag d) hdh)
      rw [hL] at h2
      rw [min_eq_right h1, min_eq_right h2]
  have hFz : min (F (orbitCode k w) z) Γ = min (F (orbitCode k w') z) Γ :=
    hF (orbitCode k w) (orbitCode k w') (fun d ↦ orbitMap_mem_codeGrid le_rfl _)
      (fun d ↦ orbitMap_mem_codeGrid le_rfl _) Γ
      (isSelfVisible_gridPoint k _) (isShort_gridPoint k _) hcc z
  generalize F (orbitCode k w) z = x at hFz ⊢
  generalize F (orbitCode k w') z = x' at hFz ⊢
  rcases lt_or_ge (visibilityReplace k k x) Γ with hlt | hge
  · -- Below the key `Γ`: one label, read alike.
    have hxΓ : x < Γ := (le_visibilityReplace (Nat.le_succ k) x).trans_lt hlt
    have hxx : x' = x := by
      rw [min_eq_left hxΓ.le] at hFz
      rcases lt_or_ge x' Γ with h' | h'
      · rw [min_eq_left h'.le] at hFz; exact hFz.symm
      · rw [min_eq_right h'] at hFz; exact absurd hFz hxΓ.ne
    have hlt' : visibilityReplace k k x' < gridPoint k (2 * #(keysBelow k w' h) + 1) := by
      rw [hxx, hL]; exact hlt
    rw [hxx, upperDecoderAt, upperDecoderAt, min_max_distrib_right, min_max_distrib_right]
    congr 1
    · rw [le_antisymm (orbitDecoder_le_of_lt h0 hk hγ hag hlt)
        (orbitDecoder_le_of_lt h0 hk hγ hag' (hxx ▸ hlt'))]
    · exact le_antisymm (min_gapValueAt_le hhB hh hhk hag x) (min_gapValueAt_le hhB hh hhk hag' x)
  · -- From the key `Γ` on: both decoded labels are at least `h`.
    have hge' : gridPoint k (2 * #(keysBelow k w' h) + 1) ≤ visibilityReplace k k x' := by
      rw [hL]
      rcases lt_or_ge x' Γ with h' | h'
      · have hxx : x = x' := by
          rw [min_eq_left h'.le] at hFz
          rcases lt_or_ge x Γ with h'' | h''
          · rwa [min_eq_left h''.le] at hFz
          · rw [min_eq_right h''] at hFz; exact absurd hFz.symm h'.ne
        rw [← hxx]; exact hge
      · exact h'.trans (le_visibilityReplace (Nat.le_succ k) x')
    have h1 : h ≤ upperDecoderAt k K B w x :=
      (le_gapValueAt hk hγ hhB hT hge).trans (le_max_right _ _)
    have h2 : h ≤ upperDecoderAt k K B w' x' :=
      (le_gapValueAt hk hγ hhB hT hge').trans (le_max_right _ _)
    rw [min_eq_right h1, min_eq_right h2]

/-- **Capped agreement of a construction on the two orbit codes, decoded**: as
`Label.min_upperDecoderAt_comp_eq`, with the construction asked to keep capped agreement only
between the orbit codes of `w` and `w'` at the caps self-visible and short at `k` (the proof uses
the construction there only). -/
theorem min_upperDecoderAt_comp_eq_of_codes (hk : k < K) (hh : IsSelfVisible K h)
    (hs : IsShort K h)
    (hw : ∀ d, w d ≤ gridPoint K B) (hag : ∀ d, min (w d) h = min (w' d) h) {ι' : Type*}
    (F : (ι → Label.{u}) → ι' → Label.{u})
    (hF : ∀ Γ, IsSelfVisible k Γ → IsShort k Γ →
      (∀ d, min (orbitCode k w d) Γ = min (orbitCode k w' d) Γ) →
      ∀ z, min (F (orbitCode k w) z) Γ = min (F (orbitCode k w') z) Γ) (z : ι') :
    min (upperDecoderAt k K B w (F (orbitCode k w) z)) h =
      min (upperDecoderAt k K B w' (F (orbitCode k w') z)) h := by
  classical
  by_cases h0 : h = ⊥
  · rw [h0, min_bot_right, min_bot_right]
  by_cases hT : h ≤ gridPoint K B
  swap
  · have : w' = w := funext fun d ↦ eq_of_min_eq_of_lt (hag d) ((hw d).trans_lt (not_le.mp hT))
    rw [this]
  have htop : h ≠ ⊤ := ne_top_of_le_ne_top (gridPoint_ne_top K B) hT
  obtain ⟨γ, hγ⟩ := exists_eq_block_of_isShort hh hs h0 htop
  have hhk : IsSelfVisible k h := by
    rw [hγ]; exact isSelfVisible_block.mpr (by omega)
  have hhB : h ∈ codeGrid K B := by
    have hle := hT
    rw [hγ, gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe,
      omega0_mul_add_natCast_le_iff] at hle
    have hγB : γ ≤ (B : Ordinal.{u}) := by
      rcases hle with hle | ⟨hle, -⟩
      exacts [hle.le, hle.le]
    obtain ⟨g, rfl⟩ : ∃ g : ℕ, γ = g :=
      Ordinal.lt_omega0.mp (hγB.trans_lt (Ordinal.natCast_lt_omega0 _))
    rw [hγ]
    exact mem_codeGrid.mpr (.inr ⟨g, by exact_mod_cast hγB, K, le_rfl, rfl⟩)
  have hag' : ∀ d, min (w' d) h = min (w d) h := fun d ↦ (hag d).symm
  have hL : keysBelow k w' h = keysBelow k w h := (keysBelow_congr hag).symm
  set Γ : Label.{u} := gridPoint k (2 * #(keysBelow k w h) + 1) with hΓ
  have hcc (d : ι) : min (orbitCode k w d) Γ = min (orbitCode k w' d) Γ := by
    rcases lt_or_ge (w d) h with hdh | hdh
    · rw [orbitCode_eq_of_min_eq hhk hag hdh]
    · have h1 := le_orbitCode (k := k) h0 hk hγ hdh
      have h2 := le_orbitCode (k := k) h0 hk hγ (le_of_min_eq_of_le (hag d) hdh)
      rw [hL] at h2
      rw [min_eq_right h1, min_eq_right h2]
  have hFz : min (F (orbitCode k w) z) Γ = min (F (orbitCode k w') z) Γ :=
    hF Γ (isSelfVisible_gridPoint k _) (isShort_gridPoint k _) hcc z
  generalize F (orbitCode k w) z = x at hFz ⊢
  generalize F (orbitCode k w') z = x' at hFz ⊢
  rcases lt_or_ge (visibilityReplace k k x) Γ with hlt | hge
  · -- Below the key `Γ`: one label, read alike.
    have hxΓ : x < Γ := (le_visibilityReplace (Nat.le_succ k) x).trans_lt hlt
    have hxx : x' = x := by
      rw [min_eq_left hxΓ.le] at hFz
      rcases lt_or_ge x' Γ with h' | h'
      · rw [min_eq_left h'.le] at hFz; exact hFz.symm
      · rw [min_eq_right h'] at hFz; exact absurd hFz hxΓ.ne
    have hlt' : visibilityReplace k k x' < gridPoint k (2 * #(keysBelow k w' h) + 1) := by
      rw [hxx, hL]; exact hlt
    rw [hxx, upperDecoderAt, upperDecoderAt, min_max_distrib_right, min_max_distrib_right]
    congr 1
    · rw [le_antisymm (orbitDecoder_le_of_lt h0 hk hγ hag hlt)
        (orbitDecoder_le_of_lt h0 hk hγ hag' (hxx ▸ hlt'))]
    · exact le_antisymm (min_gapValueAt_le hhB hh hhk hag x) (min_gapValueAt_le hhB hh hhk hag' x)
  · -- From the key `Γ` on: both decoded labels are at least `h`.
    have hge' : gridPoint k (2 * #(keysBelow k w' h) + 1) ≤ visibilityReplace k k x' := by
      rw [hL]
      rcases lt_or_ge x' Γ with h' | h'
      · have hxx : x = x' := by
          rw [min_eq_left h'.le] at hFz
          rcases lt_or_ge x Γ with h'' | h''
          · rwa [min_eq_left h''.le] at hFz
          · rw [min_eq_right h''] at hFz; exact absurd hFz.symm h'.ne
        rw [← hxx]; exact hge
      · exact h'.trans (le_visibilityReplace (Nat.le_succ k) x')
    have h1 : h ≤ upperDecoderAt k K B w x :=
      (le_gapValueAt hk hγ hhB hT hge).trans (le_max_right _ _)
    have h2 : h ≤ upperDecoderAt k K B w' x' :=
      (le_gapValueAt hk hγ hhB hT hge').trans (le_max_right _ _)
    rw [min_eq_right h1, min_eq_right h2]

/-! ### Values and readability at every point of the code grid of grade `k` -/

/-- A point of the code grid of grade `k` at most the least grid point lies in the block `0`. -/
private theorem eq_block_zero_of_le {B' : ℕ} (hx : x ∈ codeGrid k B') (hx0 : x ≠ ⊥)
    (hle : x ≤ gridPoint k 0) : ∃ f ≤ k, x = ((ω * ((0 : ℕ) : Ordinal.{u}) + (f : Ordinal.{u}) :
      Ordinal.{u}) : Label.{u}) := by
  rcases mem_codeGrid.mp hx with h0 | ⟨b, -, f, hf, rfl⟩
  · exact absurd h0 hx0
  rw [gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe, omega0_mul_add_natCast_le_iff] at hle
  rcases hle with hb | ⟨hb, -⟩
  · exact absurd hb (by exact_mod_cast Nat.not_lt_zero b)
  · exact ⟨f, hf, by rw [hb]⟩

/-- **The upper decoder takes values in the code grid** at every point of the code grid of grade
`k`, when `w` does, for `k ≤ K`. -/
theorem upperDecoderAt_mem_codeGrid_of_mem (hk : k ≤ K) (hw : ∀ d, w d ∈ codeGrid K B)
    {B' : ℕ} (hx : x ∈ codeGrid k B') : upperDecoderAt k K B w x ∈ codeGrid K B := by
  have hbot : (⊥ : Label.{u}) ∈ codeGrid K B := mem_insert_self _ _
  refine max_mem (max_mem ?_ ?_) ?_
  · rcases le_total x (gridPoint k 0) with hle | hle
    · rw [min_eq_left hle]
      by_cases hx0 : x = ⊥
      · rw [hx0]; exact hbot
      obtain ⟨f, hf, rfl⟩ := eq_block_zero_of_le hx hx0 hle
      exact block_mem_codeGrid (Nat.zero_le B) (hf.trans hk)
    · rw [min_eq_right hle]
      exact block_mem_codeGrid (Nat.zero_le B) hk
  · refine Finset.sup_induction (p := fun z ↦ z ∈ codeGrid K B) hbot
      (fun a ha b hb ↦ max_mem ha hb) fun d _ ↦ ?_
    unfold cellReading
    split_ifs with h1 h2
    · exact hbot
    · rcases mem_codeGrid.mp (hw d) with h0 | ⟨b, hb, f, -, he⟩
      · exact absurd h0 h2.2.isKey.ne_bot
      rcases mem_codeGrid.mp hx with rfl | ⟨b', -, f', hf', rfl⟩
      · rw [moveToBlock_bot]; exact hbot
      · rw [he, moveToBlock_omega0_mul_add]
        exact block_mem_codeGrid hb (hf'.trans hk)
    · rcases mem_codeGrid.mp (hw d) with h0 | ⟨b, hb, f, hf, he⟩
      · rw [h0, visibilityReplace_bot]; exact hbot
      · rw [he, visibilityReplace_block]
        exact block_mem_codeGrid hb (by split_ifs <;> omega)
  · by_cases hx0 : x = ⊥
    · rw [hx0, gapValueAt_bot]; exact hbot
    rw [gapValueAt_of_ne_bot hx0]
    have hT : gridPoint.{u} K B ∈ codeGrid K B := block_mem_codeGrid le_rfl le_rfl
    rcases inf_admissibleBelowAt_cases (K := K) (B := B) w (({d | visibilityReplace k k x ≤
      visibilityReplace k k (orbitCode k w d)} : Finset ι)) with htop | hmem
    · rw [htop, min_eq_left le_top]; exact hT
    · rcases le_total (gridPoint.{u} K B) _ with h | h
      · rw [min_eq_left h]; exact hT
      · rw [min_eq_right h]; exact hmem

/-- **The upper decoder keeps readability** at every point of the code grid of grade `k < K`. -/
theorem isReadableAt_upperDecoderAt_of_mem {κ : Type*} [Fintype κ] {Q : κ → Label.{u}}
    (hQ : orbitCode K Q = Q) (hk : k < K)
    (hwB : ∀ d, w d ∈ codeGrid K B) (hw : ∀ d, IsReadableAt K Q (w d)) {B' : ℕ}
    (hx : x ∈ codeGrid k B') : IsReadableAt K Q (upperDecoderAt k K B w x) := by
  -- A label of the block `0` with finite part at most `k` has the key `K` of the natural strip.
  have hnat {y : Label.{u}} (hy : visibilityReplace K K y = gridPoint K 0) :
      IsReadableAt K Q y := by
    refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
    obtain ⟨d, hd0, hdk⟩ := hkey
    exact (isOrbitKey_congr hdk).mp (isOrbitKey_of_key_natural hQ hd0 (hdk.trans hy))
  refine IsReadableAt.max (IsReadableAt.max ?_ ?_) ?_
  · rcases le_total x (gridPoint k 0) with hle | hle
    · rw [min_eq_left hle]
      by_cases hx0 : x = ⊥
      · rw [hx0]; exact .inl rfl
      obtain ⟨f, hf, rfl⟩ := eq_block_zero_of_le hx hx0 hle
      refine hnat ?_
      rw [gridPoint, visibilityReplace_block, ite_eq_left (by omega)]
    · rw [min_eq_right hle]
      refine hnat ?_
      rw [gridPoint, gridPoint, visibilityReplace_block, ite_eq_left (by omega)]
  · refine Finset.sup_induction (p := IsReadableAt K Q) (.inl rfl) (fun a ha b hb ↦ ha.max hb)
      fun d _ ↦ ?_
    unfold cellReading
    split_ifs with h1 h2
    · exact .inl rfl
    · have h3 : ¬ IsSelfVisible K (w d) := fun h3 ↦
        not_isOrbitKey_of_isSelfVisible_of_lt hk hwB h3 h2.2
      rcases mem_codeGrid.mp hx with rfl | ⟨b', -, f', hf', rfl⟩
      · rw [moveToBlock_bot]; exact .inl rfl
      rcases mem_codeGrid.mp (hwB d) with hd0 | ⟨b, -, f, hf, he⟩
      · exact absurd hd0 h2.2.isKey.ne_bot
      have hf3 : f < K := by
        rw [he] at h3; exact not_le.mp fun h ↦ h3 (isSelfVisible_block.mpr h)
      refine isReadableAt_of_key (hw d) h3 ?_
      rw [he, moveToBlock_omega0_mul_add, visibilityReplace_block,
        visibilityReplace_block, ite_eq_left (by omega), ite_eq_left hf3]
    · by_cases h3 : IsSelfVisible K (w d)
      · rw [(h3.mono hk.le).visibilityReplace_eq k]; exact .inr (.inl h3)
      · exact isReadableAt_of_key (hw d) h3 (visibilityReplace_self_visibilityReplace_of_le le_rfl
          hk.le _)
  · by_cases hx0 : x = ⊥
    · rw [hx0, gapValueAt_bot]; exact .inl rfl
    rw [gapValueAt_of_ne_bot hx0]
    exact .inr (.inl ((isSelfVisible_gridPoint K B).min (Finset.inf_induction
      (isSelfVisible_top K) (fun a ha b hb ↦ ha.min hb)
      fun d _ ↦ isSelfVisible_admissibleBelowAt K B (w d))))
open Finset Label CellScheme StageType
open scoped Ordinal

open Classical in
/-- **The upper decoder at the top grid point dominates the labelling** when every code block lies
below `B`. -/
theorem le_upperDecoderAt_gridPoint {ι : Type*} [Fintype ι] {k K B' : ℕ}
    (hB : 2 * Fintype.card ι < B') (w : ι → Label.{u}) (d : ι) :
    w d ≤ upperDecoderAt k K B' w (gridPoint k B') := by
  by_cases hd : w d = ⊥
  · rw [hd]; exact bot_le
  have hcode : visibilityReplace k k (orbitCode k w d) = gridPoint k (codeBlock k w (w d)) := by
    rw [orbitCode_apply, visibilityReplace_orbitMap hd]
  have hblk : codeBlock k w (w d) < B' :=
    (codeBlock_le k w (w d)).trans_lt (by have := keyRank_le_card k w (w d); omega)
  have hmem : d ∈ ({e | gridPoint k 0 ≤ visibilityReplace k k (orbitCode k w e)} : Finset ι) := by
    rw [Finset.mem_filter, hcode]
    exact ⟨Finset.mem_univ _, gridPoint_le_gridPoint.mpr (Nat.zero_le _)⟩
  have hlt : gridPoint.{u} k (codeBlock k w (w d)) < gridPoint k B' :=
    gridPoint_lt_gridPoint_iff_lex.mpr (.inl hblk)
  have hread : cellReading k w d (gridPoint k B') = visibilityReplace k k (w d) := by
    unfold cellReading
    rw [isSelfVisible_gridPoint k B', hcode, ite_eq_right (not_lt.mpr hlt.le),
      ite_eq_right fun h ↦ hlt.ne h.1.symm]
  calc w d ≤ visibilityReplace k k (w d) := le_visibilityReplace (by omega) _
    _ = cellReading k w d (gridPoint k B') := hread.symm
    _ ≤ orbitDecoder k w (gridPoint k 0) (gridPoint k B') :=
      le_max_of_le_right (Finset.le_sup (f := fun e ↦ cellReading k w e (gridPoint k B')) hmem)
    _ ≤ upperDecoderAt k K B' w (gridPoint k B') := le_max_left _ _

end VaughtConjecture.Label

end
