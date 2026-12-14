-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G9f744b0346994
import AFKBatch.Ge511a2af664c6
import VaughtConjecture.Extension.SmallArityOne
import AFKBatch.G2fbf0719f4b32
import AFKBatch.Gede2e8602cda1


-- VaughtConjecture.Continuation.SourceGapMixedSeed
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapMixedEntry
-- import VaughtConjecture.Continuation.SourceGapDoubledAmalgam
-- import VaughtConjecture.Extension.SmallArityOne

/-!
# The mixed entry at the seed of the input with itself

Roadmap, Layer 3 ((R2) of the table of 3.4); the obstruction of
`VaughtConjecture.Continuation.SourceGapMixedEntry`, at the seed itself.

The obstruction `MixedEntry.not_exists_reading_markedLayer` is stated over the explicit amalgam
`MixedEntry.A`.  Here the seed of `SeparationObstruction.T α` with itself
(`MixedSeed.I α = Seed.ofCoatoms …`, whose two coatom types are equal) is shown to be a site of
the mixed labelling (`MixedSeed.isMixedSite`, compiled in this repository) through the cell map of
the doubling (`Seed.doublingCell`): the context cells are the copies of `y`, `z`, `o`, `r` along
the first coatom, the donor cells the copies of `z`, `o`, `r` along the second (the copies of `y`
coincide).  So the obstruction holds at the seed itself, with no identification argued:

* `MixedSeed.not_exists_reading_fieldLayerOne`: the canonical completion at the arity one
  (`Seed.fieldLayerOne`) of this seed does not read `o'` at its tops;
* `MixedSeed.not_exists_reading_markedLayer`: neither does any leaf-and-marked layer at grade `2`,
  with any marks marked-closed for its cap, over any layer of cells of full scope and grade `1`
  over the amalgam of this seed.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

namespace MixedSeed

open Finset Label StageType SeparationObstruction

/-- The kinds of the rows of the input. -/
def rowKindT : Fin 5 → Fin 5 → Fin 3 :=
  ![![1, 0, 1, 0, 0], fun _ ↦ 0, ![1, 0, 1, 0, 0], ![2, 0, 2, 2, 1], ![1, 0, 1, 1, 2]]

theorem rowValue_eq (s d : Fin 5) :
    SeparationObstruction.rowValue.{u} s d = MixedEntry.kindLabel (rowKindT s d) := by
  fin_cases s <;> fin_cases d <;> rfl

/-- The row of the input at `c` read at `d`. -/
theorem rowAt_T (α : Ordinal.{u}) (c d : Fin 5) :
    (T α).rowAt c d =
      MixedEntry.kindLabel (if cells.gradedIndex d ≤ cells.gradedIndex c then rowKindT c d else 0)
    := by
  by_cases h : cells.gradedIndex d ≤ cells.gradedIndex c
  · calc (T α).rowAt c d = SeparationObstruction.rowValue c d :=
          Scheme.rowAt_of_mem (S := (T α).toScheme) h
      _ = _ := by rw [ite_eq_left h]; exact rowValue_eq c d
  · calc (T α).rowAt c d = ⊥ := Scheme.rowAt_of_notMem (S := (T α).toScheme) h
      _ = _ := by rw [ite_eq_right h]; rfl

variable (α : Ordinal.{u})

theorem face_mem : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (T α).toCellScheme.faces := by
  -- the faces of the input are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide

/-- The face of the input on `{0}`. -/
noncomputable def P : StageType.{u} α 1 := (T α).comap _ (face_mem α)

theorem restrictFace_P : restrictFace Fin.castSuccEmb (T α) = some (P α) :=
  restrictFace_of_mem _ _ (face_mem α)

/-- **The seed of the input with itself.** -/
noncomputable def I : Seed.{u} α 1 :=
  Seed.ofCoatoms (isLegal_T α) (isLegal_T α) (restrictFace_P α) (restrictFace_P α)

theorem hLR : (I α).left = (I α).right := rfl

/-- The copy of a cell of the input along the first coatom. -/
noncomputable abbrev lc (w : Fin 5) : Fin (I α).amalgam.card :=
  faceCell (I α).restrictFace_left (cellT α w)

/-- The copy of a cell of the input along the second coatom. -/
noncomputable abbrev rc (w : Fin 5) : Fin (I α).amalgam.card :=
  faceCell ((I α).restrictFace_right_left (hLR α)) (cellT α w)

theorem lc_injective : Function.Injective (lc α) := fun _ _ h ↦
  (I α).amalgam.toScheme.faceCell_injective _ h

theorem rc_injective : Function.Injective (rc α) := fun _ _ h ↦
  (I α).amalgam.toScheme.faceCell_injective _ h

/-- The two copies of `y` coincide. -/
theorem lc_zero : lc α 0 = rc α 0 := by
  refine ((I α).faceCell_right_eq_left (hLR α) ?_).symm
  simp only [Scheme.visibleCells, mem_filter, mem_univ, true_and]
  rw [show (I α).amalgam.toCellScheme.scope (lc α 0) = (cells.scope 0).map (Coatom.left 1) from
    StageType.scope_faceCell _ _]
  decide

variable {α}

theorem gradedIndex_lc (w : Fin 5) : (I α).amalgam.toCellScheme.gradedIndex (lc α w) =
    ((cells.scope w).map (Coatom.left 1), cells.grade w) :=
  Prod.ext (StageType.scope_faceCell (I α).restrictFace_left (cellT α w))
    (StageType.grade_faceCell (I α).restrictFace_left (cellT α w))

theorem gradedIndex_rc (w : Fin 5) : (I α).amalgam.toCellScheme.gradedIndex (rc α w) =
    ((cells.scope w).map (Coatom.right 1), cells.grade w) :=
  Prod.ext (StageType.scope_faceCell ((I α).restrictFace_right_left (hLR α)) (cellT α w))
    (StageType.grade_faceCell ((I α).restrictFace_right_left (hLR α)) (cellT α w))

/-- A cell below a copy along the first coatom is the copy of its cell. -/
theorem eq_lc_of_mem_below {w : Fin 5} {d : Fin (I α).amalgam.card}
    (hd : d ∈ (I α).amalgam.toCellScheme.below ((I α).amalgam.toCellScheme.gradedIndex (lc α w))) :
    lc α ((I α).doublingCell (hLR α) d) = d := by
  refine (I α).faceCell_left_of_subset (hLR α) (hd.1.trans ?_)
  rw [gradedIndex_lc]
  exact map_subset_map.mpr (subset_univ _)

/-- A cell below a copy along the second coatom is the copy of its cell. -/
theorem eq_rc_of_mem_below {w : Fin 5} {d : Fin (I α).amalgam.card}
    (hd : d ∈ (I α).amalgam.toCellScheme.below ((I α).amalgam.toCellScheme.gradedIndex (rc α w))) :
    rc α ((I α).doublingCell (hLR α) d) = d := by
  refine (I α).faceCell_right_of_subset (hLR α) (hd.1.trans ?_)
  rw [gradedIndex_rc]
  exact map_subset_map.mpr (subset_univ _)

/-- The rows of the amalgam at copies are the rows of the input. -/
theorem rowAt_copy {a d : Fin (I α).amalgam.card}
    (hd : d ∈ (I α).amalgam.toCellScheme.below ((I α).amalgam.toCellScheme.gradedIndex a)) :
    (I α).amalgam.rowAt a d =
      (T α).rowAt ((I α).doublingCell (hLR α) a) ((I α).doublingCell (hLR α) d) :=
  ((I α).isDoubling_amalgam (hLR α)).rowAt_eq a d hd

/-- The context rows read exactly `y`, `z`, `o`, `r`. -/
private theorem key_context : ∀ w₀ ∈ ({3, 4} : Finset (Fin 5)), ∀ w : Fin 5,
    (if cells.gradedIndex w ≤ cells.gradedIndex w₀ then rowKindT w₀ w else 0) ≠ 0 ↔
      w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by decide

/-- The cells of grade `2` of the input are `o` and `r`. -/
private theorem key_grade : ∀ w : Fin 5, cells.grade w = 2 ↔ w = 3 ∨ w = 4 := by decide

/-- Every cell of the input lies below `o` and `r`. -/
private theorem key_below : ∀ w w₀ : Fin 5, w₀ = 3 ∨ w₀ = 4 →
    w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4 → cells.gradedIndex w ≤ cells.gradedIndex w₀ := by decide

/-- The cells of full scope of the input. -/
private theorem key_scope : ∀ w : Fin 5, w = 3 ∨ w = 4 → cells.scope w = univ := by decide

theorem lc_mem_below {w w₀ : Fin 5} (hw₀ : w₀ = 3 ∨ w₀ = 4) (hw : w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4) :
    lc α w ∈ (I α).amalgam.toCellScheme.below
      ((I α).amalgam.toCellScheme.gradedIndex (lc α w₀)) := by
  have h := key_below w w₀ hw₀ hw
  rw [CellScheme.mem_below, gradedIndex_lc, gradedIndex_lc]
  exact ⟨map_subset_map.mpr h.1, h.2⟩

theorem rc_mem_below {w w₀ : Fin 5} (hw₀ : w₀ = 3 ∨ w₀ = 4) (hw : w = 0 ∨ w = 2 ∨ w = 3 ∨ w = 4) :
    rc α w ∈ (I α).amalgam.toCellScheme.below
      ((I α).amalgam.toCellScheme.gradedIndex (rc α w₀)) := by
  have h := key_below w w₀ hw₀ hw
  rw [CellScheme.mem_below, gradedIndex_rc, gradedIndex_rc]
  exact ⟨map_subset_map.mpr h.1, h.2⟩

theorem doublingCell_lc (w : Fin 5) : (I α).doublingCell (hLR α) (lc α w) = w :=
  (I α).doublingCell_faceCell_left (hLR α) (cellT α w)

theorem doublingCell_rc (w : Fin 5) : (I α).doublingCell (hLR α) (rc α w) = w :=
  (I α).doublingCell_faceCell_right (hLR α) (cellT α w)

/-- **The seed of the input with itself is a site of the mixed labelling.** -/
theorem isMixedSite : (I α).amalgam.toScheme.IsMixedSite (lc α 0) (lc α 2) (lc α 3) (lc α 4)
    (rc α 2) (rc α 3) (rc α 4) := by
  have hD := (I α).isDoubling_amalgam (hLR α)
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ?_, ?_, fun c hc d ↦ ?_, fun c hc d ↦ ?_, ?_, ?_, ?_, ?_,
    fun s t hs ht ↦ ?_⟩
  · have := (I α).grade_lt d
    omega
  · constructor
    · intro h2
      have hg : cells.grade ((I α).doublingCell (hLR α) d) = 2 := (hD.grade_eq d).trans h2
      rcases (key_grade _).mp hg with h | h <;>
        rcases (I α).scope_eq_map (hLR α) d with ⟨hl, -⟩ | ⟨hr, -⟩
      · have he := (I α).faceCell_left_doublingCell (hLR α) hl
        rw [h] at he; exact .inl he.symm
      · have he := (I α).faceCell_right_doublingCell (hLR α) hr
        rw [h] at he; exact .inr (.inr (.inl he.symm))
      · have he := (I α).faceCell_left_doublingCell (hLR α) hl
        rw [h] at he; exact .inr (.inl he.symm)
      · have he := (I α).faceCell_right_doublingCell (hLR α) hr
        rw [h] at he; exact .inr (.inr (.inr he.symm))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [StageType.grade_faceCell _ _, StageType.grade_faceCell _ _,
        StageType.grade_faceCell _ _, StageType.grade_faceCell _ _]
  · exact (StageType.grade_faceCell _ _).le
  · exact (StageType.grade_faceCell _ _).le
  · obtain ⟨w₀, hw₀, rfl⟩ : ∃ w₀ : Fin 5, (w₀ = 3 ∨ w₀ = 4) ∧ lc α w₀ = c := by
      rcases hc with rfl | rfl
      exacts [⟨3, .inl rfl, rfl⟩, ⟨4, .inr rfl, rfl⟩]
    by_cases hd : d ∈ (I α).amalgam.toCellScheme.below
        ((I α).amalgam.toCellScheme.gradedIndex (lc α w₀))
    · have he := eq_lc_of_mem_below hd
      rw [rowAt_copy hd, doublingCell_lc,
        show (T α).rowAt w₀ ((I α).doublingCell (hLR α) d) = _ from rowAt_T α w₀ _,
        MixedEntry.kindLabel_ne_bot_iff]
      refine (key_context w₀ (by rcases hw₀ with rfl | rfl <;> decide) _).trans ⟨?_, ?_⟩
      · rintro (h | h | h | h)
        · exact .inl (he.symm.trans (congrArg (lc α) h))
        · exact .inr (.inl (he.symm.trans (congrArg (lc α) h)))
        · exact .inr (.inr (.inl (he.symm.trans (congrArg (lc α) h))))
        · exact .inr (.inr (.inr (he.symm.trans (congrArg (lc α) h))))
      · rintro (h | h | h | h) <;> rw [h]
        exacts [.inl (doublingCell_lc 0), .inr (.inl (doublingCell_lc 2)),
          .inr (.inr (.inl (doublingCell_lc 3))), .inr (.inr (.inr (doublingCell_lc 4)))]
    · rw [Scheme.rowAt_of_notMem hd]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro (h | h | h | h) <;> subst h
      exacts [hd (lc_mem_below hw₀ (.inl rfl)), hd (lc_mem_below hw₀ (.inr (.inl rfl))),
        hd (lc_mem_below hw₀ (.inr (.inr (.inl rfl)))),
        hd (lc_mem_below hw₀ (.inr (.inr (.inr rfl))))]
  · obtain ⟨w₀, hw₀, rfl⟩ : ∃ w₀ : Fin 5, (w₀ = 3 ∨ w₀ = 4) ∧ rc α w₀ = c := by
      rcases hc with rfl | rfl
      exacts [⟨3, .inl rfl, rfl⟩, ⟨4, .inr rfl, rfl⟩]
    rw [lc_zero]
    by_cases hd : d ∈ (I α).amalgam.toCellScheme.below
        ((I α).amalgam.toCellScheme.gradedIndex (rc α w₀))
    · have he := eq_rc_of_mem_below hd
      rw [rowAt_copy hd, doublingCell_rc,
        show (T α).rowAt w₀ ((I α).doublingCell (hLR α) d) = _ from rowAt_T α w₀ _,
        MixedEntry.kindLabel_ne_bot_iff]
      refine (key_context w₀ (by rcases hw₀ with rfl | rfl <;> decide) _).trans ⟨?_, ?_⟩
      · rintro (h | h | h | h)
        · exact .inl (he.symm.trans (congrArg (rc α) h))
        · exact .inr (.inl (he.symm.trans (congrArg (rc α) h)))
        · exact .inr (.inr (.inl (he.symm.trans (congrArg (rc α) h))))
        · exact .inr (.inr (.inr (he.symm.trans (congrArg (rc α) h))))
      · rintro (h | h | h | h) <;> rw [h]
        exacts [.inl (doublingCell_rc 0), .inr (.inl (doublingCell_rc 2)),
          .inr (.inr (.inl (doublingCell_rc 3))), .inr (.inr (.inr (doublingCell_rc 4)))]
    · rw [Scheme.rowAt_of_notMem hd]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro (h | h | h | h) <;> subst h
      exacts [hd (rc_mem_below hw₀ (.inl rfl)), hd (rc_mem_below hw₀ (.inr (.inl rfl))),
        hd (rc_mem_below hw₀ (.inr (.inr (.inl rfl)))),
        hd (rc_mem_below hw₀ (.inr (.inr (.inr rfl))))]
  · rw [rowAt_copy (lc_mem_below (.inl rfl) (.inr (.inr (.inl rfl)))),
      rowAt_copy (lc_mem_below (.inl rfl) (.inl rfl)), doublingCell_lc, doublingCell_lc,
      rowAt_T, rowAt_T]
    exact le_of_eq (congrArg _ (by decide))
  · rw [rowAt_copy (lc_mem_below (.inl rfl) (.inr (.inr (.inl rfl)))),
      rowAt_copy (lc_mem_below (.inl rfl) (.inr (.inl rfl))), doublingCell_lc, doublingCell_lc,
      rowAt_T, rowAt_T]
    exact le_of_eq (congrArg _ (by decide))
  · rw [lc_zero, rowAt_copy (rc_mem_below (.inl rfl) (.inr (.inr (.inl rfl)))),
      rowAt_copy (rc_mem_below (.inl rfl) (.inl rfl)), doublingCell_rc, doublingCell_rc,
      rowAt_T, rowAt_T]
    exact le_of_eq (congrArg _ (by decide))
  · rw [rowAt_copy (rc_mem_below (.inl rfl) (.inr (.inr (.inl rfl)))),
      rowAt_copy (rc_mem_below (.inl rfl) (.inr (.inl rfl))), doublingCell_rc, doublingCell_rc,
      rowAt_T, rowAt_T]
    exact le_of_eq (congrArg _ (by decide))
  · obtain ⟨w, hw, rfl⟩ : ∃ w : Fin 5, (w = 3 ∨ w = 4) ∧ lc α w = s := by
      rcases hs with rfl | rfl
      exacts [⟨3, .inl rfl, rfl⟩, ⟨4, .inr rfl, rfl⟩]
    obtain ⟨w', hw', rfl⟩ : ∃ w' : Fin 5, (w' = 3 ∨ w' = 4) ∧ rc α w' = t := by
      rcases ht with rfl | rfl
      exacts [⟨3, .inl rfl, rfl⟩, ⟨4, .inr rfl, rfl⟩]
    rw [show (I α).amalgam.toCellScheme.scope (lc α w) = _ from
        congrArg Prod.fst (gradedIndex_lc w),
      show (I α).amalgam.toCellScheme.scope (rc α w') = _ from
        congrArg Prod.fst (gradedIndex_rc w')]
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> decide

section Completion

variable {M₁ : ℕ} {rr : Fin M₁ → Fin ((I α).amalgam.card + M₁) → Label.{u}}

/-- The site in any layer of cells of full scope and grade `1` over the amalgam of the seed. -/
theorem isMixedSite_appendFullCells :
    ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).IsMixedSite
      (Fin.castAdd M₁ (lc α 0)) (Fin.castAdd M₁ (lc α 2)) (Fin.castAdd M₁ (lc α 3))
      (Fin.castAdd M₁ (lc α 4)) (Fin.castAdd M₁ (rc α 2)) (Fin.castAdd M₁ (rc α 3))
      (Fin.castAdd M₁ (rc α 4)) :=
  isMixedSite.appendFullCells

/-- The top hypothesis at the old cells of grade `2`, transported to the lower layer. -/
private theorem htop_castAdd {N : ℕ} {q : Fin ((I α).amalgam.card + M₁ + N) → Label.{u}}
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3 ∨ c = rc α 4) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) (c : Fin ((I α).amalgam.card + M₁))
    (hc : c = Fin.castAdd M₁ (lc α 3) ∨ c = Fin.castAdd M₁ (lc α 4) ∨
      c = Fin.castAdd M₁ (rc α 3) ∨ c = Fin.castAdd M₁ (rc α 4)) :
    q (Fin.castAdd N c) = ⊤ := by
  rcases hc with rfl | rfl | rfl | rfl
  exacts [htop _ (.inl rfl), htop _ (.inr (.inl rfl)), htop _ (.inr (.inr (.inl rfl))),
    htop _ (.inr (.inr (.inr rfl)))]

private theorem hs_castAdd {s : Fin (I α).amalgam.card}
    (hsc : s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) :
    Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 0) ∨ Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 2) ∨
      Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 3) ∨ Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 4) := by
  rcases hsc with rfl | rfl | rfl | rfl
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

/-- **No leaf-and-marked layer over the seed reads `o'` at its tops**: over any layer of cells of
full scope and grade `1` over the amalgam of the input with itself, in the leaf-and-marked layer
at grade `2` with any marks marked-closed for its cap, every lawful labelling `⊤` at `o`, `r`,
`o'`, `r'` labels `⊤` a cell of full scope and grade `2` reading `o'` strictly below each of `y`,
`z`, `o`, `r`. -/
theorem not_exists_reading_markedLayer
    (Mk : Finset (Fin ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
      ((I α).not_univ_le 1)).card → Label.{u}))
    (hMk : Mk ⊆ ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).catalogue 2)
    {κ : (Fin ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).card →
      Label.{u}) → Label.{u}}
    (hcl : ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
      ((I α).not_univ_le 1)).MarkedClosed 2 Mk κ)
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
        ((I α).not_univ_le 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).markedLayer 2
      Mk κ hS).rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3 ∨ c = rc α 4) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ¬ ∃ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).markedLayer 2
        Mk κ hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ s)) ≤
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).markedLayer 2
        Mk κ hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ (rc α 3))) := by
  rintro ⟨s, hsc, hread⟩
  exact (isMixedSite_appendFullCells (α := α) (M₁ := M₁) (rr := rr)).not_exists_reading
    (Scheme.markedEntry_mem hMk)
    (Scheme.exists_leaf_eq (Mk := Mk) (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_markedLayer hcl) hq (htop_castAdd htop) ⟨_, hs_castAdd hsc, hread⟩

/-- **No canonical field layer over the seed reads `o'` at its tops**: over any layer of cells of
full scope and grade `1` over the amalgam of the input with itself, in the canonical field layer
at grade `2`. -/
theorem not_exists_reading_fieldLayer
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
        ((I α).not_univ_le 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
      hS).rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3 ∨ c = rc α 4) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ¬ ∃ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ s)) ≤
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ (rc α 3))) := by
  rintro ⟨s, hsc, hread⟩
  exact (isMixedSite_appendFullCells (α := α) (M₁ := M₁) (rr := rr)).not_exists_reading_of_eq
    (fun i ↦ Scheme.catalogueEntry_mem i)
    (Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_of_le (fun _ _ ↦ le_top) fun a ha ↦ Scheme.exists_catalogueEntry_eq ha)
    (Scheme.fieldRow_eq_sheetRow fun _ ↦ ⊤) hq (htop_castAdd htop) ⟨_, hs_castAdd hsc, hread⟩

end Completion

/-- **The canonical completion at the arity one of the seed does not read `o'` at its tops**
(`Seed.fieldLayerOne`, the scheme of the completion `Seed.completionBelowFullGradeOne`): every
lawful labelling `⊤` at `o`, `r`, `o'`, `r'` labels `⊤` a cell of full scope and grade `2` reading
`o'` strictly below each of `y`, `z`, `o`, `r`. -/
theorem not_exists_reading_fieldLayerOne {q : Fin (I α).fieldLayerOne.card → Label.{u}}
    (hq : (I α).fieldLayerOne.rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3 ∨ c = rc α 4) →
      q (Fin.castAdd _ (Fin.castAdd _ c)) = ⊤) :
    ¬ ∃ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ s)) ≤
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) :=
  not_exists_reading_fieldLayer (M₁ := ((I α).amalgam.toScheme.catalogue 1).card)
    (rr := fun i ↦ (I α).amalgam.toScheme.fieldRow 1 ((I α).amalgam.toScheme.catalogueEntry 1 i))
    (hS := (I α).not_univ_two_le_lowerFieldLayer) hq htop

end MixedSeed

end VaughtConjecture

end

-- VaughtConjecture.Expansion.BlockResidualLosses
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapDetermination
-- import VaughtConjecture.Expansion.Losses

/-!
# (R2) at the countable block stages, and the losses under it

Roadmap, Layer 3 ((R2) of the table of 3.4) and Layer 5 (the countable losses); semantic contract,
item 8.

(R2) (`Realization.ResidualReceiving`) is stated at every limit stage and at every universe level,
and its reduction to cutoff determination
(`Realization.residualReceiving_of_cutoffDetermination`) assumes (R1) for every model at every
limit stage, which the library's (R1) for models, `Expansion.FiniteCutReceiving` (limit stages
below `ω₁`, universe `0`), does not give.  The count uses (R2) only through the residual
comparison of two model expansions to a block stage `λ_ξ`, `ξ < ω₁`
(`ModelExpansion.nonempty_equiv_of_hasTerminalProperty`).  This file states the form it uses and
derives it with (R1) in the library's form.

* **(R2) at the countable block stages** (`Realization.BlockResidualReceiving`): (R2) restricted to
  models at the stages `blockStage ξ`, `ξ < ω₁`, universe `0`.  It follows from (R2)
  (`Realization.ResidualReceiving.blockResidualReceiving`), and from (R1) in the library's form
  together with the separated pinned extension property at those stages
  (`Realization.blockResidualReceiving_of_hasSeparatedPinnedExtensions`, compiled in this
  repository): (R1) is used for one model at a time
  (`Realization.exists_covers_snoc_of_hasSeparatedPinnedExtensions`).
* **The residual comparison under it** (`Realization.nonempty_equiv_of_blockResidual`), and **the
  countable losses** with it in place of (R2)
  (`Expansion.expansionDomain_loss_countable_of_blockResidual`, through
  `ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_blockResidual` and
  `Expansion.subsingleton_classes_of_property_of_blockResidual`), conditional on (R1), the
  continuation criterion, (R2) at the countable block stages and (R3), each still to be proved.
  Since (R2) gives its block form, these hypotheses are weaker than or equal to those of
  `Expansion.expansionDomain_loss_countable`; the statements with (R2) are kept.

So for the count, (R2) reduces to the separated pinned extension property at the countable block
stages, with (R1) in the library's form
(`Expansion.expansionDomain_loss_countable_of_hasSeparatedPinnedExtensions`).  The separated
pinned extension property is false at every stage
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`), so the statements through it have a
false hypothesis; the statements through (R2) at the countable block stages stand.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage

namespace Realization

/-- **(R2) at the countable block stages**: in a model at a block stage `λ_ξ`, `ξ < ω₁`, with no
cover that is a globally rigid core and with top-grade supremum `K`, over every cover `c` of a
stage type `t`, every one-point coface of `t` of top grade at most `K` is the type of `c` extended
by one point.  Still to be proved. -/
structure BlockResidualReceiving : Prop where
  /-- Over every cover, every one-point coface of top grade at most `K` is received exactly. -/
  exists_covers ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ ⦃R : Realization.{0, w} (blockStage ξ) M⦄ ⦃K : ℕ⦄ :
    ξ < ω₁ → R.IsModel →
      (¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M), R.Covers p c ∧
        R.IsGloballyRigidCore c) →
      R.topGradeSup = K → ∀ ⦃n : ℕ⦄ (t : StageType.{0} (blockStage ξ) n) (c : Fin n → M),
        R.Covers t c → ∀ D ∈ t.cofaces, D.topGrade ≤ K → ∃ y : M, R.Covers D (Fin.snoc c y)

/-- **(R2) gives (R2) at the countable block stages.** -/
theorem ResidualReceiving.blockResidualReceiving (h : ResidualReceiving.{0, w}) :
    BlockResidualReceiving.{w} where
  exists_covers ξ _ _ _ _ hR hcore hK _ t c hc D hD hDK :=
    h.exists_covers (isSuccLimit_blockStage ξ) hR hcore hK t c hc D hD hDK

/-- **(R2) at the countable block stages from (R1) and separated pinned extensions**: (R1) in the
library's form (every model at a countable limit stage, universe `0`) and the separated pinned
extension property at every countable block stage.  The second hypothesis is false
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`). -/
theorem blockResidualReceiving_of_hasSeparatedPinnedExtensions
    (hrec : Expansion.FiniteCutReceiving.{w})
    (hsep : ∀ ξ : Ordinal.{0}, ξ < ω₁ → StageType.HasSeparatedPinnedExtensions (blockStage ξ)) :
    BlockResidualReceiving.{w} where
  exists_covers ξ _ R _ hξ hR hcore hK _ _ _ hc _ hD hDK :=
    exists_covers_snoc_of_hasSeparatedPinnedExtensions (isSuccLimit_blockStage ξ) hR
      (hrec.receive (isSuccLimit_blockStage ξ) (blockStage_lt_omega_one hξ) R hR) (hsep ξ hξ)
      hcore hK hc hD hDK

section Comparison

variable {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]
  [Countable M] [Countable N] {ξ : Ordinal.{0}}

omit [baseLanguage.{0}.Structure M] [Countable M] in
/-- Under (R2) at the countable block stages, a residual model at a countable block stage has exact
receiving of the legal stage types of top grade at most `K`. -/
private theorem exactReceivingWithin_of_blockResidual (hres : BlockResidualReceiving.{w})
    (hξ : ξ < ω₁) {R : Realization.{0, w} (blockStage ξ) M} (hR : R.IsModel)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) :
    R.ExactReceivingWithin fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K} :=
  .of_one_point hR.isConsistent
    (fun _ _ _ _ _ hD hf ↦ StageType.isLegal_and_topGrade_le_of_restrictFace hD hf)
    fun _ t c hc D hD hDt ↦
      let ⟨y, hy⟩ := hres.exists_covers hξ hR hcore hK t c hc D ⟨hD.1, hDt⟩ hD.2
      ⟨Fin.snoc c y, hy, Fin.snoc_comp_castSucc⟩

/-- **The residual comparison at a countable block stage**, under (R2) at the countable block
stages: two expansions of countable base structures at `λ_ξ`, `ξ < ω₁`, with no cover that is a
globally rigid core and with the same top-grade supremum `K`, have isomorphic base structures. -/
theorem nonempty_equiv_of_blockResidual (hres : BlockResidualReceiving.{w}) (hξ : ξ < ω₁)
    {R : Realization.{0, w} (blockStage ξ) M} {R' : Realization.{0, w} (blockStage ξ) N}
    (he : R.IsExpansionOf) (he' : R'.IsExpansionOf)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    (hcore' : ¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → N), R'.Covers p c ∧
      R'.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) (hK' : R'.topGradeSup = K) :
    Nonempty (M ≃[baseLanguage.{0}] N) := by
  obtain ⟨p, hp⟩ := he.isModel.exists_covers_zero
  obtain ⟨p', hp'⟩ := he'.isModel.exists_covers_zero
  exact nonempty_equiv_of_exactReceivingWithin (A := fun _ ↦ {D | D.IsLegal ∧ D.topGrade ≤ K})
    he he' (fun _ _ _ hs ↦ he.isModel.isLegal_and_topGrade_le hK hs)
    (fun _ _ _ hs ↦ he'.isModel.isLegal_and_topGrade_le hK' hs)
    (exactReceivingWithin_of_blockResidual hres hξ he.isModel hcore hK)
    (exactReceivingWithin_of_blockResidual hres hξ he'.isModel hcore' hK') hp
    (StageType.eq_of_zero p' p ▸ hp')

end Comparison

end Realization

/-- **Two model expansions sharing a terminal property have isomorphic base structures**, for
countable carriers at `λ_ξ` with `ξ < ω₁`, conditional on (R1) (`hrec`), (R2) at the countable
block stages (`hres`) and (R3) (`hhol`), each still to be proved. -/
theorem ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_blockResidual {M N : Type w}
    [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] [Countable M] [Countable N]
    (hrec : Expansion.FiniteCutReceiving.{w}) (hres : Realization.BlockResidualReceiving.{w})
    (hhol : Realization.HollowReceiving.{0, w} Realization.IsCoverHollowAtBlock)
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁)
    {P : TerminalProperty ξ} (e : ModelExpansion M (blockStage ξ))
    (e' : ModelExpansion N (blockStage ξ)) (h : e.1.HasTerminalProperty P)
    (h' : e'.1.HasTerminalProperty P) : Nonempty (M ≃[baseLanguage.{0}] N) := by
  have hα := isSuccLimit_blockStage ξ
  have hr {K : Type w} (R : Realization.{0, w} (blockStage ξ) K) :=
    hrec.finiteExtensionReceiving.receive hα (blockStage_lt_omega_one hξ) R
  rcases P with ⟨_, p⟩ | K | ⟨⟩
  · obtain ⟨x, hx, hcx⟩ := h
    obtain ⟨y, hy, hcy⟩ := h'
    exact Realization.nonempty_equiv_of_isGloballyRigidCore hα e.2 e'.2 (hr _ e.2.isModel)
      (hr _ e'.2.isModel) hx hy hcx hcy
  · exact Realization.nonempty_equiv_of_blockResidual hres hξ e.2 e'.2 h.1 h'.1 h.2 h'.2
  · exact Realization.nonempty_equiv_of_hollow hhol hα e.2 e'.2 ⟨ξ, rfl, h.1⟩ ⟨ξ, rfl, h'.1⟩ h.2
      h'.2

namespace Expansion

open Realization

/-- **At most one class per terminal property**, conditional on (R1) (`hrec`), (R2) at the
countable block stages (`hres`) and (R3) (`hhol`), each still to be proved. -/
theorem subsingleton_classes_of_property_of_blockResidual (hrec : FiniteCutReceiving.{0})
    (hres : BlockResidualReceiving.{0}) (hhol : HollowReceiving.{0, 0} IsCoverHollowAtBlock)
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) (P : TerminalProperty ξ) :
    {q : Quotient (isoSetoid densitySentence.{0}) | ∃ (c : ModelsOf densitySentence.{0})
      (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)),
        Quotient.mk _ c = q ∧ e.1.HasTerminalProperty P}.Subsingleton := by
  rintro _ ⟨c, e, rfl, h⟩ _ ⟨c', e', rfl, h'⟩
  obtain ⟨i⟩ := @ModelExpansion.nonempty_equiv_of_hasTerminalProperty_of_blockResidual ℕ ℕ
    c.1.toStructure c'.1.toStructure _ _ hrec hres hhol ξ hξ P e e' h h'
  exact Quotient.sound (isoSetoid_r_iff.mpr ⟨i⟩)

/-- **The successor losses of the expansion domains are countable**, conditional on (R1)
(`hrec`), the continuation criterion (`hcont`), (R2) at the countable block stages (`hres`) and
(R3) (`hhol`), each still to be proved. -/
theorem expansionDomain_loss_countable_of_blockResidual (hrec : FiniteCutReceiving.{0})
    (hcont : ContinuationCriterion.{0}) (hres : BlockResidualReceiving.{0})
    (hhol : HollowReceiving.{0, 0} IsCoverHollowAtBlock) :
    ∀ ξ < ω₁, (expansionDomain ξ \ expansionDomain (ξ + 1)).Countable := by
  intro ξ hξ
  have := countable_terminalProperty hξ
  refine Counting.countable_of_subsingleton_cover _
    (subsingleton_classes_of_property_of_blockResidual hrec hres hhol hξ) fun q hq ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  let := c.1.toStructure
  obtain ⟨e⟩ := (mem_expansionDomain_iff c).mp hq.1
  obtain ⟨P, hP⟩ :=
    e.1.exists_hasTerminalProperty hcont hξ e.2.isModel (e.isTerminalAt_of_mem_loss hq)
  exact Set.mem_iUnion.mpr ⟨P, c, e, rfl, hP⟩

/-- **The successor losses are countable, with (R2) replaced by separated pinned extensions**:
conditional on (R1) (`hrec`), the continuation criterion (`hcont`), the separated pinned extension
property at every countable block stage (`hsep`) and (R3) (`hhol`), each still to be proved. -/
theorem expansionDomain_loss_countable_of_hasSeparatedPinnedExtensions
    (hrec : FiniteCutReceiving.{0}) (hcont : ContinuationCriterion.{0})
    (hsep : ∀ ξ : Ordinal.{0}, ξ < ω₁ → StageType.HasSeparatedPinnedExtensions (blockStage ξ))
    (hhol : HollowReceiving.{0, 0} IsCoverHollowAtBlock) :
    ∀ ξ < ω₁, (expansionDomain ξ \ expansionDomain (ξ + 1)).Countable :=
  expansionDomain_loss_countable_of_blockResidual hrec hcont
    (blockResidualReceiving_of_hasSeparatedPinnedExtensions hrec hsep) hhol

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapSeparatedInstance
-- import VaughtConjecture.Expansion.BlockResidualLosses

/-!
# Reading each new top through a private top

Roadmap, Layer 3 ((R2) of the table of 3.4); the source-gap contexts of
`VaughtConjecture.Continuation.SourceGapContext`.

Separation through the lost top alone is refuted
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`).  This file states the variant in which
each new top is read through a private top chosen with it, the hypothesis of the compiled
`StageType.isDeterminedWithin_receivingFamily_of_forall_rowAt_le`.

**Reading each new top** (`StageType.ReadsEachNewTop`).  A one-point coface `D'` of `t'` reads
each new top along `h` when for every new cell `x` of `D'` visible through `h` followed by the new
point and labelled `⊤` there are two cells `w` and `s` of `t'` labelled `⊤`, with `s` and `x` of
grade at most that of `w`, such that every cell of `D'` of graded index `(univ, grade w)` reads `x`
at least as (the cell of `D'` at) `s`.

**The reading pinned extension property** (`StageType.HasReadingPinnedExtensions α`; status:
defined, open).  The quantifier order is: for every legal source-gap context `t'` of grade `K`
along `h` (with its lost point, owner and lost top), every face `t` of `t'` along `h`, and every
legal one-point coface `d` of `t` of top grade at most `K`, there is **one** legal one-point coface
`D'` of `t'` with face `d` along `h` followed by the new point that reads each new top; the pair of
private cells `(w, s)` may depend on the new top `x` (and on `D'`), and the reading is asked at
every cell of graded index `(univ, grade w)`.  No cutoff and no labelling enter: the cutoff is
chosen afterwards, above the labels of `D'` other than `⊤`.

**From it** (compiled in this repository):
* cutoff determination for source-gap contexts
  (`Realization.cutoffDetermination_isSourceGapContext_of_reading`), from the property at every
  limit stage;
* exact one-point residual receiving in one model from (R1) for that model and the property at its
  stage (`Realization.exists_covers_snoc_of_hasReadingPinnedExtensions`);
* (R2) from (R1) for every model at every limit stage and the property at every limit stage
  (`Realization.residualReceiving_of_hasReadingPinnedExtensions`), and (R2) at the countable block
  stages from (R1) in the library's form and the property at the countable block stages
  (`Realization.blockResidualReceiving_of_hasReadingPinnedExtensions`).

**Separation through the lost top is a special case**
(`StageType.SeparatesThrough.readsEachNewTop`): with the owner as `w` and the lost top as `s`.
So the separated instance (`SeparatedInstance.exists_separatesThrough`) gives the conclusion of the
property at its input (`SeparatedInstance.exists_readsEachNewTop`).  At the input refuting
separation through the lost top, `SeparationObstruction.T α` with itself as donor, the conclusion
holds too, with a different choice of private top for each new top
(`ReadingInstance.exists_readsEachNewTop_T`, in
`VaughtConjecture.Continuation.SourceGapReadingInstance`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- A one-point coface `D'` of `t'` (with `hD'` its face along the initial segment) **reads each
new top along `h`**: for every new cell `x` visible through `h` followed by the new point and
labelled `⊤` there are cells `w` and `s` of `t'` labelled `⊤`, with `s` and `x` of grade at most
that of `w`, such that every cell of `D'` of graded index `(univ, grade w)` reads `x` at least as
the cell at `s`. -/
def ReadsEachNewTop {t' : StageType.{u} α k} {D' : StageType.{u} α (k + 1)}
    (hD' : restrictFace Fin.castSuccEmb D' = some t') (h : Fin n ↪ Fin k) : Prop :=
  ∀ x ∈ D'.visibleCells (extendByLast h), Fin.last k ∈ D'.toCellScheme.scope x →
    D'.label x = ⊤ → ∃ w s : Fin t'.card, t'.label w = ⊤ ∧ t'.label s = ⊤ ∧
      t'.toCellScheme.grade s ≤ t'.toCellScheme.grade w ∧
      D'.toCellScheme.grade x ≤ t'.toCellScheme.grade w ∧
      ∀ u, D'.toCellScheme.gradedIndex u = (univ, t'.toCellScheme.grade w) →
        D'.rowAt u (faceCell hD' s) ≤ D'.rowAt u x

variable (α) in
/-- The **reading pinned extension property** at stage `α`: for every legal source-gap context
`t'` of grade `K` along `h`, every face `t` of `t'` along `h`, and every legal one-point coface `d`
of `t` of top grade at most `K`, one legal one-point coface `D'` of `t'` has face `d` along `h`
followed by the new point and reads each new top along `h` (`StageType.ReadsEachNewTop`).
Defined; open. -/
def HasReadingPinnedExtensions : Prop :=
  ∀ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (l : Fin k) (o r : Fin t'.card),
    t'.IsLegal → t'.IsSourceGapContextAt K h l o r → ∀ t : StageType.{u} α n,
      restrictFace h t' = some t → ∀ d ∈ t.cofaces, d.topGrade ≤ K →
        ∃ (D' : StageType.{u} α (k + 1)) (hD' : D' ∈ t'.cofaces),
          restrictFace (extendByLast h) D' = some d ∧ ReadsEachNewTop hD'.2 h

/-- **Determination over a coface reading each new top**: at a cutoff above every label of `D'`
other than `⊤`, the face along `h` followed by the new point is determined. -/
theorem ReadsEachNewTop.isDeterminedWithin {t' : StageType.{u} α k}
    {D' : StageType.{u} α (k + 1)} (hD' : D' ∈ t'.cofaces) {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (hD'd : restrictFace (extendByLast h) D' = some d)
    (hread : ReadsEachNewTop hD'.2 h) {δ : Ordinal.{u}}
    (hδ : ∀ j, D'.label j ≠ ⊤ → D'.label j < (δ : Label.{u})) :
    IsDeterminedWithin (receivingFamily D' δ) t' h d := by
  refine isDeterminedWithin_receivingFamily_of_forall_rowAt_le hD'.1 hD'.2 hD'd
    (fun x hx hxl hxt ↦ ?_) hδ
  obtain ⟨w, s, hw, hs, hsw, hxw, hu⟩ := hread x hx hxl hxt
  refine ⟨faceCell hD'.2 w, faceCell hD'.2 s, last_notMem_scope_faceCell _ _,
    last_notMem_scope_faceCell _ _, by rw [label_faceCell, hw], by rw [label_faceCell, hs], ?_,
    ?_, ?_⟩
  · rw [grade_faceCell, grade_faceCell]; exact hsw
  · rw [grade_faceCell]; exact hxw
  · intro u hu'
    rw [grade_faceCell] at hu'
    exact hu u hu'

/-- **Separation through the lost top reads each new top**, with the owner as the grade witness
and the lost top as the cell read. -/
theorem SeparatesThrough.readsEachNewTop {K : ℕ} {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {l : Fin k} {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K h l o r)
    {D' : StageType.{u} α (k + 1)} (hD' : restrictFace Fin.castSuccEmb D' = some t')
    {d : StageType.{u} α (n + 1)} (hdK : d.topGrade ≤ K)
    (hD'd : restrictFace (extendByLast h) D' = some d) (hsep : SeparatesThrough hD' h K r) :
    ReadsEachNewTop hD' h := by
  intro x hx hxl hxt
  refine ⟨o, r, hs.label_owner, hs.label_lost, ?_, ?_, ?_⟩
  · rw [hs.grade_owner, ← hs.topGrade_eq]
    exact grade_le_topGrade hs.label_lost
  · obtain ⟨y, rfl⟩ := D'.toScheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hD'd) hx
    have hy : d.label y = ⊤ := (label_faceCell hD'd y).symm.trans hxt
    rw [hs.grade_owner]
    exact ((D'.toScheme.grade_faceCell _ y).trans_le (grade_le_topGrade hy)).trans hdK
  · intro u hu
    rw [hs.grade_owner] at hu
    exact hsep x hx hxl hxt u hu

end StageType

namespace Realization

variable {α : Ordinal.{u}} {M : Type w} {R : Realization.{u, w} α M} {n : ℕ}

/-- **Cutoff determination for source-gap contexts from reading pinned extensions** at every limit
stage. -/
theorem cutoffDetermination_isSourceGapContext_of_reading
    (hread : ∀ ⦃α : Ordinal.{u}⦄, Order.IsSuccLimit α → StageType.HasReadingPinnedExtensions α) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h where
  exists_coface _ _ _ _ t' h hα ht' hP t ht d hd hdK := by
    obtain ⟨l, o, r, hs⟩ := hP
    obtain ⟨D', hD', hD'd, hrd⟩ := hread hα t' h l o r ht' hs t ht d hd hdK
    obtain ⟨δ, hδα, hδ⟩ := D'.exists_lt_forall_label_lt hα
    exact ⟨D', hD', δ, isPermittedCutoff_iff.mpr ⟨δ, hδα, rfl⟩, hrd.isDeterminedWithin hD' hD'd hδ⟩

/-- **Exact residual receiving in one model from reading pinned extensions at its stage**, with
(R1) for that model only. -/
theorem exists_covers_snoc_of_hasReadingPinnedExtensions (hα : Order.IsSuccLimit α)
    (hR : R.IsModel) (hrec : R.HasFiniteCutReceiving)
    (hread : StageType.HasReadingPinnedExtensions α)
    (hcore : ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M), R.Covers p c ∧
      R.IsGloballyRigidCore c)
    {K : ℕ} (hK : R.topGradeSup = K) {t : StageType.{u} α n} {c : Fin n → M} (hc : R.Covers t c)
    {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces) (hdK : d.topGrade ≤ K) :
    ∃ y : M, R.Covers d (Fin.snoc c y) := by
  obtain ⟨k, t', c', e, hc', hcc', -, o, r, hs⟩ :=
    exists_covers_isSourceGapContextAt hα hR hcore hK hc
  obtain ⟨D', hD', hD'd, hrd⟩ := hread t' _ _ o r (hR.isLegal _ _ hc'.eval_eq) hs t
    (restrictFace_of_covers hR.isConsistent hc hc' hcc') d hd hdK
  obtain ⟨δ, hδα, hδ⟩ := D'.exists_lt_forall_label_lt hα
  rw [← hcc']
  exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
    (hrec.realizesOver_receivingFamily hc' hD' (isPermittedCutoff_iff.mpr ⟨δ, hδα, rfl⟩))
    (hrd.isDeterminedWithin hD' hD'd hδ)

/-- **(R2) from (R1) and reading pinned extensions**, both at every limit stage. -/
theorem residualReceiving_of_hasReadingPinnedExtensions
    (hrec : ∀ ⦃α : Ordinal.{u}⦄ ⦃M : Type w⦄ ⦃R : Realization.{u, w} α M⦄,
      Order.IsSuccLimit α → R.IsModel → R.HasFiniteCutReceiving)
    (hread : ∀ ⦃α : Ordinal.{u}⦄, Order.IsSuccLimit α → StageType.HasReadingPinnedExtensions α) :
    ResidualReceiving.{u, w} :=
  residualReceiving_of_cutoffDetermination_isSourceGapContext hrec
    (cutoffDetermination_isSourceGapContext_of_reading hread)

open Ordinal in
/-- **(R2) at the countable block stages from (R1) in the library's form and reading pinned
extensions at the countable block stages.** -/
theorem blockResidualReceiving_of_hasReadingPinnedExtensions
    (hrec : Expansion.FiniteCutReceiving.{w})
    (hread : ∀ ξ : Ordinal.{0}, ξ < ω₁ → StageType.HasReadingPinnedExtensions (blockStage ξ)) :
    BlockResidualReceiving.{w} where
  exists_covers ξ _ R _ hξ hR hcore hK _ _ _ hc _ hD hDK :=
    exists_covers_snoc_of_hasReadingPinnedExtensions (isSuccLimit_blockStage ξ) hR
      (hrec.receive (isSuccLimit_blockStage ξ) (blockStage_lt_omega_one hξ) R hR) (hread ξ hξ)
      hcore hK hc hD hDK

end Realization

namespace SeparatedInstance

/-- The separated instance reads each new top. -/
theorem exists_readsEachNewTop (α : Ordinal.{u}) {r : Fin (context α).card}
    (hr : StageType.faceCell (restrictFace_context α) r = cellD α 0) :
    ∃ (D' : StageType.{u} α 2) (hD' : D' ∈ (context α).cofaces),
      StageType.restrictFace (extendByLast emptyRoot) D' = some (donor α) ∧
        StageType.ReadsEachNewTop hD'.2 emptyRoot := by
  obtain ⟨o, ho⟩ := StageType.exists_faceCell_eq_of_last_notMem (restrictFace_context α)
    (s := cellD α 1) (by
      -- the scope of the cell `1` of the display is `{0}`
      change Fin.last 1 ∉ cells.scope 1
      decide)
  exact ⟨D α, ⟨isLegal_D α, restrictFace_context α⟩, restrictFace_donor α,
    (separatesThrough_D α hr).readsEachNewTop (isSourceGapContextAt_context α ho hr)
      (restrictFace_context α) (topGrade_donor_le α) (restrictFace_donor α)⟩

end SeparatedInstance

end VaughtConjecture

end
