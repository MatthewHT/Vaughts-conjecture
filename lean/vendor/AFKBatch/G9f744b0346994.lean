-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G000132e42d700
import AFKBatch.G3b71da7504669
import VaughtConjecture.Extension.MultiLayerStep
import Mathlib.Tactic.FinCases
import AFKBatch.G6559a69895415
import AFKBatch.Gc07a484e1bf61
import AFKBatch.Gede2e8602cda1
import AFKBatch.G2fbf0719f4b32


-- VaughtConjecture.Extension.CaseSplitCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TwoFaceLiftCounterexample
-- import VaughtConjecture.Extension.TwoFaceLiftExists

/-!
# A legal seed outside the case split `2FL(j) ∨ DeadAt j`, with its completion

Roadmap, Layer 3, 3.1, (R6), checkpoints 2.6 and 2.7 (the recursion on the grade; here a legal
seed for which neither per-seed hypothesis of the library holds at the grade `2`, and its
completion through the existential two-face lift); semantic contract, items 2–4.

The step of the tower from the grade `j` to `j + 1` is proved under the two-face lift `2FL(j)`
(`Seed.towerInvariant_succ`) and when the old cells of the grade `j + 1` are dead
(`Seed.towerInvariant_succ_of_dead`); its hypothesis, stated exactly, is the existential two-face
lift `2FL∃(j)` (`Seed.towerInvariant_succ_iff_twoFaceLiftExists`, for `j ≤ m` and under the
invariant at `j`; module `VaughtConjecture.Extension.TwoFaceLiftExists`).  This module shows that
the case split `2FL(j) ∨ Seed.DeadAt j` at the grades `2 ≤ j < m` does not cover every legal seed,
at every stage (`not_forall_twoFaceLift_or_deadAt`), and that the completion below the full grade
of the seed exhibited exists (`nonempty_completionBelowFullGrade_seed5`): the case split is refuted
as a statement of coverage, the completion is not.

**The legal type `T5`** (`T5`, `isLegal_T5`).  The scheme on four points has the cells of the type
`T4` of the module `VaughtConjecture.Extension.TwoFaceLiftCounterexample` (the interval plan and
one cell at every graded face of grade at most `3`, nineteen cells), and `T5` is it with the apex
added (`StageType.addApex`).  The *live* cells are those of `T4` (the cells of grade `1` whose scope
contains the point `3`, and the cell at `(univ, 2)`) together with the cells of grade `3` at
`{0, 1, 2}` and at `univ`; the other cells are *dead*.  The row of a dead cell is `⊥`; a live cell
of grade at most `2` reads as in `T4` (the live cells of grade `1` at the ordinal `1`, the live
cell of grade `2` at `ω + 2`, the dead cells at `⊥`); a live cell of grade `3` reads every live
cell below it at the ordinal `3`.

**The lawful labellings** (`isLawfulBelow_iff`).  Below every pair, the lawful labellings are the
restrictions of `labelling A F G`: `⊥` at the dead cells and `A`, `F`, `G` at the live cells of
grade `1`, `2`, `3`, for `A`, `F`, `G` self-visible at `1`, `2`, `3` with `G ≤ A` and `G ≤ F`.  The
coupling `G ≤ A`, `G ≤ F` is forced by locality at the cell at `(univ, 3)`, whose row reads every
live cell at one value.  Sufficiency uses at a live cell of grade `3` the top shifter with the
suppressor `G` up to the grade `3`, and at the live cell of grade `2` the *strip shifter* of `A`
(`TwoFaceLiftCounterexample.stripShifter`), which sends the natural numbers to the *strip* of `A`,
the labels `visibilityReplace 2 i A` for `i = 0, 1, 2`.  Every pair lifts capped to every larger
one (`cappedLift_all`), so `T5` is legal.

**The seed** (`seed5`).  The seed of `T5` with itself over its face `{0, 1, 2}`
(`Seed.ofCoatoms`) has coatoms `C = {0, 1, 2, 3}` and `D = {0, 1, 2, 4}` and common face
`E = {0, 1, 2}`, which carries one live cell, at `({0, 1, 2}, 3)`.  The labellings of the amalgam
used are read off graded indices (`tripleLabelling A_C F_C A_D F_D G`, lawful below both coatoms at
the grade `3` when `G` is at most each other parameter, `isLawfulBelow_tripleLabelling`).  The
statements are proved for every seed on five points whose two coatom types are `T5`
(`I.left = T5 α`, `I.right = T5 α`) and specialized to `seed5` by `rfl`.

**Neither per-seed hypothesis holds at the grade `2`.**

* `2FL(2)` fails (`not_twoFaceLift_two_of`, `not_twoFaceLift_two`): with `G = ⊥` the labellings
  `tripleLabelling` are the labellings `pairLabelling` of `T4`, and the argument for `T4`
  (`TwoFaceLiftCounterexample.not_twoFaceLift_two_of_isLawfulBelow_pairLabelling`), through the
  strip of a label at the grade `1`, applies verbatim.
* The old cells of the grade `3` are not dead (`not_deadAt_two`): `tripleLabelling ⊤ ⊤ ⊤ ⊤ ⊤` is
  lawful below `(C, 3)` and is `⊤` at the cell at `({0, 1, 2, 3}, 3)`.

So `2FL(2) ∨ Seed.DeadAt 2` fails for `seed5` (`not_twoFaceLift_or_deadAt`).

**The completion exists** (`raisedUnionFill_two`, `twoFaceLiftExists_two`, `towerInvariant_three`,
`nonempty_completionBelowFullGrade_of`, `nonempty_completionBelowFullGrade_seed5`).  The raised
union fill (`Seed.RaisedUnionFill`) holds at the grade `2`.  Let `a` be a labelling lawful below
both coatoms, `h` a positive cap self-visible at `3`, and `w_C` lawful below `(C, 3)` agreeing with
`a` capped at `h`; let `G_C` be the label of `w_C` at the cell of the common face of grade `3`.  The
cap is `c = max h G_C`: every cell of `C` where `a` reaches `h` is live, so `w_C` is at least `G_C`
there by the coupling on `C`.  A labelling `V` lawful below `(D, 2)` that agrees with `a` *raised to
`⊤` above `h`* (`Label.raise`: `⊤` where `a ≥ h`, and `a` elsewhere) capped at `c` is at least
`G_C` at the live cells of `D`: above the cap by the raising, and below it because `a` is at least
its label at the cell of the common face there, and that label is then `G_C`.  So `V` with `G_C`
at the live cells of grade `3` is lawful below `(D, 3)`.  With the invariant at the grade `2` this
gives `2FL∃(2)` (`Seed.twoFaceLiftExists_of_raisedUnionFill`), the step to the grade `3`, and the
completion.  So `2FL∃(2)` holds where `2FL(2)` and deadness both fail
(`twoFaceLiftExists_and_not_twoFaceLift_or_deadAt`); it holds also for the seed of `T4` with
itself, by deadness (`twoFaceLiftExists_two_seed4`).

The argument needs the coupling on `C`, which bounds `w_C` below by `G_C` where `a` reaches the
cap.  Without it `2FL∃(2)` can fail: for the seed whose first coatom type couples the parameter of
grade `3` to `F` only, and whose second is `T5`, it fails
(`TwoFaceLiftExistsCounterexample.not_twoFaceLiftExists_two_seedL`, module
`VaughtConjecture.Extension.TwoFaceLiftExistsCounterexample`).

## Placement

Checkpoints 2.6 and 2.7 of the completion of the coatom extension construction
(`roadmap/README.md`, Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.CaseSplitCounterexample

open Finset Label CellScheme
open Ordinal hiding univ
open TwoFaceLiftCounterexample (cellScope cellGrade cells v1 v2 gradedIndex_cells
  gradedIndex_injective complete_below mem_below_of_le stripShifter isWitness_stripShifter
  stripShifter_bot stripShifter_v1 stripShifter_v2 liveC liveD pairKind pairLabelling)

/-! ### The scheme on four points -/

/-- The live cells: grade `1` through the point `3`, `(univ, 2)`, and the cells of grade `3` at
`{0, 1, 2}` and `univ`. -/
def live : Fin 19 → Bool :=
  ![false, false, false, true, false, false, true, false, true, true,
    false, false, false, false, false, true, true, false, true]

/-- The row value of the live cells of grade `3`: the ordinal `3`. -/
noncomputable abbrev v3 : Label.{u} := gridPoint 3 0

/-- The labelling with `⊥` at the dead cells, `A` at the live cells of grade `1`, `F` at the
live cell of grade `2`, and `G` at the live cells of grade `3`. -/
noncomputable def labelling (A F G : Label.{u}) (d : Fin 19) : Label.{u} :=
  if live d = true then (if cellGrade d = 1 then A else if cellGrade d = 2 then F else G) else ⊥

/-- The rows: a live cell of grade at most `2` reads the live cells of grade `1` at `v1` and the
other live cells at `v2`; a live cell of grade `3` reads every live cell at `v3`; every other
entry is `⊥`. -/
noncomputable def rows : cells.Rows.{u} :=
  ⟨fun s t ↦ if live s = true ∧ live t.1 = true then
    (if cellGrade s = 3 then v3 else if cellGrade t.1 = 1 then v1 else v2) else ⊥⟩

/-- The scheme on four points. -/
noncomputable def S : Scheme.{u} 4 := ⟨19, cells, rows⟩

theorem live_le_live : ∀ s d : Fin 19, live s = true → live d = true →
    cells.gradedIndex d ≤ cells.gradedIndex s →
      cellGrade d = cellGrade s ∨ (cellGrade d = 1 ∧ cellGrade s = 2) ∨ cellGrade s = 3 := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

/-- The live cells are closed upward under inclusion of scopes at the same grade. -/
theorem live_up : ∀ s t : Fin 19, live s = true → cellScope s ⊆ cellScope t →
    cellGrade s = cellGrade t → live t = true := by decide +kernel

theorem live_grade (d : Fin 19) (hd : live d = true) :
    cellGrade d = 1 ∨ cellGrade d = 2 ∨ cellGrade d = 3 := by
  revert d; decide +kernel

theorem grade_le_three (d : Fin 19) : cellGrade d ≤ 3 := by revert d; decide

/-! ### The labellings `labelling A F G` are lawful -/

theorem isSelfVisible_labelling {A F G : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (hG : IsSelfVisible 3 G) (d : Fin 19) :
    IsSelfVisible (cellGrade d) (labelling A F G d) := by
  unfold labelling
  by_cases hl : live d = true
  · rcases live_grade d hl with h | h | h
    · simp [hl, h, hA]
    · simp [hl, h, hF]
    · simp [hl, h, hG]
  · simp [hl]

private theorem le_labelling_of_live {A F G : Label.{u}} (hGA : G ≤ A) (hGF : G ≤ F)
    {d : Fin 19} (hd : live d = true) : G ≤ labelling A F G d := by
  unfold labelling
  rw [ite_eq_left hd]
  split_ifs
  · exact hGA
  · exact hGF
  · exact le_rfl

/-- **`labelling A F G` is lawful** when `A`, `F`, `G` are self-visible at `1`, `2`, `3` and
`G ≤ A`, `G ≤ F`. -/
theorem isLawful_labelling {A F G : Label.{u}} (hA : IsSelfVisible 1 A) (hF : IsSelfVisible 2 F)
    (hG : IsSelfVisible 3 G) (hGA : G ≤ A) (hGF : G ≤ F) :
    rows.IsLawful (labelling A F G) where
  orderly d := isSelfVisible_labelling hA hF hG d
  locality s := by
    by_cases hs : live s = true
    · rcases live_grade s hs with hs1 | hs2 | hs3
      · -- A live cell of grade `1`: the top shifter, the suppressor `A` up to the grade `1`.
        refine ⟨constStepSuppressor 1 A, topShifter,
          isWitness_topShifter (antitone_constStepSuppressor _ _)
            (isSelfVisible_constStepSuppressor hA),
          fun d ↦ ?_⟩
        have hds : cells.gradedIndex d.1 ≤ cells.gradedIndex s := d.2
        change min (labelling A F G d.1) (labelling A F G s) =
          min (topShifter (if live s = true ∧ live d.1 = true then
            (if cellGrade s = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2) else ⊥))
            (constStepSuppressor 1 A (cellGrade d.1))
        by_cases hd : live d.1 = true
        · have hd1 : cellGrade d.1 = 1 := by
            rcases live_le_live s d.1 hs hd hds with h | ⟨_, h⟩ | h <;> omega
          rw [ite_eq_left ⟨hs, hd⟩, ite_eq_right (by omega : ¬ cellGrade s = 3),
            ite_eq_left hd1, topShifter, ite_eq_right (gridPoint_ne_bot 1 0),
            constStepSuppressor, ite_eq_left hd1.le, min_top_left]
          simp [labelling, hs, hd, hd1, hs1]
        · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
          rw [this, ite_eq_right (fun h ↦ hd h.2), topShifter, ite_eq_left rfl]
          simp
      · -- The live cell of grade `2`: the strip shifter, the suppressor `F` up to the grade `2`.
        refine ⟨constStepSuppressor 2 F, stripShifter A, isWitness_stripShifter hF, fun d ↦ ?_⟩
        have hds : cells.gradedIndex d.1 ≤ cells.gradedIndex s := d.2
        change min (labelling A F G d.1) (labelling A F G s) =
          min (stripShifter A (if live s = true ∧ live d.1 = true then
            (if cellGrade s = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2) else ⊥))
            (constStepSuppressor 2 F (cellGrade d.1))
        have hlabs : labelling A F G s = F := by simp [labelling, hs, hs2]
        rw [hlabs]
        by_cases hd : live d.1 = true
        · rw [ite_eq_left ⟨hs, hd⟩, ite_eq_right (by omega : ¬ cellGrade s = 3)]
          rcases live_le_live s d.1 hs hd hds with h | ⟨h1, _⟩ | h
          · have hd2 : cellGrade d.1 = 2 := h.trans hs2
            rw [ite_eq_right (by omega), stripShifter_v2, constStepSuppressor,
              ite_eq_left hd2.le, min_top_left]
            simp [labelling, hd, hd2]
          · rw [ite_eq_left h1, stripShifter_v1 hA, constStepSuppressor, ite_eq_left (by omega)]
            simp [labelling, hd, h1]
          · omega
        · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
          rw [this, ite_eq_right (fun h ↦ hd h.2), stripShifter_bot]
          simp
      · -- A live cell of grade `3`: the top shifter, the suppressor `G` up to the grade `3`.
        refine ⟨constStepSuppressor 3 G, topShifter,
          isWitness_topShifter (antitone_constStepSuppressor _ _)
            (isSelfVisible_constStepSuppressor hG),
          fun d ↦ ?_⟩
        change min (labelling A F G d.1) (labelling A F G s) =
          min (topShifter (if live s = true ∧ live d.1 = true then
            (if cellGrade s = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2) else ⊥))
            (constStepSuppressor 3 G (cellGrade d.1))
        have hlabs : labelling A F G s = G := by simp [labelling, hs, hs3]
        rw [hlabs]
        by_cases hd : live d.1 = true
        · rw [ite_eq_left ⟨hs, hd⟩, ite_eq_left hs3, topShifter,
            ite_eq_right (gridPoint_ne_bot 3 0), constStepSuppressor,
            ite_eq_left (grade_le_three d.1), min_top_left]
          exact min_eq_right (le_labelling_of_live hGA hGF hd)
        · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
          rw [this, ite_eq_right (fun h ↦ hd h.2), topShifter, ite_eq_left rfl]
          simp
    · have : labelling A F G s = ⊥ := by simp [labelling, hs]
      simp only [this, min_bot_right]
      exact TransformsTo.bot _ _
  availability s t hst hg := by
    refine ⟨t, rfl, ?_⟩
    by_cases hs : live s = true
    · have ht := live_up s t hs hst hg
      have hg' : cellGrade s = cellGrade t := hg
      simp [labelling, hs, ht, hg']
    · simp [labelling, hs]

/-! ### Cell facts -/

theorem labelling_dead {A F G : Label.{u}} {d : Fin 19} (hd : live d = false) :
    labelling A F G d = ⊥ := by
  simp [labelling, hd]

theorem labelling_one {A F G : Label.{u}} {d : Fin 19} (hd : live d = true)
    (hg : cellGrade d = 1) : labelling A F G d = A := by
  simp [labelling, hd, hg]

theorem labelling_two {A F G : Label.{u}} {d : Fin 19} (hd : live d = true)
    (hg : cellGrade d = 2) : labelling A F G d = F := by
  simp [labelling, hd, hg]

theorem labelling_three {A F G : Label.{u}} {d : Fin 19} (hd : live d = true)
    (hg : cellGrade d = 3) : labelling A F G d = G := by
  simp [labelling, hd, hg]

/-- Every live cell of grade `1` lies above the cell `3`, at `({3}, 1)`. -/
theorem three_le_of_grade_one : ∀ d : Fin 19, live d = true → cellGrade d = 1 →
    cells.gradedIndex 3 ≤ cells.gradedIndex d := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

/-- The only live cell of grade `2` is the cell `15`, at `(univ, 2)`. -/
theorem eq_fifteen_of_grade_two : ∀ d : Fin 19, live d = true → cellGrade d = 2 →
    d = 15 := by decide +kernel

/-- The live cells of grade `3` are the cells `16`, at `({0, 1, 2}, 3)`, and `18`, at
`(univ, 3)`. -/
theorem grade_three_cases : ∀ d : Fin 19, live d = true → cellGrade d = 3 →
    d = 16 ∨ d = 18 := by decide +kernel

theorem le_eighteen : ∀ d : Fin 19, cells.gradedIndex d ≤ cells.gradedIndex 18 := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

theorem sixteen_le_of_grade_three : ∀ d : Fin 19, live d = true → cellGrade d = 3 →
    cells.gradedIndex 16 ≤ cells.gradedIndex d := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

theorem live_cases (d : Fin 19) :
    live d = false ∨ (live d = true ∧ cellGrade d = 1) ∨ (live d = true ∧ cellGrade d = 2) ∨
      (live d = true ∧ cellGrade d = 3) := by
  revert d; decide

/-- A pair above the cell `16` and above the cell `3` or `15` is above the cell `18`. -/
theorem eighteen_mem_below {Y : Finset (Fin 4) × ℕ} (h16 : (16 : Fin 19) ∈ cells.below Y)
    (h : (3 : Fin 19) ∈ cells.below Y ∨ (15 : Fin 19) ∈ cells.below Y) :
    (18 : Fin 19) ∈ cells.below Y := by
  obtain ⟨B, k⟩ := Y
  have key : ∀ B : Finset (Fin 4), cellScope 16 ⊆ B → (cellScope 3 ⊆ B ∨ cellScope 15 ⊆ B) →
      cellScope 18 ⊆ B := by decide +kernel
  exact ⟨key B h16.1 (h.imp (fun h3 ↦ h3.1) fun h15 ↦ h15.1), h16.2⟩

/-! ### The lawful labellings below a pair -/

/-- **The lawful labellings below a pair** are the restrictions of the labellings
`labelling A F G` with `A`, `F`, `G` self-visible at `1`, `2`, `3`, `G ≤ A` and `G ≤ F`. -/
theorem isLawfulBelow_iff {Y : Finset (Fin 4) × ℕ} {x : Fin 19 → Label.{u}} :
    rows.IsLawfulBelow Y (fun d ↦ x d) ↔ ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧
      IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ A ∧ G ≤ F ∧
      ∀ d ∈ cells.below Y, x d = labelling A F G d := by
  classical
  constructor
  · intro hx
    obtain ⟨ho, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hx
    have hdead : ∀ d ∈ cells.below Y, live d = false → x d = ⊥ := by
      intro d hd hdl
      have := (hl d hd).eq_bot (d := ⟨d, cells.mem_below_gradedIndex d⟩)
        (by simp [rows, hdl])
      simpa using this
    have hloc : ∀ s ∈ cells.below Y, ∀ d, live s = true → live d = true →
        cellGrade s = 1 → cells.gradedIndex d ≤ cells.gradedIndex s → x s ≤ x d := by
      intro s hs d hsl hdl hs1 hds
      have hd1 : cellGrade d = 1 := by
        rcases live_le_live s d hsl hdl hds with h | ⟨_, h⟩ | h <;> omega
      have := (hl s hs).le_of_le (d := ⟨s, cells.mem_below_gradedIndex s⟩) (d' := ⟨d, hds⟩)
        (by simp [rows, hsl, hdl, hd1, hs1]) hds.2
      simp only [min_self] at this
      exact this.trans (min_le_left _ _)
    have havail : ∀ s t, t ∈ cells.below Y → cellScope s ⊆ cellScope t →
        cellGrade s = cellGrade t → x s ≤ x t := by
      intro s t ht hst hg
      obtain ⟨u, hu, hle⟩ := ha s t ht hst hg
      rwa [gradedIndex_injective hu] at hle
    -- Locality at the cell `18`: every live cell carries at least its label.
    have h18 : (18 : Fin 19) ∈ cells.below Y → ∀ d, live d = true → x 18 ≤ x d := by
      intro h18 d hdl
      have hl18 : live 18 = true := rfl
      have hg18 : cellGrade 18 = 3 := rfl
      have := (hl 18 h18).le_of_le (d := ⟨18, cells.mem_below_gradedIndex 18⟩)
        (d' := ⟨d, le_eighteen d⟩) (by simp [rows, hdl, hl18, hg18]) (grade_le_three d)
      simp only [min_self] at this
      exact this.trans (min_le_left _ _)
    have h1618 : (18 : Fin 19) ∈ cells.below Y → x 16 = x 18 := fun h18m ↦
      le_antisymm (havail 16 18 h18m (by decide +kernel) rfl) (h18 h18m 16 rfl)
    set A : Label.{u} := if (3 : Fin 19) ∈ cells.below Y then x 3 else ⊤ with hA_def
    set F : Label.{u} := if (15 : Fin 19) ∈ cells.below Y then x 15 else ⊤ with hF_def
    set G : Label.{u} := if (16 : Fin 19) ∈ cells.below Y then x 16 else ⊥ with hG_def
    have hA : IsSelfVisible 1 A := by
      rw [hA_def]; split_ifs with h3
      · exact ho 3 h3
      · exact isSelfVisible_top 1
    have hF : IsSelfVisible 2 F := by
      rw [hF_def]; split_ifs with h15
      · exact ho 15 h15
      · exact isSelfVisible_top 2
    have hG : IsSelfVisible 3 G := by
      rw [hG_def]; split_ifs with h16
      · exact ho 16 h16
      · exact isSelfVisible_bot 3
    have hGA : G ≤ A := by
      rw [hG_def, hA_def]
      split_ifs with h16 h3
      · have h18m := eighteen_mem_below h16 (.inl h3)
        rw [h1618 h18m]; exact h18 h18m 3 rfl
      · exact le_top
      · exact bot_le
      · exact bot_le
    have hGF : G ≤ F := by
      rw [hG_def, hF_def]
      split_ifs with h16 h15
      · have h18m := eighteen_mem_below h16 (.inr h15)
        rw [h1618 h18m]; exact h18 h18m 15 rfl
      · exact le_top
      · exact bot_le
      · exact bot_le
    refine ⟨A, F, G, hA, hF, hG, hGA, hGF, fun d hd ↦ ?_⟩
    rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, hdead d hd hdl]
    · have h3 : (3 : Fin 19) ∈ cells.below Y :=
        mem_below_of_le hd (three_le_of_grade_one d hdl hg)
      rw [labelling_one hdl hg, hA_def, ite_eq_left h3]
      refine le_antisymm (hloc d hd 3 hdl rfl hg (three_le_of_grade_one d hdl hg)) ?_
      exact havail 3 d hd (three_le_of_grade_one d hdl hg).1 (hg ▸ rfl)
    · obtain rfl := eq_fifteen_of_grade_two d hdl hg
      rw [labelling_two hdl hg, hF_def, ite_eq_left hd]
    · have h16 : (16 : Fin 19) ∈ cells.below Y :=
        mem_below_of_le hd (sixteen_le_of_grade_three d hdl hg)
      rw [labelling_three hdl hg, hG_def, ite_eq_left h16]
      rcases grade_three_cases d hdl hg with rfl | rfl
      · rfl
      · exact (h1618 hd).symm
  · rintro ⟨A, F, G, hA, hF, hG, hGA, hGF, hx⟩
    have := (isLawful_labelling hA hF hG hGA hGF).isLawfulBelow Y
    convert this using 1
    funext d
    exact hx d d.2

/-! ### Bountifulness -/

/-- The lifted parameter of grade `3` is at most a lifted parameter of grade `1` or `2`. -/
theorem lift_le {Ap Aq Gp Gq c : Label.{u}} {P3 P16 b : Prop} [Decidable P3]
    [Decidable P16] [Decidable b] (hGAp : Gp ≤ Ap) (hGAq : Gq ≤ Aq)
    (h3 : P3 → min Aq c = min Ap c) (h16 : P16 → min Gq c = min Gp c) :
    (if P16 then Gp else if Gq < c then Gq else if b then c else ⊥) ≤
      (if P3 then Ap else if Aq < c then Aq else ⊤) := by
  by_cases hP16 : P16
  · rw [ite_eq_left hP16]
    by_cases hP3 : P3
    · rw [ite_eq_left hP3]; exact hGAp
    · rw [ite_eq_right hP3]
      split_ifs with hAq
      · have hm : min Gp c ≤ Aq := by
          rw [← h16 hP16]; exact (min_le_min_right c hGAq).trans (min_le_left _ _)
        by_cases hGc : c ≤ Gp
        · rw [min_eq_right hGc] at hm; exact absurd (hm.trans_lt hAq) (lt_irrefl _)
        · rwa [min_eq_left (not_le.mp hGc).le] at hm
      · exact le_top
  · rw [ite_eq_right hP16]
    by_cases hGq : Gq < c
    · rw [ite_eq_left hGq]
      by_cases hP3 : P3
      · rw [ite_eq_left hP3]
        calc Gq = min Gq c := (min_eq_left hGq.le).symm
          _ ≤ min Aq c := min_le_min_right c hGAq
          _ = min Ap c := h3 hP3
          _ ≤ Ap := min_le_left _ _
      · rw [ite_eq_right hP3]
        split_ifs
        · exact hGAq
        · exact le_top
    · rw [ite_eq_right hGq]
      by_cases hb : b
      · rw [ite_eq_left hb]
        by_cases hP3 : P3
        · rw [ite_eq_left hP3]
          have : min Ap c = c := by
            rw [← h3 hP3]; exact min_eq_right ((not_lt.mp hGq).trans hGAq)
          exact this ▸ min_le_left _ _
        · rw [ite_eq_right hP3]
          split_ifs with hAq
          · exact absurd (hAq.trans_le ((not_lt.mp hGq).trans hGAq)) (lt_irrefl _)
          · exact le_top
      · rw [ite_eq_right hb]; exact bot_le

/-- **Every pair lifts capped to every larger pair.**  For a prescription `labelling Ap Fp Gp`
below `X` and an ambient `labelling Aq Fq Gq` below `Y`, the lift is `labelling A' F' G'`: each
parameter prescribed when its cells meet `X`; otherwise `A'` and `F'` are the ambient below the cap
and `⊤` above, and `G'` the ambient below the cap and the cap above. -/
theorem cappedLift_all {X Y : Finset (Fin 4) × ℕ} (h : X ≤ Y) : rows.CappedLift.{u} h := by
  classical
  refine (Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨Ap, Fp, Gp, hAp, hFp, hGp, hGAp, hGFp, hpx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hp)
  obtain ⟨Aq, Fq, Gq, hAq, hFq, hGq, hGAq, hGFq, hqx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hq)
  have hpd (d : cells.below X) : p d = labelling Ap Fp Gp d := by
    rw [← hpx d d.2, Rows.extendBot_of_mem p d.2]
  have hqd (d : cells.below Y) : q d = labelling Aq Fq Gq d := by
    rw [← hqx d d.2, Rows.extendBot_of_mem q d.2]
  have hcap3 (h3 : (3 : Fin 19) ∈ cells.below X) : min Aq c = min Ap c := by
    have := hpq ⟨3, h3⟩
    rwa [hqd, hpd] at this
  have hcap15 (h15 : (15 : Fin 19) ∈ cells.below X) : min Fq c = min Fp c := by
    have := hpq ⟨15, h15⟩
    rwa [hqd, hpd] at this
  have hcap16 (h16 : (16 : Fin 19) ∈ cells.below X) : min Gq c = min Gp c := by
    have := hpq ⟨16, h16⟩
    rwa [hqd, hpd] at this
  set A' : Label.{u} := if (3 : Fin 19) ∈ cells.below X then Ap else (if Aq < c then Aq else ⊤)
    with hA'
  set F' : Label.{u} := if (15 : Fin 19) ∈ cells.below X then Fp else (if Fq < c then Fq else ⊤)
    with hF'
  set G' : Label.{u} := if (16 : Fin 19) ∈ cells.below X then Gp else
    (if Gq < c then Gq else if 3 ≤ Y.2 then c else ⊥) with hG'
  have hSA : IsSelfVisible 1 A' := by
    rw [hA']; split_ifs
    · exact hAp
    · exact hAq
    · exact isSelfVisible_top 1
  have hSF : IsSelfVisible 2 F' := by
    rw [hF']; split_ifs
    · exact hFp
    · exact hFq
    · exact isSelfVisible_top 2
  have hSG : IsSelfVisible 3 G' := by
    rw [hG']; split_ifs with _ _ h3
    · exact hGp
    · exact hGq
    · exact hc.mono h3
    · exact isSelfVisible_bot 3
  have hGA' : G' ≤ A' := lift_le hGAp hGAq hcap3 hcap16
  have hGF' : G' ≤ F' := lift_le hGFp hGFq hcap15 hcap16
  refine ⟨fun d ↦ labelling A' F' G' d,
    isLawfulBelow_iff.mpr ⟨A', F', G', hSA, hSF, hSG, hGA', hGF', fun _ _ ↦ rfl⟩,
    fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [hqd]
    change min (labelling A' F' G' d.1) c = min (labelling Aq Fq Gq d.1) c
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · rw [labelling_one hdl hg, labelling_one hdl hg, hA']
      split_ifs with h3 hlt
      · exact (hcap3 h3).symm
      · rfl
      · rw [min_top_left, min_eq_right (not_lt.mp hlt)]
    · rw [labelling_two hdl hg, labelling_two hdl hg, hF']
      split_ifs with h15 hlt
      · exact (hcap15 h15).symm
      · rfl
      · rw [min_top_left, min_eq_right (not_lt.mp hlt)]
    · have hY3 : 3 ≤ Y.2 := by
        have h2 := d.2.2
        change cellGrade d.1 ≤ Y.2 at h2
        omega
      rw [labelling_three hdl hg, labelling_three hdl hg, hG']
      split_ifs with h16 hlt
      · exact (hcap16 h16).symm
      · rfl
      · rw [min_self, min_eq_right (not_lt.mp hlt)]
  · rw [hpd]
    change labelling A' F' G' d.1 = labelling Ap Fp Gp d.1
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · have h3 : (3 : Fin 19) ∈ cells.below X :=
        mem_below_of_le d.2 (three_le_of_grade_one d.1 hdl hg)
      rw [labelling_one hdl hg, labelling_one hdl hg, hA', ite_eq_left h3]
    · have h15 : (15 : Fin 19) ∈ cells.below X := by
        rw [← eq_fifteen_of_grade_two d.1 hdl hg]; exact d.2
      rw [labelling_two hdl hg, labelling_two hdl hg, hF', ite_eq_left h15]
    · have h16 : (16 : Fin 19) ∈ cells.below X :=
        mem_below_of_le d.2 (sixteen_le_of_grade_three d.1 hdl hg)
      rw [labelling_three hdl hg, labelling_three hdl hg, hG', ite_eq_left h16]

theorem isBountiful_rows : rows.{u}.IsBountiful := fun _ _ _ _ h ↦ cappedLift_all h

/-! ### Legality -/

theorem isConsistent_rows : rows.{u}.IsConsistent := by
  intro s
  have hv3 (k : ℕ) (hk : k ≤ 3) : IsSelfVisible k (v3 : Label.{u}) :=
    (isSelfVisible_gridPoint 3 0).mono hk
  set As : Label.{u} := if live s = true then (if cellGrade s = 3 then v3 else v1) else ⊥ with hAs
  set Fs : Label.{u} := if live s = true then (if cellGrade s = 3 then v3 else v2) else ⊥ with hFs
  set Gs : Label.{u} := if live s = true ∧ cellGrade s = 3 then v3 else ⊥ with hGs
  have hA : IsSelfVisible 1 As := by
    rw [hAs]; split_ifs
    · exact hv3 1 (by omega)
    · exact isSelfVisible_gridPoint 1 0
    · exact isSelfVisible_bot 1
  have hF : IsSelfVisible 2 Fs := by
    rw [hFs]; split_ifs
    · exact hv3 2 (by omega)
    · exact isSelfVisible_gridPoint 2 1
    · exact isSelfVisible_bot 2
  have hG : IsSelfVisible 3 Gs := by
    rw [hGs]; split_ifs
    · exact hv3 3 le_rfl
    · exact isSelfVisible_bot 3
  have hGA : Gs ≤ As := by
    rw [hGs, hAs]
    by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;> simp [hs, hs3]
  have hGF : Gs ≤ Fs := by
    rw [hGs, hFs]
    by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;> simp [hs, hs3]
  have := (isLawfulBelow_iff (Y := cells.gradedIndex s)
    (x := fun d ↦ if live s = true ∧ live d = true then
      (if cellGrade s = 3 then (v3 : Label.{u}) else if cellGrade d = 1 then v1 else v2)
      else ⊥)).mpr ⟨As, Fs, Gs, hA, hF, hG, hGA, hGF, fun d hd ↦ ?_⟩
  · exact this
  · have hds : cellGrade d ≤ cellGrade s := hd.2
    have hs3' := grade_le_three s
    rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · simp [labelling_dead hdl, hdl]
    · rw [labelling_one hdl hg, hAs]
      by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;> simp [hs, hdl, hg, hs3]
    · rw [labelling_two hdl hg, hFs]
      by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;> simp [hs, hdl, hg, hs3]
    · have hs3 : cellGrade s = 3 := by omega
      rw [labelling_three hdl hg, hGs]
      by_cases hs : live s = true <;> simp [hs, hdl, hs3]

theorem isWellFormed_S : S.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

theorem isCoded_S : S.{u}.IsCoded := by
  intro s t
  change (if live s = true ∧ live t.1 = true then
    (if cellGrade s = 3 then (v3 : Label.{u}) else if cellGrade t.1 = 1 then v1 else v2)
      else ⊥) < _
  split_ifs
  · exact gridPoint_lt_omega0_sq 3 0
  · exact gridPoint_lt_omega0_sq 1 0
  · exact gridPoint_lt_omega0_sq 2 1
  · exact WithBot.bot_lt_coe _

theorem isLegalBelowFullGrade_S : S.{u}.IsLegalBelowFullGrade where
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isConsistent := isConsistent_rows
  isBountiful := isBountiful_rows
  grade_lt d := (by decide : ∀ d : Fin 19, cellGrade d < 4) d
  exists_gradedIndex_eq X hX hX4 := by
    obtain ⟨d, hd1, hd2⟩ := complete_below X.1 hX.1 X.2 hX4 hX.2.1 hX.2.2
    exact ⟨d, Prod.ext hd1 hd2⟩

/-- The stage type of `S` with every label `⊥`. -/
noncomputable def T5₀ (α : Ordinal.{u}) : StageType.{u} α 4 where
  toScheme := S
  label _ := ⊥
  isWellFormed := isWellFormed_S
  isCoded := isCoded_S
  isLawful := Rows.isLawful_const_bot
  atStage _ := atStage_bot

/-- **The legal type on four points**: `S` with the apex added. -/
noncomputable def T5 (α : Ordinal.{u}) : StageType.{u} α 4 :=
  (T5₀ α).addApex isLegalBelowFullGrade_S (by omega)

/-- **`T5` is legal**: `S` is legal below the full grade (`isLegalBelowFullGrade_S`; every pair
lifts capped to every larger one, `cappedLift_all`), and adding the apex to it gives a legal stage
type (`StageType.isLegal_addApex`). -/
theorem isLegal_T5 (α : Ordinal.{u}) : (T5 α).IsLegal :=
  StageType.isLegal_addApex _ _

section InT5

variable {α : Ordinal.{u}}

theorem gradedIndex_T5_castSucc (d : Fin 19) :
    (T5 α).toCellScheme.gradedIndex (Fin.castSucc d) = cells.gradedIndex d :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc S 4 d

theorem gradedIndex_T5_last :
    (T5 α).toCellScheme.gradedIndex (Fin.last 19) = ((univ : Finset (Fin 4)), 4) :=
  Scheme.appendFullCellScheme_gradedIndex_last S 4

/-- Below a pair not above the apex, lawfulness in `T5` is lawfulness in `S`. -/
theorem isLawfulBelow_T5_iff {X : Finset (Fin 4) × ℕ}
    (hX : ¬ ((univ : Finset (Fin 4)), 4) ≤ X) {w : Fin (T5 α).card → Label.{u}} :
    (T5 α).rows.IsLawfulBelow X (fun d ↦ w d) ↔
      rows.IsLawfulBelow X (fun d ↦ w (Fin.castSucc d.1)) :=
  Scheme.isLawfulBelow_appendFullCell_iff (h := isLegalBelowFullGrade_S.not_le) hX

/-- The face `{0, 1, 2}` of `T5` is a face. -/
theorem face_mem_T5 : univ.map (Coatom.face 3) ∈ (T5 α).toCellScheme.faces := by
  change univ.map (Coatom.face 3) ∈ Geometry.intervalPlan univ
  decide +kernel

end InT5

/-- The face of `T5` on `{0, 1, 2}`. -/
noncomputable def faceT5 (α : Ordinal.{u}) : StageType.{u} α 3 :=
  (T5 α).comap (Coatom.face 3) face_mem_T5

theorem restrictFace_T5 (α : Ordinal.{u}) :
    StageType.restrictFace (Coatom.face 3) (T5 α) = some (faceT5 α) :=
  StageType.restrictFace_of_mem _ _ face_mem_T5

/-- **The seed of `T5` with itself** on five points: the coatoms `{0, 1, 2, 3}` and
`{0, 1, 2, 4}`, with common face `{0, 1, 2}`. -/
noncomputable def seed5 (α : Ordinal.{u}) : Seed.{u} α 3 :=
  Seed.ofCoatoms (isLegal_T5 α) (isLegal_T5 α) (restrictFace_T5 α) (restrictFace_T5 α)


/-! ### Labellings of the amalgam read off graded indices -/

section SeedLevel

variable {α : Ordinal.{u}}

/-- The live graded indices of grade `3`: the common face and the two coatoms. -/
def liveG : Finset (Finset (Fin 5) × ℕ) :=
  {({0, 1, 2}, 3), ({0, 1, 2, 3}, 3), ({0, 1, 2, 4}, 3)}

/-- The kind of a graded index: `1`/`2` for the live grade-`1`/grade-`2` indices of the first
coatom, `3`/`4` for those of the second, `5` for the live indices of grade `3`, `0` otherwise. -/
def tripleKind (X : Finset (Fin 5) × ℕ) : Fin 6 :=
  if X ∈ liveC then (if X.2 = 1 then 1 else 2)
  else if X ∈ liveD then (if X.2 = 1 then 3 else 4) else if X ∈ liveG then 5 else 0

/-- The labelling of graded indices with `A_C, F_C` on the first coatom's live indices of grade
at most `2`, `A_D, F_D` on the second's, and `G` on the live indices of grade `3`. -/
noncomputable def tripleLabelling (AC FC AD FD G : Label.{u}) (X : Finset (Fin 5) × ℕ) :
    Label.{u} :=
  ![⊥, AC, FC, AD, FD, G] (tripleKind X)

private def liveKind (d : Fin 19) : Fin 4 :=
  if live d = true then (if cellGrade d = 1 then 1 else if cellGrade d = 2 then 2 else 3) else 0

private theorem labelling_eq_liveKind (A F G : Label.{u}) (d : Fin 19) :
    labelling A F G d = ![⊥, A, F, G] (liveKind d) := by
  unfold labelling liveKind
  split_ifs <;> rfl

private theorem tripleKind_left : ∀ d : Fin 19,
    tripleKind (Prod.map (Finset.map (Coatom.left 3)) id (cells.gradedIndex d)) =
      ![0, 1, 2, 5] (liveKind d) := by
  decide +kernel

private theorem tripleKind_right : ∀ d : Fin 19,
    tripleKind (Prod.map (Finset.map (Coatom.right 3)) id (cells.gradedIndex d)) =
      ![0, 3, 4, 5] (liveKind d) := by
  decide +kernel

theorem tripleLabelling_left (AC FC AD FD G : Label.{u}) (d : Fin 19) :
    tripleLabelling AC FC AD FD G
        (Prod.map (Finset.map (Coatom.left 3)) id (cells.gradedIndex d)) =
      labelling AC FC G d := by
  rw [tripleLabelling, tripleKind_left, labelling_eq_liveKind]
  generalize liveKind d = c
  fin_cases c <;> rfl

theorem tripleLabelling_right (AC FC AD FD G : Label.{u}) (d : Fin 19) :
    tripleLabelling AC FC AD FD G
        (Prod.map (Finset.map (Coatom.right 3)) id (cells.gradedIndex d)) =
      labelling AD FD G d := by
  rw [tripleLabelling, tripleKind_right, labelling_eq_liveKind]
  generalize liveKind d = c
  fin_cases c <;> rfl

private theorem isLawfulBelow_T5_of_eq {A F G : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (hG : IsSelfVisible 3 G) (hGA : G ≤ A) (hGF : G ≤ F)
    {f : Fin 4 ↪ Fin 5} {Lf : Finset (Fin 5) × ℕ → Label.{u}}
    (hL : ∀ d, Lf (Prod.map (Finset.map f) id (cells.gradedIndex d)) = labelling A F G d)
    {X : Finset (Fin 4) × ℕ} (hX : ¬ ((univ : Finset (Fin 4)), 4) ≤ X)
    (x : Fin (T5 α).toScheme.card → Label.{u})
    (hx : ∀ i, x i = Lf (Prod.map (Finset.map f) id ((T5 α).toScheme.toCellScheme.gradedIndex i))) :
    (T5 α).toScheme.rows.IsLawfulBelow X (fun i ↦ x i) := by
  refine (isLawfulBelow_T5_iff hX).mpr ?_
  convert (isLawful_labelling hA hF hG hGA hGF).isLawfulBelow X using 1
  funext d
  refine (hx _).trans ?_
  rw [gradedIndex_T5_castSucc]
  exact hL d.1

/-- A labelling of graded indices whose reading along `f` is `labelling A F G` is lawful below the
coatom `univ.map f` at the grade `3`, for a stage type whose face along `f` is `T5`. -/
theorem isLawfulBelow_coatom {A F G : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (hG : IsSelfVisible 3 G) (hGA : G ≤ A) (hGF : G ≤ F)
    {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (T5 α)) {Lf : Finset (Fin 5) × ℕ → Label.{u}}
    (hL : ∀ d, Lf (Prod.map (Finset.map f) id (cells.gradedIndex d)) = labelling A F G d) :
    Am.rows.IsLawfulBelow (univ.map f, 3) (fun d ↦ Lf (Am.toCellScheme.gradedIndex d)) := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (T5 α).toScheme := congrArg StageType.toScheme he
  have hlaw : ∀ x : Fin (Am.toScheme.comap f).card → Label.{u},
      (∀ i, x i = Lf (Prod.map (Finset.map f) id
        ((Am.toScheme.comap f).toCellScheme.gradedIndex i))) →
      (Am.toScheme.comap f).rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3) (fun i ↦ x i) := by
    rw [heq]
    exact fun x hx ↦ isLawfulBelow_T5_of_eq hA hF hG hGA hGF hL
      (fun h ↦ absurd h.2 (by decide)) x hx
  exact (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme f ((univ : Finset (Fin 4)), 3)
    fun d ↦ Lf (Am.toCellScheme.gradedIndex d)).mp
    (hlaw _ fun i ↦ congrArg Lf (Am.toScheme.map_comap_gradedIndex f i).symm)

/-- **`tripleLabelling` is lawful below both coatoms at the grade `3`**, on a seed on five points
whose two coatom types are `T5`, when `A_C`, `A_D` are self-visible at `1`, `F_C`, `F_D` at `2`,
`G` at `3`, and `G` is at most each of them. -/
theorem isLawfulBelow_tripleLabelling {I : Seed.{u} α 3} (hIL : I.left = T5 α)
    (hIR : I.right = T5 α) {AC FC AD FD G : Label.{u}} (hAC : IsSelfVisible 1 AC)
    (hFC : IsSelfVisible 2 FC) (hAD : IsSelfVisible 1 AD) (hFD : IsSelfVisible 2 FD)
    (hG : IsSelfVisible 3 G) (hGAC : G ≤ AC) (hGFC : G ≤ FC) (hGAD : G ≤ AD) (hGFD : G ≤ FD) :
    I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last 4), 3)
        (fun d ↦ tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d)) ∧
      I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 3)), 3)
        (fun d ↦ tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d)) := by
  constructor
  · rw [← Coatom.univ_map_left]
    exact isLawfulBelow_coatom hAC hFC hG hGAC hGFC (hIL ▸ I.restrictFace_left)
      (tripleLabelling_left AC FC AD FD G)
  · rw [← Coatom.univ_map_right]
    exact isLawfulBelow_coatom hAD hFD hG hGAD hGFD (hIR ▸ I.restrictFace_right)
      (tripleLabelling_right AC FC AD FD G)

/-- A cell of `T5` carried into the amalgam along a coatom whose face is `T5`. -/
theorem exists_cell {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (T5 α)) (d : Fin 19) :
    ∃ e : Fin Am.card, Am.toCellScheme.gradedIndex e =
      Prod.map (Finset.map f) id (cells.gradedIndex d) := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (T5 α).toScheme := congrArg StageType.toScheme he
  obtain ⟨i, hi⟩ : ∃ i : Fin (Am.toScheme.comap f).card,
      (Am.toScheme.comap f).toCellScheme.gradedIndex i = cells.gradedIndex d := by
    rw [heq]; exact ⟨Fin.castSucc d, gradedIndex_T5_castSucc d⟩
  exact ⟨Am.toScheme.cellMap f i, by rw [← Am.toScheme.map_comap_gradedIndex f i, hi]⟩

private theorem exists_d₁ {I : Seed.{u} α 3} (h : I.left = T5 α) : ∃ e : Fin I.amalgam.card,
    I.amalgam.toCellScheme.gradedIndex e = (({3} : Finset (Fin 5)), 1) := by
  obtain ⟨e, he⟩ := exists_cell (h ▸ I.restrictFace_left) 3
  exact ⟨e, he.trans (by decide +kernel)⟩

private theorem exists_d₂ {I : Seed.{u} α 3} (h : I.right = T5 α) : ∃ e : Fin I.amalgam.card,
    I.amalgam.toCellScheme.gradedIndex e = (({4} : Finset (Fin 5)), 1) := by
  obtain ⟨e, he⟩ := exists_cell (h ▸ I.restrictFace_right) 3
  exact ⟨e, he.trans (by decide +kernel)⟩

private theorem exists_s {I : Seed.{u} α 3} (h : I.right = T5 α) : ∃ e : Fin I.amalgam.card,
    I.amalgam.toCellScheme.gradedIndex e = (({0, 1, 2, 4} : Finset (Fin 5)), 2) := by
  obtain ⟨e, he⟩ := exists_cell (h ▸ I.restrictFace_right) 15
  exact ⟨e, he.trans (by decide +kernel)⟩

/-- The cell at `({0, 1, 2, 3}, 3)`, the cell `18` of the first coatom. -/
private theorem exists_g {I : Seed.{u} α 3} (h : I.left = T5 α) : ∃ e : Fin I.amalgam.card,
    I.amalgam.toCellScheme.gradedIndex e = (({0, 1, 2, 3} : Finset (Fin 5)), 3) := by
  obtain ⟨e, he⟩ := exists_cell (h ▸ I.restrictFace_left) 18
  exact ⟨e, he.trans (by decide +kernel)⟩

/-- **The old cells of the grade `3` are not dead**: `tripleLabelling ⊤ ⊤ ⊤ ⊤ ⊤` is lawful below
the first coatom at the grade `3` and is `⊤` at the cell `({0, 1, 2, 3}, 3)`. -/
theorem not_deadAt_two {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α) :
    ¬ I.DeadAt 2 := by
  intro H
  obtain ⟨g, hg⟩ := exists_g hIL
  have hlaw := (isLawfulBelow_tripleLabelling (AC := ⊤) (FC := ⊤) (AD := ⊤) (FD := ⊤) (G := ⊤)
    hIL hIR (isSelfVisible_top 1) (isSelfVisible_top 2) (isSelfVisible_top 1)
    (isSelfVisible_top 2) (isSelfVisible_top 3) le_rfl le_rfl le_rfl le_rfl).1
  have hmem : g ∈ I.amalgam.toCellScheme.below (univ.erase (Fin.last (3 + 1)), 2 + 1) := by
    change I.amalgam.toCellScheme.gradedIndex g ≤ _
    rw [hg]; decide +kernel
  have hgr : I.amalgam.toCellScheme.grade g = 2 + 1 := congrArg Prod.snd hg
  have := H (Fin.last (3 + 1)) (by simp)
    (fun d ↦ tripleLabelling ⊤ ⊤ ⊤ ⊤ ⊤ (I.amalgam.toCellScheme.gradedIndex d)) hlaw g hmem hgr
  have hk : tripleKind (({0, 1, 2, 3} : Finset (Fin 5)), 3) = 5 := by decide
  rw [hg, tripleLabelling, hk] at this
  exact top_ne_bot this

/-! ### The refutation -/

/-- With `G = ⊥`, the labelling `tripleLabelling` is the labelling `pairLabelling` of `T4`. -/
private theorem tripleLabelling_bot (AC FC AD FD : Label.{u}) :
    tripleLabelling AC FC AD FD ⊥ = pairLabelling AC FC AD FD := by
  funext X
  unfold tripleLabelling tripleKind pairLabelling pairKind
  split_ifs <;> rfl

/-- **`2FL(2)` fails on every seed on five points whose two coatom types are `T5`.**  With the
parameter `G = ⊥`, the labellings `tripleLabelling A_C F_C A_D F_D ⊥` are the labellings
`pairLabelling A_C F_C A_D F_D` of `T4`, lawful below both coatoms at the grade `3`; so the
argument for `T4` applies verbatim, with the cells `d₁ = ({3}, 1)`, `d₂ = ({4}, 1)` and
`s = ({0, 1, 2, 4}, 2)`
(`TwoFaceLiftCounterexample.not_twoFaceLift_two_of_isLawfulBelow_pairLabelling`): the strip of
`T4` at the grade `1` is unchanged by the live cells of grade `3`. -/
theorem not_twoFaceLift_two_of {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α) :
    ¬ I.TwoFaceLift 2 := by
  obtain ⟨d₁, hd₁⟩ := exists_d₁ hIL
  obtain ⟨d₂, hd₂⟩ := exists_d₂ hIR
  obtain ⟨sD, hsD⟩ := exists_s hIR
  refine TwoFaceLiftCounterexample.not_twoFaceLift_two_of_isLawfulBelow_pairLabelling hd₁ hd₂ hsD
    fun hAC hFC hAD hFD ↦ ?_
  simpa only [tripleLabelling_bot] using isLawfulBelow_tripleLabelling hIL hIR hAC hFC hAD hFD
    (isSelfVisible_bot 3) bot_le bot_le bot_le bot_le

/-- **`2FL(2)` fails for the seed of `T5` with itself.** -/
theorem not_twoFaceLift_two : ¬ (seed5 α).TwoFaceLift 2 :=
  not_twoFaceLift_two_of rfl rfl

/-- **Both per-seed hypotheses of the library fail for the seed of `T5` with itself at the grade
`2`**: `2FL(2)` fails and the old cells of the grade `3` are not dead. -/
theorem not_twoFaceLift_or_deadAt : ¬ ((seed5 α).TwoFaceLift 2 ∨ (seed5 α).DeadAt 2) :=
  fun h ↦ h.elim not_twoFaceLift_two (not_deadAt_two rfl rfl)

/-! ### The existential two-face lift for the seeds of `T5` -/

theorem cases_T5 (i : Fin (T5 α).card) :
    i = Fin.last 19 ∨ ∃ d : Fin 19, i = Fin.castSucc d := by
  change Fin (19 + 1) at i
  induction i using Fin.lastCases with
  | last => exact .inl rfl
  | cast d => exact .inr ⟨d, rfl⟩

/-- `T5` has one cell at each graded index. -/
theorem gradedIndex_injective_T5 : Function.Injective (T5 α).toCellScheme.gradedIndex := by
  have hlt : ∀ c : Fin 19, TwoFaceLiftCounterexample.cellGrade c ≠ 4 := by decide
  intro i i' h
  rcases cases_T5 i with rfl | ⟨c, rfl⟩ <;> rcases cases_T5 i' with rfl | ⟨c', rfl⟩
  · rfl
  · exact absurd (congrArg Prod.snd (gradedIndex_T5_last.symm.trans
      (h.trans (gradedIndex_T5_castSucc c')))).symm (hlt c')
  · exact absurd (congrArg Prod.snd ((gradedIndex_T5_castSucc c).symm.trans
      (h.trans gradedIndex_T5_last))) (hlt c)
  · rw [TwoFaceLiftCounterexample.gradedIndex_injective
      ((gradedIndex_T5_castSucc c).symm.trans (h.trans (gradedIndex_T5_castSucc c')))]

/-- Lawful labellings of an amalgam below a coatom whose type is `T5`, read on `T5`. -/
theorem exists_labelling_of_comap {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (T5 α)) {k : ℕ} (hk : k ≤ 3)
    (p : Fin Am.card → Label.{u}) (hp : Am.rows.IsLawfulBelow (univ.map f, k) fun d ↦ p d) :
    ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧ IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ A ∧
      G ≤ F ∧ ∀ d ∈ Am.toCellScheme.below (univ.map f, k), ∃ c : Fin 19,
        Am.toCellScheme.gradedIndex d = Prod.map (Finset.map f) id (cells.gradedIndex c) ∧
        p d = labelling A F G c := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (T5 α).toScheme := congrArg StageType.toScheme he
  have hgen : ∀ x : Fin (Am.toScheme.comap f).card → Label.{u},
      (Am.toScheme.comap f).rows.IsLawfulBelow ((univ : Finset (Fin 4)), k) (fun i ↦ x i) →
      ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧ IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ A ∧
        G ≤ F ∧ ∀ i ∈ (Am.toScheme.comap f).toCellScheme.below ((univ : Finset (Fin 4)), k),
          ∃ c : Fin 19, (Am.toScheme.comap f).toCellScheme.gradedIndex i = cells.gradedIndex c ∧
            x i = labelling A F G c := by
    rw [heq]
    intro x hx
    have hx' := (isLawfulBelow_T5_iff (α := α) (w := x) (fun h ↦ by
      have := h.2; simp only at this; omega)).mp hx
    obtain ⟨A, F, G, hA, hF, hG, hGA, hGF, hAF⟩ :=
      (isLawfulBelow_iff (x := fun e ↦ x (Fin.castSucc e))).mp hx'
    refine ⟨A, F, G, hA, hF, hG, hGA, hGF, fun i hi ↦ ?_⟩
    rcases cases_T5 (α := α) i with rfl | ⟨c, rfl⟩
    · exfalso
      have h2 := hi.2
      rw [gradedIndex_T5_last] at h2
      simp only at h2
      omega
    · refine ⟨c, gradedIndex_T5_castSucc c, hAF c ?_⟩
      change cells.gradedIndex c ≤ _
      rw [← gradedIndex_T5_castSucc (α := α) c]
      exact hi
  obtain ⟨A, F, G, hA, hF, hG, hGA, hGF, hall⟩ := hgen (fun i ↦ p (Am.toScheme.cellMap f i))
    ((Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme f _ p).mpr hp)
  refine ⟨A, F, G, hA, hF, hG, hGA, hGF, fun d hd ↦ ?_⟩
  have hd' : d ∈ Am.toScheme.cellMap f '' (Am.toScheme.comap f).toCellScheme.below
      ((univ : Finset (Fin 4)), k) := by
    rw [Am.toScheme.image_cellMap_below f]; exact hd
  obtain ⟨i, hi, rfl⟩ := hd'
  obtain ⟨c, hgi, hpc⟩ := hall i hi
  exact ⟨c, by rw [← Am.toScheme.map_comap_gradedIndex f i, hgi], hpc⟩

/-- **Lawful labellings of the amalgam below a coatom**, on a seed whose coatom types are `T5`:
`tripleLabelling A F A F G` read off graded indices. -/
private theorem exists_tripleLabelling {I : Seed.{u} α 3} (hIL : I.left = T5 α)
    (hIR : I.right = T5 α) {z : Fin (3 + 2)}
    (hz : z ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2))))
    {k : ℕ} (hk : k ≤ 3) (p : Fin I.amalgam.card → Label.{u})
    (hp : I.amalgam.rows.IsLawfulBelow (univ.erase z, k) fun d ↦ p d) :
    ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧ IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ A ∧
      G ≤ F ∧ ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase z, k),
        p d = tripleLabelling A F A F G (I.amalgam.toCellScheme.gradedIndex d) := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [← Coatom.univ_map_left] at hp ⊢
    obtain ⟨A, F, G, hA, hF, hG, hGA, hGF, hall⟩ :=
      exists_labelling_of_comap (hIL ▸ I.restrictFace_left) hk p hp
    refine ⟨A, F, G, hA, hF, hG, hGA, hGF, fun d hd ↦ ?_⟩
    obtain ⟨c, hgi, hpc⟩ := hall d hd
    rw [hpc, hgi, tripleLabelling_left]
  · rw [← Coatom.univ_map_right] at hp ⊢
    obtain ⟨A, F, G, hA, hF, hG, hGA, hGF, hall⟩ :=
      exists_labelling_of_comap (hIR ▸ I.restrictFace_right) hk p hp
    refine ⟨A, F, G, hA, hF, hG, hGA, hGF, fun d hd ↦ ?_⟩
    obtain ⟨c, hgi, hpc⟩ := hall d hd
    rw [hpc, hgi, tripleLabelling_right]

private theorem liveC_three : ∀ Y ∈ liveC, (3 : Fin 5) ∈ Y.1 ∧ Y.2 ≤ 2 := by decide
private theorem liveD_four : ∀ Y ∈ liveD, (4 : Fin 5) ∈ Y.1 ∧ Y.2 ≤ 2 := by decide
theorem liveG_three : ∀ Y ∈ liveG, Y.2 = 3 := by decide

/-- At a graded index of grade at most `2`, the parameter `G` is not read. -/
theorem tripleLabelling_eq_of_le_two {X : Finset (Fin 5) × ℕ} (hX : X.2 ≤ 2)
    (A F A' F' G G' : Label.{u}) :
    tripleLabelling A F A' F' G X = tripleLabelling A F A' F' G' X := by
  have hG : X ∉ liveG := fun h ↦ by have := liveG_three X h; omega
  unfold tripleLabelling tripleKind
  split_ifs <;> rfl

/-- At a graded index of grade at most `2`, `tripleLabelling A F A F G` is `⊥`, `A` or `F`. -/
private theorem tripleLabelling_cases {X : Finset (Fin 5) × ℕ} (hX : X.2 ≤ 2)
    (A F G : Label.{u}) :
    tripleLabelling A F A F G X = ⊥ ∨ tripleLabelling A F A F G X = A ∨
      tripleLabelling A F A F G X = F := by
  have hG : X ∉ liveG := fun h ↦ by have := liveG_three X h; omega
  unfold tripleLabelling tripleKind
  split_ifs
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- At a graded index of grade `3`, `tripleLabelling A F A' F' G` is `G` or `⊥`, by the index. -/
private theorem tripleLabelling_of_three {X : Finset (Fin 5) × ℕ} (hX : X.2 = 3)
    (A F A' F' G : Label.{u}) :
    tripleLabelling A F A' F' G X = if X ∈ liveG then G else ⊥ := by
  have hC : X ∉ liveC := fun h ↦ by have := (liveC_three X h).2; omega
  have hD : X ∉ liveD := fun h ↦ by have := (liveD_four X h).2; omega
  unfold tripleLabelling tripleKind
  rw [ite_eq_right hC, ite_eq_right hD]
  split_ifs <;> rfl

/-- On the common face, the parameters `A`, `F` are not read. -/
private theorem tripleLabelling_eq_of_subset {X : Finset (Fin 5) × ℕ}
    (hX : X.1 ⊆ ({0, 1, 2} : Finset (Fin 5))) (A F A' F' A₂ F₂ A₂' F₂' G : Label.{u}) :
    tripleLabelling A F A' F' G X = tripleLabelling A₂ F₂ A₂' F₂' G X := by
  have hC : X ∉ liveC := fun h ↦ by
    have := hX (liveC_three X h).1; revert this; decide
  have hD : X ∉ liveD := fun h ↦ by
    have := hX (liveD_four X h).1; revert this; decide
  unfold tripleLabelling tripleKind
  rw [ite_eq_right hC, ite_eq_right hD]
  split_ifs <;> rfl

private theorem erase_inter_erase_five {x y : Fin (3 + 2)}
    (hx : x ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2))))
    (hy : y ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2))))
    (hxy : x ≠ y) : univ.erase x ∩ univ.erase y = ({0, 1, 2} : Finset (Fin 5)) := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · decide
  · decide
  · exact absurd rfl hxy

/-- A cell of grade `1` of each coatom read as `A`. -/
private theorem exists_cell_A {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α)
    {z : Fin (3 + 2)}
    (hz : z ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2)))) :
    ∃ d ∈ I.amalgam.toCellScheme.below (univ.erase z, 2), ∀ A F G : Label.{u},
      tripleLabelling A F A F G (I.amalgam.toCellScheme.gradedIndex d) = A := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · obtain ⟨d, hd⟩ := exists_d₁ hIL
    have hk : tripleKind (({3} : Finset (Fin 5)), 1) = 1 := by decide
    refine ⟨d, ?_, fun A F G ↦ ?_⟩
    · change I.amalgam.toCellScheme.gradedIndex d ≤ _
      rw [hd]; decide +kernel
    · simp only [tripleLabelling, hd, hk]; rfl
  · obtain ⟨d, hd⟩ := exists_d₂ hIR
    have hk : tripleKind (({4} : Finset (Fin 5)), 1) = 3 := by decide
    refine ⟨d, ?_, fun A F G ↦ ?_⟩
    · change I.amalgam.toCellScheme.gradedIndex d ≤ _
      rw [hd]; decide +kernel
    · simp only [tripleLabelling, hd, hk]; rfl

/-- The cell of grade `2` of each coatom, read as `F`. -/
private theorem exists_cell_F {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α)
    {z : Fin (3 + 2)}
    (hz : z ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2)))) :
    ∃ d ∈ I.amalgam.toCellScheme.below (univ.erase z, 2), ∀ A F G : Label.{u},
      tripleLabelling A F A F G (I.amalgam.toCellScheme.gradedIndex d) = F := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · obtain ⟨d, hd⟩ := exists_cell (hIL ▸ I.restrictFace_left) 15
    have hd' : I.amalgam.toCellScheme.gradedIndex d = (({0, 1, 2, 3} : Finset (Fin 5)), 2) :=
      hd.trans (by decide +kernel)
    have hk : tripleKind (({0, 1, 2, 3} : Finset (Fin 5)), 2) = 2 := by decide
    refine ⟨d, ?_, fun A F G ↦ ?_⟩
    · change I.amalgam.toCellScheme.gradedIndex d ≤ _
      rw [hd']; decide +kernel
    · simp only [tripleLabelling, hd', hk]; rfl
  · obtain ⟨d, hd⟩ := exists_s hIR
    have hk : tripleKind (({0, 1, 2, 4} : Finset (Fin 5)), 2) = 4 := by decide
    refine ⟨d, ?_, fun A F G ↦ ?_⟩
    · change I.amalgam.toCellScheme.gradedIndex d ≤ _
      rw [hd]; decide +kernel
    · simp only [tripleLabelling, hd, hk]; rfl

/-- The cell of grade `3` of the common face. -/
private theorem exists_cell_E {I : Seed.{u} α 3} (hIL : I.left = T5 α) :
    ∃ d : Fin I.amalgam.card,
      I.amalgam.toCellScheme.gradedIndex d = (({0, 1, 2} : Finset (Fin 5)), 3) := by
  obtain ⟨d, hd⟩ := exists_cell (hIL ▸ I.restrictFace_left) 16
  exact ⟨d, hd.trans (by decide +kernel)⟩

private theorem mem_below_E {z : Fin (3 + 2)}
    (hz : z ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2)))) :
    ((({0, 1, 2} : Finset (Fin 5)), 3) : Finset (Fin 5) × ℕ) ≤ (univ.erase z, 3) := by
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> decide +kernel

/-- **The raised union fill at the grade `2` holds on every seed on five points whose two coatom
types are `T5`.**  The cap is `max h G`, where `G` is the prescribed label of the cell of grade `3`
on the common face: every cell of `C` where `a` reaches `h` is live, hence carries at least `G`.  A
labelling `V` of the other coatom agreeing at that cap with `a` raised above `h` is at least `G` at
the live cells of grade `1` and `2` (above the cap by the raising, below it because `a` itself is
at least `G` there and then `G` is the label of `a`), so `V` with `G` at its live cells of grade
`3` is lawful below `(D, 3)`. -/
theorem raisedUnionFill_two {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α) :
    I.RaisedUnionFill 2 := by
  classical
  intro x hx y hy hxy a _ haD h hh _ hbot wC hwC hag
  obtain ⟨AC, FC, GC, -, -, hGC, hGAC, hGFC, hwCt⟩ :=
    exists_tripleLabelling hIL hIR hx (k := 2 + 1) (by omega) wC hwC
  obtain ⟨Aa, Fa, Ga, -, -, -, hGAa, hGFa, haDt⟩ :=
    exists_tripleLabelling hIL hIR hy (k := 2 + 1) (by omega) a haD
  -- The cell of grade `3` of the common face.
  obtain ⟨gE, hgE⟩ := exists_cell_E hIL
  have hgEx : gE ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) := by
    change I.amalgam.toCellScheme.gradedIndex gE ≤ _; rw [hgE]; exact mem_below_E hx
  have hgEy : gE ∈ I.amalgam.toCellScheme.below (univ.erase y, 2 + 1) := by
    change I.amalgam.toCellScheme.gradedIndex gE ≤ _; rw [hgE]; exact mem_below_E hy
  have hkE : (({0, 1, 2} : Finset (Fin 5)), 3) ∈ liveG := by decide
  have hwgE : wC gE = GC := by
    rw [hwCt gE hgEx, hgE, tripleLabelling_of_three rfl, ite_eq_left hkE]
  have hagE : a gE = Ga := by
    rw [haDt gE hgEy, hgE, tripleLabelling_of_three rfl, ite_eq_left hkE]
  have hGCh : min GC h = min Ga h := by rw [← hwgE, ← hagE]; exact hag gE hgEx
  -- Where `a` is below the cap, so is `Ga`, and then `GC = Ga`.
  have hGCa (z : Label.{u}) (hGz : Ga ≤ z) (hz : z < h) : GC = Ga := by
    exact eq_of_min_eq_of_lt hGCh.symm (hGz.trans_lt hz)
  have hhc : h ≤ max h GC := le_max_left _ _
  have hGc : GC ≤ max h GC := le_max_right _ _
  refine ⟨max h GC, (hh.mono (by omega)).max (hGC.mono (by omega)), hhc,
    fun d hdC hle ↦ ?_, fun V hVD hVa _ ↦ ?_⟩
  · -- A cell of `C` where `a` reaches the cap carries at least `max h GC`.
    have hdC3 : d ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) :=
      ⟨hdC.1, hdC.2.trans (by omega)⟩
    have hagd := hag d hdC3
    rw [min_eq_right hle] at hagd
    have hhw : h ≤ wC d := min_eq_right_iff.mp hagd
    have hGw : GC ≤ wC d := by
      rw [hwCt d hdC3]
      have hd2 : (I.amalgam.toCellScheme.gradedIndex d).2 ≤ 2 := hdC.2
      rcases tripleLabelling_cases hd2 AC FC GC with h0 | h0 | h0 <;> rw [h0]
      · rw [hwCt d hdC3, h0] at hhw; exact absurd (hbot.trans_le hhw) (lt_irrefl _)
      · exact hGAC
      · exact hGFC
    exact max_le hhw hGw
  -- The fill of the other coatom.
  obtain ⟨AV, FV, GV, hAV, hFV, -, -, -, hVt⟩ := exists_tripleLabelling hIL hIR hy (by omega) V hVD
  have hkey (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase y, 2))
      (hGd : Ga ≤ a d) : GC ≤ V d := by
    have hvd := hVa d hd
    by_cases hle : h ≤ a d
    · unfold raise at hvd
      rw [ite_eq_left hle, min_top_left] at hvd
      exact hGc.trans (min_eq_right_iff.mp hvd)
    · have hlt := not_le.mp hle
      unfold raise at hvd
      rw [ite_eq_right hle] at hvd
      rw [eq_of_min_eq_of_lt hvd.symm (hlt.trans_le hhc), hGCa _ hGd hlt]
      exact hGd
  obtain ⟨dA, hdA, hdAv⟩ := exists_cell_A hIL hIR hy
  obtain ⟨dF, hdF, hdFv⟩ := exists_cell_F hIL hIR hy
  have hdA3 : dA ∈ I.amalgam.toCellScheme.below (univ.erase y, 2 + 1) :=
    ⟨hdA.1, hdA.2.trans (by omega)⟩
  have hdF3 : dF ∈ I.amalgam.toCellScheme.below (univ.erase y, 2 + 1) :=
    ⟨hdF.1, hdF.2.trans (by omega)⟩
  have hGAV : GC ≤ AV := by
    have := hkey dA hdA (by rw [haDt dA hdA3, hdAv]; exact hGAa)
    rwa [hVt dA hdA, hdAv] at this
  have hGFV : GC ≤ FV := by
    have := hkey dF hdF (by rw [haDt dF hdF3, hdFv]; exact hGFa)
    rwa [hVt dF hdF, hdFv] at this
  set wD : Fin I.amalgam.card → Label.{u} := fun d ↦
    tripleLabelling AV FV AV FV GC (I.amalgam.toCellScheme.gradedIndex d) with hwD_def
  have hwDl : I.amalgam.rows.IsLawfulBelow (univ.erase y, 2 + 1) fun d ↦ wD d := by
    have hboth := isLawfulBelow_tripleLabelling (I := I) hIL hIR hAV hFV hAV hFV hGC hGAV hGFV
      hGAV hGFV
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  refine ⟨wD, hwDl, fun d hd ↦ ?_, fun d hdC hdD _ ↦ ?_, fun d hdD hdj ↦ ?_⟩
  · rw [hVt d hd]
    exact tripleLabelling_eq_of_le_two hd.2 _ _ _ _ _ _
  · -- On the common face, `wD` is the prescription.
    rw [hwCt d hdC]
    have hsc : (I.amalgam.toCellScheme.gradedIndex d).1 ⊆ ({0, 1, 2} : Finset (Fin 5)) := by
      rw [← erase_inter_erase_five hx hy hxy]
      exact subset_inter hdC.1 hdD.1
    exact tripleLabelling_eq_of_subset hsc _ _ _ _ _ _ _ _ _
  · -- At the cells of the grade `3`, `wD` agrees with `a` capped at `h`.
    have hd3 : (I.amalgam.toCellScheme.gradedIndex d).2 = 3 := by
      have h3 := hdD.2
      change I.amalgam.toCellScheme.grade d ≤ 2 + 1 at h3
      change I.amalgam.toCellScheme.grade d = 3
      omega
    rw [haDt d hdD, hwD_def]
    dsimp only
    rw [tripleLabelling_of_three hd3, tripleLabelling_of_three hd3]
    split_ifs
    · exact hGCh
    · rfl

/-- **`2FL∃(2)` holds on every seed on five points whose two coatom types are `T5`**: the raised
union fill (`raisedUnionFill_two`) and the invariant at the grade `2`. -/
theorem twoFaceLiftExists_two {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α) :
    I.TwoFaceLiftExists 2 :=
  I.twoFaceLiftExists_of_raisedUnionFill
    (I.towerInvariant_succ (by omega) I.towerInvariant_one I.twoFaceLift_one)
    (raisedUnionFill_two hIL hIR)

/-- **The invariant at the grade `3`** on a seed on five points whose two coatom types are `T5`,
although neither `2FL(2)` nor deadness holds there: the step under `2FL∃(2)`. -/
theorem towerInvariant_three {I : Seed.{u} α 3} (hIL : I.left = T5 α) (hIR : I.right = T5 α) :
    I.TowerInvariant 3 :=
  I.towerInvariant_succ_of_twoFaceLiftExists (j := 2) (by omega)
    (I.towerInvariant_succ (by omega) I.towerInvariant_one I.twoFaceLift_one)
    (twoFaceLiftExists_two hIL hIR)

/-- **A seed on five points whose two coatom types are `T5` has a completion below the full
grade**, through the tower: the only grade `2 ≤ j < 3` is `j = 2`, where `2FL∃(2)` holds
(`twoFaceLiftExists_two`). -/
theorem nonempty_completionBelowFullGrade_of {I : Seed.{u} α 3} (hIL : I.left = T5 α)
    (hIR : I.right = T5 α) : Nonempty (CompletionBelowFullGrade I) :=
  I.nonempty_completionBelowFullGrade_of_twoFaceLiftExists fun j hj hjm ↦ by
    obtain rfl : j = 2 := by omega
    exact twoFaceLiftExists_two hIL hIR

/-- **The seed of `T5` with itself has a completion below the full grade**, although the case
split `2FL(2) ∨ Seed.DeadAt 2` fails for it (`not_twoFaceLift_or_deadAt`). -/
theorem nonempty_completionBelowFullGrade_seed5 :
    Nonempty (CompletionBelowFullGrade (seed5 α)) :=
  nonempty_completionBelowFullGrade_of rfl rfl

/-- **`2FL∃(2)` holds where the case split `2FL(2) ∨ Seed.DeadAt 2` fails**: for the seed of `T5`
with itself.  On this seed each disjunct implies `2FL∃(2)` (`Seed.twoFaceLiftExists_of_twoFaceLift`,
which needs `2 ≤ m`, here `m = 3`; `Seed.twoFaceLiftExists_of_deadAt`, which needs the invariant at
the grade `2`, here from `Seed.twoFaceLift_one`), so on this seed the case split is strictly
stronger than the hypothesis of the step stated exactly. -/
theorem twoFaceLiftExists_and_not_twoFaceLift_or_deadAt :
    (seed5 α).TwoFaceLiftExists 2 ∧ ¬ ((seed5 α).TwoFaceLift 2 ∨ (seed5 α).DeadAt 2) :=
  ⟨twoFaceLiftExists_two rfl rfl, not_twoFaceLift_or_deadAt⟩

end SeedLevel

/-- **The case split `2FL(j) ∨ Seed.DeadAt j` at the grades `2 ≤ j < m` does not cover every
legal seed**, at every stage: it fails for `seed5` at `j = 2`.  This refutes the case split as a
statement of coverage, not the completion: `seed5` has a completion below the full grade
(`nonempty_completionBelowFullGrade_seed5`). -/
theorem not_forall_twoFaceLift_or_deadAt (α : Ordinal.{u}) :
    ¬ ∀ (m : ℕ) (I : Seed.{u} α m) (j : ℕ), 2 ≤ j → j < m → I.TwoFaceLift j ∨ I.DeadAt j :=
  fun h ↦ not_twoFaceLift_or_deadAt (h 3 (seed5 α) 2 le_rfl (by omega))

/-- **`2FL∃(2)` holds for `seed4`**, through deadness of its old cells of the grade `3` and the
invariant at the grade `2`. -/
theorem twoFaceLiftExists_two_seed4 (α : Ordinal.{u}) :
    (TwoFaceLiftCounterexample.seed4 α).TwoFaceLiftExists 2 :=
  (TwoFaceLiftCounterexample.seed4 α).twoFaceLiftExists_of_deadAt
    ((TwoFaceLiftCounterexample.seed4 α).towerInvariant_succ (by omega)
      (TwoFaceLiftCounterexample.seed4 α).towerInvariant_one
      (TwoFaceLiftCounterexample.seed4 α).twoFaceLift_one)
    (TwoFaceLiftCounterexample.deadAt_two rfl rfl)

end VaughtConjecture.CaseSplitCounterexample

end

-- VaughtConjecture.Extension.TwoFaceLiftExistsCounterexample
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CaseSplitCounterexample

/-!
# A legal seed on which the existential two-face lift at the grade two fails

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the recursion on the grade; here a legal seed for
which the hypothesis of the step of the tower, stated exactly, fails at the grade `2`); semantic
contract, items 2–4.

The existential two-face lift `2FL∃(j)` (`Seed.TwoFaceLiftExists`, module
`VaughtConjecture.Extension.TwoFaceLiftExists`) is the hypothesis of the step of the tower from the
grade `j` to `j + 1`, stated exactly (`Seed.towerInvariant_succ_iff_twoFaceLiftExists`, for
`j ≤ m` and under the invariant at `j`), and the invariant at the top grade holds exactly when
`2FL∃(j)` holds at the grades `2 ≤ j < m` (`Seed.towerInvariant_top_iff`).  This module shows that
`2FL∃(2)` fails for a legal seed on five points (`not_twoFaceLiftExists_two_seedL`), at every
stage.  So the step fails for that seed: the invariant of its tower fails at the grade `3` and at
the top grade `4` (`not_towerInvariant_three_seedL`, `not_towerInvariant_top_seedL`), and the
tower does not complete every seed.  `2FL∃(j)` at the grades `2 ≤ j < m` is false as a statement
about every seed, at every stage (`not_forall_twoFaceLiftExists`), and so are the raised union
fill at the grade `2` (`not_raisedUnionFill_two_seedL`) and the case split
`2FL(2) ∨ Seed.DeadAt 2` (`not_twoFaceLift_or_deadAt_seedL`) for that seed.

**The left type `TL`** (`TL`, `isLegal_TL`).  The scheme `SL` on four points has the cells of the
type `T5` of the module `VaughtConjecture.Extension.CaseSplitCounterexample` (nineteen cells, one
at every graded face of grade at most `3` of the interval plan) and the same live cells: the cells
of grade `1` whose scope contains the point `3`, the cell at `(univ, 2)`, and the cells of grade
`3` at `{0, 1, 2}` and at `univ` (the cells `16` and `18`).  `TL` is `SL` with the apex added.
The rows are those of `T5` except the row of the cell `18`, at `(univ, 3)`: it reads the live
cells of grade `1` at the ordinal `1` and the other live cells at `ω + 3`.

**The lawful labellings** (`isLawfulBelow_iff`).  Below every pair, the lawful labellings are the
restrictions of `labelling A F G` (`⊥` at the dead cells and `A`, `F`, `G` at the live cells of
grade `1`, `2`, `3`), for `A`, `F`, `G` self-visible at `1`, `2`, `3` with `G ≤ F` and
`VisibilityReplaceFixedOfLT A G`: if `A < G`, then `visibilityReplace 3 1 A = A`, that is, if the
finite part of `A` is below `3`, it is `1`.  So the parameter `G` of grade `3` is coupled to `F`
only, while in `T5` it is coupled to `A` and to `F` (`G ≤ A`, `G ≤ F`).  Locality at the cell
`18`, whose row has equal entries at the cells `15` and `18`, gives `G ≤ F`; and it gives
`VisibilityReplaceFixedOfLT A G` (`visibilityReplaceFixedOfLT_of_transformsTo`): if `A < G`, a
witness `(g, σ)` at the cell `18` has `σ 1 = A ≤ g 3`, and its commutation with
`visibilityReplace 3 1` at the natural number `1` gives `A = visibilityReplace 3 1 A`.
Sufficiency uses at the cell `18` the *strip shifter at the grade `3`* (`strip3`,
`isWitness_strip3`), the strip shifter of `T4` one grade up: it sends `⊥` to `⊥`, a natural number
`n` to `visibilityReplace 3 (min n 3) A`, and every label `≥ ω` to `⊤`; under
`VisibilityReplaceFixedOfLT A G`, `min (visibilityReplace 3 1 A) G = min A G`
(`min_visibilityReplace_three_one`).  Every pair lifts capped to every larger one
(`cappedLift_all`; the lifted parameters satisfy `VisibilityReplaceFixedOfLT` by
`visibilityReplaceFixedOfLT_lift`), so `TL` is legal.

**The seed** (`seedL`).  The rows of `TL` and `T5` differ only at the cell `18` and at the apex,
whose scopes are not in `{0, 1, 2}`, so the two types have the same face on `{0, 1, 2}`
(`comap_TL_eq`, through `Scheme.comap_mk_congr`).  The *asymmetric seed* `seedL` is the seed of
`TL` and `T5` over that face (`Seed.ofCoatoms`), with coatoms `C = {0, 1, 2, 3}` (of type `TL`)
and `D = {0, 1, 2, 4}` (of type `T5`) and common face `E = {0, 1, 2}`, which carries one live cell
`g`, at `({0, 1, 2}, 3)`.  Both types have exactly one cell at each graded index.  The labellings
of the amalgam used are `tripleLabelling A_C F_C A_D F_D G` of the module
`VaughtConjecture.Extension.CaseSplitCounterexample`, lawful below both coatoms at the grade `3`
when `G ≤ F_C`, `VisibilityReplaceFixedOfLT A_C G`, `G ≤ A_D` and `G ≤ F_D`
(`isLawfulBelow_tripleLabelling`).  The refutation is proved for every seed on five points whose
left coatom type is `TL` and whose right coatom type is `T5` (`not_twoFaceLiftExists_two_of`) and
specialized to `seedL` by `rfl`.

**The failure** (`not_twoFaceLiftExists_two_of`).  Take `d₁` the cell at `({3}, 1)` on `C`, `d₂`
the cell at `({4}, 1)` on `D`, and `s_C` the cell at `({0, 1, 2, 3}, 2)`.

1. As for `T4`, a catalogue entry `b₀` of the layer at the grade `2` takes one value `β₁ = ω·B + 1`
   at `d₁` and `d₂`, below its strip cap `h₂ = ω·B + 2`, and the extension of `b₀` through that
   layer agrees with its field row capped at `h₂`.
2. The old cells of grade `3` are not set to `⊥`: they carry `γ = ω·(B − 1) + 4`, and the
   resulting labelling, lawful below `(univ, 3)` (`γ ≤ β₁` for the coupling of `T5`), gives a
   catalogue entry `a` at the grade `3`.  The cap is `h = a(g)`, the orbit code of `γ`.
3. A new cell at `(univ, 2)` where `a` reaches `h` has key at least `γ` at the grade `3`.  The
   agreement heights below `h₂` are `⊥` or `ω·c + 2` with `c < B`, of key `ω·c + 3 < γ`; so the
   entry of that cell agrees with `b₀` capped at `h₂`, and its row reads `d₁` and `d₂` at the same
   value `β₁`.
4. The prescription `w_C` on `C` is `a(d₁)` at the live cells of grade `1` and `⊤` at the live
   cells of grade `2` and `3`; it is lawful in `TL` (`a(d₁)` has finite part `1`) and agrees with
   `a` capped at `h`.
5. Every `w_D` lawful below `(D, 3)` and equal to `w_C` on `E` is `⊤` at `g`, hence `⊤` at `d₂` by
   the coupling `G ≤ A` of `T5` (`le_of_isLawfulBelow_right`).  The two-face extension is `⊤` at
   `s_C`, hence, by availability, `⊤` at a new cell `u` at `(univ, 2)`, where `a ≥ h`; locality at
   `u` gives `⊤ = w_D(d₂) ≤ w_C(d₁) = a(d₁) < ⊤`.

The argument concerns the existence of `w_D` and of the extension: `2FL∃(2)` lets the step choose
both, and no choice works.  In the argument for `T4` the cap is `ω·(2ρ − 1) + 3`, with `ρ` the key
rank of `β₁` at the grade `3`, and a coupling of `g` below `d₂` would keep the label of `g` in the
catalogue entry below that cap, so it would not constrain `w_D`; this holds for that cap only.
With the cap `h = a(g)` used here, the coupling forces `w_D(d₂) = ⊤`.

**What is not refuted.**  The refutation says nothing about a completion below the full grade of
`seedL` built by another construction (one exists, see below), nor about
`StageType.HasApexCoatomExtensions` or `StageType.HasCoatomExtensions`.  What fails is the step of
the tower, and so the tower as a completion of `seedL`.

**A completion outside the tower.**  `seedL` has a completion below the full grade that is not built
as a tower: the thin completion of the module `VaughtConjecture.Extension.ThinCompletion`
(`ThinCompletion.nonempty_completionBelowFullGrade_seedL`), with one new cell at each `(univ, k)`
whose rows at the grades `k ≤ 3` are *ordered*, reading the live cells of grade `1` of `C` strictly
below those of `D`.  At every stage it gives a legal stage type with an apex whose faces along the
two coatoms are `TL` and `T5` (`ThinCompletionExamples.exists_coatomExtension_seedL`).
Every completion below the full grade meets a necessary condition, proved in the module
`VaughtConjecture.Extension.SeparatingCell` (`ThinCompletion.exists_separating_cell`): for a cap
`c` self-visible at `3`, the prescription `(A, ⊤, ⊤)` on `C` with `A` of finite part `1`, and
every labelling `q` lawful below `(univ, 3)` that agrees with it capped at `c`, some cell `u` of
the completion at `(univ, 2)` with `q(u) ≥ c` *separates* `d₁` and `d₂`: its row reads `d₁`
strictly below `d₂` (with no cap, `ThinCompletion.exists_separating_cell_of_completion`; at every
`(univ, k)`, `1 ≤ k ≤ 3`, `ThinCompletion.exists_separating_cell_of_le_three`).  The tower does
not meet it (argued from step 3, not formalized: every cell at `(univ, 2)` where `a` reaches `h`
reads `d₁` and `d₂` at the same value).

**Redesigns examined** (argued, not formalized).  The identified obstruction survives the
redesigns examined:

* more catalogue entries at the grade `2`: a new cell at `(univ, 2)` whose value in the extension
  of `b₀` is below `h₂` is an agreement height of key below `γ`, so step 3 is unchanged;
* a finer finite grid of agreement heights, self-visible at the grade `2`: `γ` is chosen with a
  finite part above those of the grid, still with `γ ≤ β₁`;
* the choice of `w_D`, of the extension, of the order of the coatoms, or an owner seeing both
  faces: `2FL∃(2)` already quantifies existentially over `w_D` and the extension, and an owner
  changes only how the extension is found.

Not examined: other rows of the layers that are not entries of catalogue entries at the old cells,
and a catalogue at the grade `j + 1` restricted so that its entries do not reach the cap only at
cells reading `d₁` and `d₂` alike.  The ordered rows of the thin completion (above) are not entries
of catalogue entries, and the obstruction does not apply to them: the only cell of the thin
completion at `(univ, 2)` separates `d₁` and `d₂` (`ThinCompletionExamples.row_newCell_two_lt`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.TwoFaceLiftExistsCounterexample

open Finset Label CellScheme
open Ordinal hiding univ
open TwoFaceLiftCounterexample (cellScope cellGrade cells v1 v2 gradedIndex_cells
  gradedIndex_injective complete_below mem_below_of_le stripShifter isWitness_stripShifter
  stripShifter_bot stripShifter_v1 stripShifter_v2 v1_eq Q_le_Q)
open CaseSplitCounterexample (live v3 labelling tripleLabelling tripleKind live_le_live live_up
  live_grade grade_le_three grade_three_cases live_cases le_eighteen three_le_of_grade_one
  eq_fifteen_of_grade_two sixteen_le_of_grade_three eighteen_mem_below labelling_dead labelling_one
  labelling_two labelling_three isSelfVisible_labelling lift_le tripleLabelling_left
  tripleLabelling_right tripleLabelling_eq_of_le_two)

/-! ### The strip shifter at the grade `3` -/

/-- The **strip shifter at the grade `3`** of `A`: `⊥ ↦ ⊥`; the natural numbers `n` go to
`visibilityReplace 3 (min n 3) A`; every label `≥ ω` goes to `⊤`. -/
noncomputable def strip3 (A x : Label.{u}) : Label.{u} :=
  if x = ⊥ then ⊥ else if x < ((ω : Ordinal.{u}) : Label.{u}) then
    (if x = 0 then visibilityReplace 3 0 A else if x = 1 then visibilityReplace 3 1 A
      else if x = 2 then visibilityReplace 3 2 A else visibilityReplace 3 3 A)
  else ⊤

theorem strip3_natCast (A : Label.{u}) (n : ℕ) :
    strip3 A (n : Label.{u}) = visibilityReplace 3 (min n 3) A := by
  unfold strip3
  rw [ite_eq_right (natCast_label_ne_bot n), ite_eq_left (natCast_label_lt_omega n)]
  have h0 : ((n : Label.{u}) = 0) ↔ n = 0 := by
    rw [show (0 : Label.{u}) = ((0 : ℕ) : Label.{u}) by simp]; exact natCast_label_inj
  have h1 : ((n : Label.{u}) = 1) ↔ n = 1 := by
    rw [show (1 : Label.{u}) = ((1 : ℕ) : Label.{u}) by simp]; exact natCast_label_inj
  have h2 : ((n : Label.{u}) = 2) ↔ n = 2 := by
    rw [show (2 : Label.{u}) = ((2 : ℕ) : Label.{u}) by simp]; exact natCast_label_inj
  by_cases hn0 : n = 0
  · rw [ite_eq_left (h0.mpr hn0), hn0]; rfl
  · rw [ite_eq_right (mt h0.mp hn0)]
    by_cases hn1 : n = 1
    · rw [ite_eq_left (h1.mpr hn1), hn1]; rfl
    · rw [ite_eq_right (mt h1.mp hn1)]
      by_cases hn2 : n = 2
      · rw [ite_eq_left (h2.mpr hn2), hn2]; rfl
      · rw [ite_eq_right (mt h2.mp hn2)]
        congr 1; omega

theorem strip3_of_not_lt {A x : Label.{u}} (hx : x ≠ ⊥)
    (hxω : ¬ x < ((ω : Ordinal.{u}) : Label.{u})) : strip3 A x = ⊤ := by
  unfold strip3
  rw [ite_eq_right hx, ite_eq_right hxω]

theorem strip3_bot (A : Label.{u}) : strip3 A ⊥ = ⊥ := by
  unfold strip3; rw [ite_eq_left rfl]

theorem monotone_strip3 (A : Label.{u}) : Monotone (strip3 A) := by
  intro x y hxy
  by_cases hx : x = ⊥
  · rw [hx, strip3_bot]; exact bot_le
  have hy : y ≠ ⊥ := fun hy ↦ hx (le_bot_iff.mp (hy ▸ hxy))
  by_cases hyω : y < ((ω : Ordinal.{u}) : Label.{u})
  · have hxω := hxy.trans_lt hyω
    obtain ⟨n, rfl⟩ := exists_natCast_of_lt_omega hx hxω
    obtain ⟨m, rfl⟩ := exists_natCast_of_lt_omega hy hyω
    rw [strip3_natCast, strip3_natCast]
    exact visibilityReplace_le_visibilityReplace (min_le_min_right 3 (natCast_label_le.mp hxy)) A
  · rw [strip3_of_not_lt hy hyω]; exact le_top

/-- **The strip shifter at the grade `3` is a witness** for the suppressor `G` up to the grade
`3`. -/
theorem isWitness_strip3 {A G : Label.{u}} (hG : IsSelfVisible 3 G) :
    IsWitness (constStepSuppressor 3 G) (strip3 A) where
  antitone := antitone_constStepSuppressor 3 G
  isSelfVisible := isSelfVisible_constStepSuppressor hG
  map_bot := strip3_bot A
  monotone := monotone_strip3 A
  visibilityReplace_comm x k hx i hi := by
    by_cases hx0 : x = ⊥
    · rw [hx0, visibilityReplace_bot, strip3_bot, visibilityReplace_bot]
    by_cases hxω : x < ((ω : Ordinal.{u}) : Label.{u})
    · obtain ⟨n, rfl⟩ := exists_natCast_of_lt_omega hx0 hxω
      rw [Label.visibilityReplace_natCast]
      have hcast : ((if n < k then (i : Label.{u}) else n) : Label.{u}) =
          ((if n < k then i else n : ℕ) : Label.{u}) := by split_ifs <;> rfl
      rw [hcast, strip3_natCast, strip3_natCast]
      by_cases hk : k ≤ 3
      · rw [visibilityReplace_visibilityReplace_of_le hk]
        congr 1
        split_ifs <;> omega
      · rw [strip3_natCast, constStepSuppressor, ite_eq_right hk, le_bot_iff,
          visibilityReplace_eq_bot_iff] at hx
        rw [hx]; simp
    · rw [strip3_of_not_lt hx0 hxω, visibilityReplace_top,
        strip3_of_not_lt (by rwa [Ne, visibilityReplace_eq_bot_iff])
          (not_lt_omega_visibilityReplace hx0 hxω k i)]

/-! ### The scheme -/

/-- The row value of the cell `18` at the live cells of grade `2` and `3`: `ω + 3`. -/
noncomputable abbrev v3' : Label.{u} := gridPoint 3 1

/-- The rows of `TL`: those of `T5`, except that the cell `18` reads the live cells of grade `1`
at `v1 = 1` and the other live cells at `v3' = ω + 3`. -/
noncomputable def rowsL : cells.Rows.{u} :=
  ⟨fun s t ↦ if live s = true ∧ live t.1 = true then
    (if s = 18 then (if cellGrade t.1 = 1 then v1 else v3')
      else if cellGrade s = 3 then v3 else if cellGrade t.1 = 1 then v1 else v2) else ⊥⟩

/-- The scheme on four points. -/
noncomputable def SL : Scheme.{u} 4 := ⟨19, cells, rowsL⟩

/-- The condition of `TL` on its parameters `A` (of grade `1`) and `G` (of grade `3`): if `A < G`,
then `visibilityReplace 3 1 A = A`, that is, if the finite part of `A` is below `3`, it is `1`. -/
def VisibilityReplaceFixedOfLT (A G : Label.{u}) : Prop := A < G → visibilityReplace 3 1 A = A

/-- Below the cell `16`, the only live cell is `16`. -/
private theorem eq_sixteen_of_le : ∀ d : Fin 19, live d = true →
    cells.gradedIndex d ≤ cells.gradedIndex 16 → d = 16 := by
  simp only [gradedIndex_cells, Prod.mk_le_mk]; decide +kernel

private theorem v3'_not_lt : ¬ (v3' : Label.{u}) < ((ω : Ordinal.{u}) : Label.{u}) := by
  rw [not_lt, v3', gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe]
  simp only [Nat.cast_one, mul_one]
  exact le_self_add

private theorem v3'_ne_bot : (v3' : Label.{u}) ≠ ⊥ := gridPoint_ne_bot 3 1

/-- The key identity at the cell `18`: under `VisibilityReplaceFixedOfLT A G`,
`min (vr 3 1 A) G = min A G`. -/
theorem min_visibilityReplace_three_one {A G : Label.{u}} (hG : IsSelfVisible 3 G)
    (hc : VisibilityReplaceFixedOfLT A G) : min (visibilityReplace 3 1 A) G = min A G := by
  rcases lt_or_ge A G with hlt | hle
  · rw [hc hlt]
  · rw [min_eq_right hle, min_eq_right]
    calc G = visibilityReplace 3 1 G := (hG.visibilityReplace_eq 1).symm
      _ ≤ visibilityReplace 3 1 A := monotone_visibilityReplace (by omega) hle

/-- **`labelling A F G` is lawful in `TL`** when `A`, `F`, `G` are self-visible at `1`, `2`, `3`,
`G ≤ F` and `VisibilityReplaceFixedOfLT A G`. -/
theorem isLawful_labelling {A F G : Label.{u}} (hA : IsSelfVisible 1 A) (hF : IsSelfVisible 2 F)
    (hG : IsSelfVisible 3 G) (hGF : G ≤ F) (hc : VisibilityReplaceFixedOfLT A G) :
    rowsL.IsLawful (labelling A F G) where
  orderly d := isSelfVisible_labelling hA hF hG d
  locality s := by
    by_cases hs : live s = true
    · rcases live_grade s hs with hs1 | hs2 | hs3
      · have hs18 : s ≠ 18 := by rintro rfl; exact absurd hs1 (by decide)
        refine ⟨constStepSuppressor 1 A, topShifter,
          isWitness_topShifter (antitone_constStepSuppressor _ _)
            (isSelfVisible_constStepSuppressor hA),
          fun d ↦ ?_⟩
        have hds : cells.gradedIndex d.1 ≤ cells.gradedIndex s := d.2
        -- Unfold the restriction of `labelling A F G` and the row of `s` in `rowsL`.
        change min (labelling A F G d.1) (labelling A F G s) =
          min (topShifter (if live s = true ∧ live d.1 = true then
            (if s = 18 then (if cellGrade d.1 = 1 then v1 else v3')
              else if cellGrade s = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2) else ⊥))
            (constStepSuppressor 1 A (cellGrade d.1))
        by_cases hd : live d.1 = true
        · have hd1 : cellGrade d.1 = 1 := by
            rcases live_le_live s d.1 hs hd hds with h | ⟨_, h⟩ | h <;> omega
          rw [ite_eq_left ⟨hs, hd⟩, ite_eq_right hs18, ite_eq_right (by omega : ¬ cellGrade s = 3),
            ite_eq_left hd1, topShifter, ite_eq_right (gridPoint_ne_bot 1 0),
            constStepSuppressor, ite_eq_left hd1.le, min_top_left]
          simp [labelling, hs, hd, hd1, hs1]
        · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
          rw [this, ite_eq_right (fun h ↦ hd h.2), topShifter, ite_eq_left rfl]
          simp
      · have hs18 : s ≠ 18 := by rintro rfl; exact absurd hs2 (by decide)
        refine ⟨constStepSuppressor 2 F, stripShifter A, isWitness_stripShifter hF, fun d ↦ ?_⟩
        have hds : cells.gradedIndex d.1 ≤ cells.gradedIndex s := d.2
        -- Unfold the restriction of `labelling A F G` and the row of `s` in `rowsL`.
        change min (labelling A F G d.1) (labelling A F G s) =
          min (stripShifter A (if live s = true ∧ live d.1 = true then
            (if s = 18 then (if cellGrade d.1 = 1 then v1 else v3')
              else if cellGrade s = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2) else ⊥))
            (constStepSuppressor 2 F (cellGrade d.1))
        have hlabs : labelling A F G s = F := by simp [labelling, hs, hs2]
        rw [hlabs]
        by_cases hd : live d.1 = true
        · rw [ite_eq_left ⟨hs, hd⟩, ite_eq_right hs18, ite_eq_right (by omega : ¬ cellGrade s = 3)]
          rcases live_le_live s d.1 hs hd hds with h | ⟨h1, _⟩ | h
          · have hd2 : cellGrade d.1 = 2 := h.trans hs2
            rw [ite_eq_right (by omega), stripShifter_v2, constStepSuppressor,
              ite_eq_left hd2.le, min_top_left]
            simp [labelling, hd, hd2]
          · rw [ite_eq_left h1, stripShifter_v1 hA, constStepSuppressor, ite_eq_left (by omega)]
            simp [labelling, hd, h1]
          · omega
        · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
          rw [this, ite_eq_right (fun h ↦ hd h.2), stripShifter_bot]
          simp
      · have hlabs : labelling A F G s = G := by simp [labelling, hs, hs3]
        rcases grade_three_cases s hs hs3 with rfl | rfl
        · -- The cell `16`: only itself is live below it.
          refine ⟨constStepSuppressor 3 G, topShifter,
            isWitness_topShifter (antitone_constStepSuppressor _ _)
              (isSelfVisible_constStepSuppressor hG),
            fun d ↦ ?_⟩
          -- Unfold the restriction of `labelling A F G` and the row of the cell `16` in `rowsL`.
          change min (labelling A F G d.1) (labelling A F G 16) =
            min (topShifter (if live 16 = true ∧ live d.1 = true then
              (if (16 : Fin 19) = 18 then (if cellGrade d.1 = 1 then v1 else v3')
                else if cellGrade 16 = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2)
                else ⊥))
              (constStepSuppressor 3 G (cellGrade d.1))
          rw [hlabs]
          by_cases hd : live d.1 = true
          · obtain h16 := eq_sixteen_of_le d.1 hd d.2
            rw [ite_eq_left ⟨hs, hd⟩, ite_eq_right (by decide), ite_eq_left hs3, topShifter,
              ite_eq_right (gridPoint_ne_bot 3 0), constStepSuppressor,
              ite_eq_left (grade_le_three d.1), min_top_left, h16, hlabs, min_self]
          · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
            rw [this, ite_eq_right (fun h ↦ hd h.2), topShifter, ite_eq_left rfl]
            simp
        · -- The cell `18`: the strip shifter at the grade `3`.
          refine ⟨constStepSuppressor 3 G, strip3 A, isWitness_strip3 hG, fun d ↦ ?_⟩
          -- Unfold the restriction of `labelling A F G` and the row of the cell `18` in `rowsL`.
          change min (labelling A F G d.1) (labelling A F G 18) =
            min (strip3 A (if live 18 = true ∧ live d.1 = true then
              (if (18 : Fin 19) = 18 then (if cellGrade d.1 = 1 then v1 else v3')
                else if cellGrade 18 = 3 then v3 else if cellGrade d.1 = 1 then v1 else v2)
                else ⊥))
              (constStepSuppressor 3 G (cellGrade d.1))
          rw [hlabs]
          by_cases hd : live d.1 = true
          · rw [ite_eq_left ⟨hs, hd⟩, ite_eq_left rfl, constStepSuppressor,
              ite_eq_left (grade_le_three d.1)]
            rcases live_grade d.1 hd with h1 | h2 | h3
            · rw [ite_eq_left h1, v1_eq, strip3_natCast, labelling_one hd h1]
              exact (min_visibilityReplace_three_one hG hc).symm
            · rw [ite_eq_right (by omega), strip3_of_not_lt v3'_ne_bot v3'_not_lt, min_top_left,
                labelling_two hd h2]
              exact min_eq_right hGF
            · rw [ite_eq_right (by omega), strip3_of_not_lt v3'_ne_bot v3'_not_lt, min_top_left,
                labelling_three hd h3, min_self]
          · have : labelling A F G d.1 = ⊥ := by simp [labelling, hd]
            rw [this, ite_eq_right (fun h ↦ hd h.2), strip3_bot]
            simp
    · have : labelling A F G s = ⊥ := by simp [labelling, hs]
      simp only [this, min_bot_right]
      exact TransformsTo.bot _ _
  availability s t hst hg := by
    refine ⟨t, rfl, ?_⟩
    by_cases hs : live s = true
    · have ht := live_up s t hs hst hg
      have hg' : cellGrade s = cellGrade t := hg
      simp [labelling, hs, ht, hg']
    · simp [labelling, hs]

/-! ### The lawful labellings below a pair -/

private theorem row18_three : (rowsL.{u}.row 18 ⟨3, le_eighteen 3⟩) = v1 := by
  simp [rowsL, live, cellGrade]

private theorem row18_eighteen :
    (rowsL.{u}.row 18 ⟨18, cells.mem_below_gradedIndex 18⟩) = v3' := by
  have hg : ¬ cellGrade 18 = 1 := by decide
  simp [rowsL, live, hg]

private theorem visibilityReplace_three_one_v1 : visibilityReplace 3 1 (v1 : Label.{u}) = v1 := by
  rw [v1_eq, Label.visibilityReplace_natCast]; simp

/-- **Necessity of `VisibilityReplaceFixedOfLT`**: locality at the cell `18` forces
`x 3 < x 18 → vr 3 1 (x 3) = x 3`. -/
private theorem visibilityReplaceFixedOfLT_of_transformsTo {x : Fin 19 → Label.{u}}
    (hT : TransformsTo (fun d : cells.below (cells.gradedIndex 18) ↦ cells.grade d.1)
      (rowsL.row 18) fun d ↦ min (x d.1) (x 18)) : VisibilityReplaceFixedOfLT (x 3) (x 18) := by
  intro hlt
  obtain ⟨g, σ, hw, heq⟩ := hT
  have h3 := heq ⟨3, le_eighteen 3⟩
  have h18 := heq ⟨18, cells.mem_below_gradedIndex 18⟩
  dsimp only at h3 h18
  rw [row18_three] at h3
  rw [row18_eighteen, min_self] at h18
  -- Read the grades of the cells `3` and `18`: `1` and `3`.
  change min (x 3) (x 18) = min (σ v1) (g 1) at h3
  change x 18 = min (σ v3') (g 3) at h18
  have hg3 : x 18 ≤ g 3 := h18 ▸ min_le_right _ _
  have hg1 : g 3 ≤ g 1 := hw.antitone (by omega)
  rw [min_eq_left hlt.le] at h3
  have hσ : σ v1 = x 3 := by
    rcases le_total (σ v1) (g 1) with h | h
    · rw [min_eq_left h] at h3; exact h3.symm
    · rw [min_eq_right h] at h3
      exact absurd (h3 ▸ hlt.trans_le (hg3.trans hg1)) (lt_irrefl _)
  have hguard : σ v1 ≤ g 3 := hσ ▸ (hlt.le.trans hg3)
  have := hw.visibilityReplace_comm v1 3 hguard 1 (by omega)
  rw [visibilityReplace_three_one_v1, hσ] at this
  exact this.symm

/-- **The lawful labellings below a pair** are the restrictions of the labellings
`labelling A F G` with `A`, `F`, `G` self-visible at `1`, `2`, `3`, `G ≤ F` and
`VisibilityReplaceFixedOfLT A G`. -/
theorem isLawfulBelow_iff {Y : Finset (Fin 4) × ℕ} {x : Fin 19 → Label.{u}} :
    rowsL.IsLawfulBelow Y (fun d ↦ x d) ↔ ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧
      IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ F ∧ VisibilityReplaceFixedOfLT A G ∧
      ∀ d ∈ cells.below Y, x d = labelling A F G d := by
  classical
  constructor
  · intro hx
    obtain ⟨ho, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hx
    have hdead : ∀ d ∈ cells.below Y, live d = false → x d = ⊥ := by
      intro d hd hdl
      have := (hl d hd).eq_bot (d := ⟨d, cells.mem_below_gradedIndex d⟩)
        (by simp [rowsL, hdl])
      simpa using this
    have hloc : ∀ s ∈ cells.below Y, ∀ d, live s = true → live d = true →
        cellGrade s = 1 → cells.gradedIndex d ≤ cells.gradedIndex s → x s ≤ x d := by
      intro s hs d hsl hdl hs1 hds
      have hd1 : cellGrade d = 1 := by
        rcases live_le_live s d hsl hdl hds with h | ⟨_, h⟩ | h <;> omega
      have hs18 : s ≠ 18 := by rintro rfl; exact absurd hs1 (by decide)
      have := (hl s hs).le_of_le (d := ⟨s, cells.mem_below_gradedIndex s⟩) (d' := ⟨d, hds⟩)
        (by simp [rowsL, hsl, hdl, hd1, hs1, hs18]) hds.2
      simp only [min_self] at this
      exact this.trans (min_le_left _ _)
    have havail : ∀ s t, t ∈ cells.below Y → cellScope s ⊆ cellScope t →
        cellGrade s = cellGrade t → x s ≤ x t := by
      intro s t ht hst hg
      obtain ⟨u, hu, hle⟩ := ha s t ht hst hg
      rwa [gradedIndex_injective hu] at hle
    -- Locality at the cell `18`: the live cells of grade `2` and `3` carry at least its label.
    have h18 : (18 : Fin 19) ∈ cells.below Y → ∀ d, live d = true → 2 ≤ cellGrade d →
        x 18 ≤ x d := by
      intro h18 d hdl hd2
      have hl18 : live 18 = true := rfl
      have hd1 : cellGrade d ≠ 1 := by omega
      have hg18 : ¬ cellGrade 18 = 1 := by decide
      have := (hl 18 h18).le_of_le (d := ⟨18, cells.mem_below_gradedIndex 18⟩)
        (d' := ⟨d, le_eighteen d⟩) (by simp [rowsL, hdl, hl18, hd1, hg18]) (grade_le_three d)
      simp only [min_self] at this
      exact this.trans (min_le_left _ _)
    have h1618 : (18 : Fin 19) ∈ cells.below Y → x 16 = x 18 := fun h18m ↦
      le_antisymm (havail 16 18 h18m (by decide +kernel) rfl) (h18 h18m 16 rfl (by decide))
    set A : Label.{u} := if (3 : Fin 19) ∈ cells.below Y then x 3 else ⊤ with hA_def
    set F : Label.{u} := if (15 : Fin 19) ∈ cells.below Y then x 15 else ⊤ with hF_def
    set G : Label.{u} := if (16 : Fin 19) ∈ cells.below Y then x 16 else ⊥ with hG_def
    have hA : IsSelfVisible 1 A := by
      rw [hA_def]; split_ifs with h3
      · exact ho 3 h3
      · exact isSelfVisible_top 1
    have hF : IsSelfVisible 2 F := by
      rw [hF_def]; split_ifs with h15
      · exact ho 15 h15
      · exact isSelfVisible_top 2
    have hG : IsSelfVisible 3 G := by
      rw [hG_def]; split_ifs with h16
      · exact ho 16 h16
      · exact isSelfVisible_bot 3
    have hGF : G ≤ F := by
      rw [hG_def, hF_def]
      split_ifs with h16 h15
      · have h18m := eighteen_mem_below h16 (.inr h15)
        rw [h1618 h18m]; exact h18 h18m 15 rfl (by decide)
      · exact le_top
      · exact bot_le
      · exact bot_le
    have hc : VisibilityReplaceFixedOfLT A G := by
      rw [hG_def, hA_def]
      split_ifs with h3 h16 h16
      · have h18m := eighteen_mem_below h16 (.inl h3)
        rw [h1618 h18m]
        exact visibilityReplaceFixedOfLT_of_transformsTo (hl 18 h18m)
      · exact fun h ↦ absurd h (not_lt.mpr bot_le)
      · exact fun h ↦ absurd h (not_lt.mpr le_top)
      · exact fun h ↦ absurd h (not_lt.mpr bot_le)
    refine ⟨A, F, G, hA, hF, hG, hGF, hc, fun d hd ↦ ?_⟩
    rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, hdead d hd hdl]
    · have h3 : (3 : Fin 19) ∈ cells.below Y :=
        mem_below_of_le hd (three_le_of_grade_one d hdl hg)
      rw [labelling_one hdl hg, hA_def, ite_eq_left h3]
      refine le_antisymm (hloc d hd 3 hdl rfl hg (three_le_of_grade_one d hdl hg)) ?_
      exact havail 3 d hd (three_le_of_grade_one d hdl hg).1 (hg ▸ rfl)
    · obtain rfl := eq_fifteen_of_grade_two d hdl hg
      rw [labelling_two hdl hg, hF_def, ite_eq_left hd]
    · have h16 : (16 : Fin 19) ∈ cells.below Y :=
        mem_below_of_le hd (sixteen_le_of_grade_three d hdl hg)
      rw [labelling_three hdl hg, hG_def, ite_eq_left h16]
      rcases grade_three_cases d hdl hg with rfl | rfl
      · rfl
      · exact (h1618 hd).symm
  · rintro ⟨A, F, G, hA, hF, hG, hGF, hc, hx⟩
    have := (isLawful_labelling hA hF hG hGF hc).isLawfulBelow Y
    convert this using 1
    funext d
    exact hx d d.2

/-! ### Bountifulness -/

/-- The condition `VisibilityReplaceFixedOfLT` passes to the lifted parameters. -/
private theorem visibilityReplaceFixedOfLT_lift {Ap Aq Gp Gq c : Label.{u}} {P3 P16 b : Prop}
    [Decidable P3] [Decidable P16] [Decidable b] (hcp : VisibilityReplaceFixedOfLT Ap Gp)
    (hcq : VisibilityReplaceFixedOfLT Aq Gq)
    (h3 : P3 → min Aq c = min Ap c) (h16 : P16 → min Gq c = min Gp c) :
    VisibilityReplaceFixedOfLT (if P3 then Ap else if Aq < c then Aq else ⊤)
      (if P16 then Gp else if Gq < c then Gq else if b then c else ⊥) := by
  intro hlt
  by_cases hP3 : P3
  · rw [ite_eq_left hP3] at hlt ⊢
    by_cases hP16 : P16
    · rw [ite_eq_left hP16] at hlt; exact hcp hlt
    · rw [ite_eq_right hP16] at hlt
      by_cases hGq : Gq < c
      · rw [ite_eq_left hGq] at hlt
        have hAq : Aq = Ap := eq_of_min_eq_of_lt (h3 hP3).symm (hlt.trans hGq)
        rw [← hAq] at hlt ⊢; exact hcq hlt
      · rw [ite_eq_right hGq] at hlt
        by_cases hb : b
        · rw [ite_eq_left hb] at hlt
          have hAq : Aq = Ap := eq_of_min_eq_of_lt (h3 hP3).symm hlt
          rw [← hAq] at hlt ⊢; exact hcq (hlt.trans_le (not_lt.mp hGq))
        · rw [ite_eq_right hb] at hlt; exact absurd hlt (not_lt.mpr bot_le)
  · rw [ite_eq_right hP3] at hlt ⊢
    by_cases hAq : Aq < c
    · rw [ite_eq_left hAq] at hlt ⊢
      by_cases hP16 : P16
      · rw [ite_eq_left hP16] at hlt
        apply hcq
        by_cases hGp : Gp < c
        · rw [eq_of_min_eq_of_lt (h16 hP16).symm hGp]; exact hlt
        · have hm := h16 hP16
          rw [min_eq_right (not_lt.mp hGp)] at hm
          exact hAq.trans_le (min_eq_right_iff.mp hm)
      · rw [ite_eq_right hP16] at hlt
        by_cases hGq : Gq < c
        · rw [ite_eq_left hGq] at hlt; exact hcq hlt
        · exact hcq (hAq.trans_le (not_lt.mp hGq))
    · rw [ite_eq_right hAq] at hlt; exact absurd hlt (not_lt.mpr le_top)

/-- **Every pair lifts capped to every larger pair** in `TL` (the lift of `T5`). -/
theorem cappedLift_all {X Y : Finset (Fin 4) × ℕ} (h : X ≤ Y) : rowsL.CappedLift.{u} h := by
  classical
  refine (Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨Ap, Fp, Gp, hAp, hFp, hGp, hGFp, hcp, hpx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hp)
  obtain ⟨Aq, Fq, Gq, hAq, hFq, hGq, hGFq, hcq, hqx⟩ :=
    isLawfulBelow_iff.mp (Rows.isLawfulBelow_extendBot.mpr hq)
  have hpd (d : cells.below X) : p d = labelling Ap Fp Gp d := by
    rw [← hpx d d.2, Rows.extendBot_of_mem p d.2]
  have hqd (d : cells.below Y) : q d = labelling Aq Fq Gq d := by
    rw [← hqx d d.2, Rows.extendBot_of_mem q d.2]
  have hcap3 (h3 : (3 : Fin 19) ∈ cells.below X) : min Aq c = min Ap c := by
    have := hpq ⟨3, h3⟩
    rwa [hqd, hpd] at this
  have hcap15 (h15 : (15 : Fin 19) ∈ cells.below X) : min Fq c = min Fp c := by
    have := hpq ⟨15, h15⟩
    rwa [hqd, hpd] at this
  have hcap16 (h16 : (16 : Fin 19) ∈ cells.below X) : min Gq c = min Gp c := by
    have := hpq ⟨16, h16⟩
    rwa [hqd, hpd] at this
  set A' : Label.{u} := if (3 : Fin 19) ∈ cells.below X then Ap else (if Aq < c then Aq else ⊤)
    with hA'
  set F' : Label.{u} := if (15 : Fin 19) ∈ cells.below X then Fp else (if Fq < c then Fq else ⊤)
    with hF'
  set G' : Label.{u} := if (16 : Fin 19) ∈ cells.below X then Gp else
    (if Gq < c then Gq else if 3 ≤ Y.2 then c else ⊥) with hG'
  have hSA : IsSelfVisible 1 A' := by
    rw [hA']; split_ifs
    · exact hAp
    · exact hAq
    · exact isSelfVisible_top 1
  have hSF : IsSelfVisible 2 F' := by
    rw [hF']; split_ifs
    · exact hFp
    · exact hFq
    · exact isSelfVisible_top 2
  have hSG : IsSelfVisible 3 G' := by
    rw [hG']; split_ifs with _ _ h3
    · exact hGp
    · exact hGq
    · exact hc.mono h3
    · exact isSelfVisible_bot 3
  have hGF' : G' ≤ F' := lift_le hGFp hGFq hcap15 hcap16
  have hc' : VisibilityReplaceFixedOfLT A' G' :=
    visibilityReplaceFixedOfLT_lift hcp hcq hcap3 hcap16
  refine ⟨fun d ↦ labelling A' F' G' d,
    isLawfulBelow_iff.mpr ⟨A', F', G', hSA, hSF, hSG, hGF', hc', fun _ _ ↦ rfl⟩,
    fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [hqd]
    -- Beta-reduce the lifted labelling at `d`.
    change min (labelling A' F' G' d.1) c = min (labelling Aq Fq Gq d.1) c
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · rw [labelling_one hdl hg, labelling_one hdl hg, hA']
      split_ifs with h3 hlt
      · exact (hcap3 h3).symm
      · rfl
      · rw [min_top_left, min_eq_right (not_lt.mp hlt)]
    · rw [labelling_two hdl hg, labelling_two hdl hg, hF']
      split_ifs with h15 hlt
      · exact (hcap15 h15).symm
      · rfl
      · rw [min_top_left, min_eq_right (not_lt.mp hlt)]
    · have hY3 : 3 ≤ Y.2 := by
        have h2 := d.2.2
        -- The grade of `d` in `cells` is `cellGrade d`, at most `Y.2` since `d` is below `Y`.
        change cellGrade d.1 ≤ Y.2 at h2
        omega
      rw [labelling_three hdl hg, labelling_three hdl hg, hG']
      split_ifs with h16 hlt
      · exact (hcap16 h16).symm
      · rfl
      · rw [min_self, min_eq_right (not_lt.mp hlt)]
  · rw [hpd]
    -- Beta-reduce the lifted labelling at the inclusion of `d` into the cells below `Y`.
    change labelling A' F' G' d.1 = labelling Ap Fp Gp d.1
    rcases live_cases d.1 with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · rw [labelling_dead hdl, labelling_dead hdl]
    · have h3 : (3 : Fin 19) ∈ cells.below X :=
        mem_below_of_le d.2 (three_le_of_grade_one d.1 hdl hg)
      rw [labelling_one hdl hg, labelling_one hdl hg, hA', ite_eq_left h3]
    · have h15 : (15 : Fin 19) ∈ cells.below X := by
        rw [← eq_fifteen_of_grade_two d.1 hdl hg]; exact d.2
      rw [labelling_two hdl hg, labelling_two hdl hg, hF', ite_eq_left h15]
    · have h16 : (16 : Fin 19) ∈ cells.below X :=
        mem_below_of_le d.2 (sixteen_le_of_grade_three d.1 hdl hg)
      rw [labelling_three hdl hg, labelling_three hdl hg, hG', ite_eq_left h16]

theorem isBountiful_rowsL : rowsL.{u}.IsBountiful := fun _ _ _ _ h ↦ cappedLift_all h

/-! ### Legality -/

theorem isConsistent_rowsL : rowsL.{u}.IsConsistent := by
  intro s
  have hv3 (k : ℕ) (hk : k ≤ 3) : IsSelfVisible k (v3 : Label.{u}) :=
    (isSelfVisible_gridPoint 3 0).mono hk
  have hv3' (k : ℕ) (hk : k ≤ 3) : IsSelfVisible k (v3' : Label.{u}) :=
    (isSelfVisible_gridPoint 3 1).mono hk
  set As : Label.{u} := if live s = true then
    (if s = 18 then v1 else if cellGrade s = 3 then v3 else v1) else ⊥ with hAs
  set Fs : Label.{u} := if live s = true then
    (if s = 18 then v3' else if cellGrade s = 3 then v3 else v2) else ⊥ with hFs
  set Gs : Label.{u} := if live s = true ∧ cellGrade s = 3 then
    (if s = 18 then v3' else v3) else ⊥ with hGs
  have hA : IsSelfVisible 1 As := by
    rw [hAs]; split_ifs
    · exact isSelfVisible_gridPoint 1 0
    · exact hv3 1 (by omega)
    · exact isSelfVisible_gridPoint 1 0
    · exact isSelfVisible_bot 1
  have hF : IsSelfVisible 2 Fs := by
    rw [hFs]; split_ifs
    · exact hv3' 2 (by omega)
    · exact hv3 2 (by omega)
    · exact isSelfVisible_gridPoint 2 1
    · exact isSelfVisible_bot 2
  have hG : IsSelfVisible 3 Gs := by
    rw [hGs]; split_ifs
    · exact hv3' 3 le_rfl
    · exact hv3 3 le_rfl
    · exact isSelfVisible_bot 3
  have hl18 : live 18 = true := rfl
  have hg18 : cellGrade 18 = 3 := rfl
  have hGF : Gs ≤ Fs := by
    rw [hGs, hFs]
    by_cases h18 : s = 18
    · subst h18; simp [hl18, hg18]
    · by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;> simp [hs, hs3, h18]
  have hc : VisibilityReplaceFixedOfLT As Gs := by
    intro hlt
    rw [hGs, hAs] at hlt; rw [hAs]
    by_cases h18 : s = 18
    · subst h18
      rw [ite_eq_left hl18, ite_eq_left (rfl : (18 : Fin 19) = 18)]
      exact visibilityReplace_three_one_v1
    · by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;>
        simp [hs, hs3, h18] at hlt ⊢
  have := (isLawfulBelow_iff (Y := cells.gradedIndex s)
    (x := fun d ↦ if live s = true ∧ live d = true then
      (if s = 18 then (if cellGrade d = 1 then (v1 : Label.{u}) else v3')
        else if cellGrade s = 3 then v3 else if cellGrade d = 1 then v1 else v2)
      else ⊥)).mpr ⟨As, Fs, Gs, hA, hF, hG, hGF, hc, fun d hd ↦ ?_⟩
  · exact this
  · have hds : cellGrade d ≤ cellGrade s := hd.2
    have hs3' := grade_le_three s
    rcases live_cases d with hdl | ⟨hdl, hg⟩ | ⟨hdl, hg⟩ | ⟨hdl, hg⟩
    · simp [labelling_dead hdl, hdl]
    · rw [labelling_one hdl hg, hAs]
      by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;>
        by_cases h18 : s = 18 <;> simp [hs, hdl, hg, hs3, h18]
    · rw [labelling_two hdl hg, hFs]
      by_cases hs : live s = true <;> by_cases hs3 : cellGrade s = 3 <;>
        by_cases h18 : s = 18 <;> simp [hs, hdl, hg, hs3, h18]
    · have hs3 : cellGrade s = 3 := by omega
      rw [labelling_three hdl hg, hGs]
      by_cases hs : live s = true <;> by_cases h18 : s = 18 <;>
        simp [hs, hdl, hs3, hg, h18, hl18, hg18]

theorem isWellFormed_SL : SL.{u}.IsWellFormed where
  ground_eq := rfl
  isWellFormed := ⟨inferInstance, Geometry.isPlan_intervalPlan univ, fun d ↦ by
    simp only [mem_gradedFaces]
    revert d; decide +kernel⟩

theorem isCoded_SL : SL.{u}.IsCoded := by
  intro s t
  dsimp only [SL, rowsL]
  split_ifs
  · exact gridPoint_lt_omega0_sq 1 0
  · exact gridPoint_lt_omega0_sq 3 1
  · exact gridPoint_lt_omega0_sq 3 0
  · exact gridPoint_lt_omega0_sq 1 0
  · exact gridPoint_lt_omega0_sq 2 1
  · exact WithBot.bot_lt_coe _

theorem isLegalBelowFullGrade_SL : SL.{u}.IsLegalBelowFullGrade where
  isWellFormed := isWellFormed_SL
  isCoded := isCoded_SL
  isConsistent := isConsistent_rowsL
  isBountiful := isBountiful_rowsL
  grade_lt d := (by decide : ∀ d : Fin 19, cellGrade d < 4) d
  exists_gradedIndex_eq X hX hX4 := by
    obtain ⟨d, hd1, hd2⟩ := complete_below X.1 hX.1 X.2 hX4 hX.2.1 hX.2.2
    exact ⟨d, Prod.ext hd1 hd2⟩

/-- The stage type of `SL` with every label `⊥`. -/
noncomputable def TL₀ (α : Ordinal.{u}) : StageType.{u} α 4 where
  toScheme := SL
  label _ := ⊥
  isWellFormed := isWellFormed_SL
  isCoded := isCoded_SL
  isLawful := Rows.isLawful_const_bot
  atStage _ := atStage_bot

/-- **The left type** `TL`: `SL` with the apex added. -/
noncomputable def TL (α : Ordinal.{u}) : StageType.{u} α 4 :=
  (TL₀ α).addApex isLegalBelowFullGrade_SL (by omega)

/-- **`TL` is legal**, at every stage. -/
theorem isLegal_TL (α : Ordinal.{u}) : (TL α).IsLegal :=
  StageType.isLegal_addApex _ _

/-! ### The face of `TL` is the face of `T5` -/

section Face

variable {α : Ordinal.{u}}

theorem face_mem_TL : univ.map (Coatom.face 3) ∈ (TL α).toCellScheme.faces := by
  -- The faces of `TL` are those of the interval plan on four points.
  change univ.map (Coatom.face 3) ∈ Geometry.intervalPlan univ
  decide +kernel

private theorem rowsL_eq_rows_of_ne {s : Fin 19} (hs : s ≠ 18) :
    rowsL.{u}.row s = CaseSplitCounterexample.rows.row s := by
  funext t
  simp [rowsL, CaseSplitCounterexample.rows, hs]

/-- The cells visible on the face `{0, 1, 2}` are old and are not the cell `18`. -/
private theorem visible_cases (s : Fin (SL.{u}.card + 1))
    (hs : (Scheme.appendFullCellScheme SL.{u} 4).scope s ⊆ univ.map (Coatom.face 3)) :
    ∃ hl : s ≠ Fin.last _, ((s.castPred hl : Fin SL.{u}.card) : ℕ) ≠ 18 := by
  induction s using Fin.lastCases with
  | last =>
    rw [Scheme.appendFullCellScheme_scope_last] at hs
    exact absurd hs (by decide)
  | cast d =>
    refine ⟨Fin.castSucc_ne_last d, ?_⟩
    rw [Fin.castPred_castSucc]
    rw [Scheme.appendFullCellScheme_scope_castSucc] at hs
    have key : ∀ e : Fin 19, cellScope e ⊆ univ.map (Coatom.face 3) → (e : ℕ) ≠ 18 := by
      decide
    exact key d hs

theorem comap_TL_eq :
    (TL α).comap (Coatom.face 3) face_mem_TL = CaseSplitCounterexample.faceT5 α := by
  refine StageType.ext ?_ (fun i j h ↦ ?_)
  · -- Both sides are comaps of `SL` with the full cell appended, with the rows of `TL` and `T5`.
    change (Scheme.mk (SL.card + 1) (Scheme.appendFullCellScheme SL 4) _).comap (Coatom.face 3) =
      (Scheme.mk (SL.card + 1) (Scheme.appendFullCellScheme SL 4) _).comap (Coatom.face 3)
    refine Scheme.comap_mk_congr _ fun s hs ↦ ?_
    rw [Scheme.mem_visibleCells] at hs
    obtain ⟨hl, h18⟩ := visible_cases s (by simpa [← coe_subset] using hs)
    funext t
    have hl' : s ≠ Fin.last (TL₀ α).card := hl
    have hl'' : s ≠ Fin.last (CaseSplitCounterexample.T5₀ α).card := hl
    dsimp only
    split_ifs with h1 h2 h2
    · exact absurd h1 hl'
    · exact absurd h1 hl'
    · exact absurd h2 hl''
    exact congrFun (rowsL_eq_rows_of_ne (s := s.castPred hl) fun h ↦ h18 (congrArg Fin.val h)) _
  · obtain rfl : i = j := Fin.ext h
    rfl

end Face

/-! ### The asymmetric seed -/

section Seed

variable {α : Ordinal.{u}}

theorem restrictFace_TL (α : Ordinal.{u}) :
    StageType.restrictFace (Coatom.face 3) (TL α) = some (CaseSplitCounterexample.faceT5 α) := by
  rw [StageType.restrictFace_of_mem _ _ face_mem_TL, comap_TL_eq]

/-- **The asymmetric seed**: the left coatom type `TL` (the grade-`3` parameter coupled to `F`
only) and the right coatom type `T5` (coupled to `A` and `F`), over their common face. -/
noncomputable def seedL (α : Ordinal.{u}) : Seed.{u} α 3 :=
  Seed.ofCoatoms (isLegal_TL α) (CaseSplitCounterexample.isLegal_T5 α) (restrictFace_TL α)
    (CaseSplitCounterexample.restrictFace_T5 α)

theorem gradedIndex_TL_castSucc (d : Fin 19) :
    (TL α).toCellScheme.gradedIndex (Fin.castSucc d) = cells.gradedIndex d :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc SL 4 d

theorem isLawfulBelow_TL_iff {X : Finset (Fin 4) × ℕ}
    (hX : ¬ ((univ : Finset (Fin 4)), 4) ≤ X) {w : Fin (TL α).card → Label.{u}} :
    (TL α).rows.IsLawfulBelow X (fun d ↦ w d) ↔
      rowsL.IsLawfulBelow X (fun d ↦ w (Fin.castSucc d.1)) :=
  Scheme.isLawfulBelow_appendFullCell_iff (h := isLegalBelowFullGrade_SL.not_le) hX

/-- The cells of `TL`: the nineteen cells of `SL` and the apex. -/
theorem cases_TL (i : Fin (TL α).card) :
    i = Fin.last 19 ∨ ∃ d : Fin 19, i = Fin.castSucc d := by
  -- `TL` has the nineteen cells of `SL` and the apex, so `Fin.lastCases` applies.
  change Fin (19 + 1) at i
  induction i using Fin.lastCases with
  | last => exact .inl rfl
  | cast d => exact .inr ⟨d, rfl⟩

/-- The apex of `TL` has graded index `(univ, 4)`. -/
theorem gradedIndex_TL_last :
    (TL α).toCellScheme.gradedIndex (Fin.last 19) = ((univ : Finset (Fin 4)), 4) :=
  Scheme.appendFullCellScheme_gradedIndex_last SL 4

/-- **Lawful labellings below a coatom whose type is `TL`**, read on `TL`: the labellings
`labelling A F G` with `G ≤ F` and `VisibilityReplaceFixedOfLT A G`. -/
theorem exists_labelling_of_comap_TL {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (TL α)) {k : ℕ} (hk : k ≤ 3)
    (p : Fin Am.card → Label.{u}) (hp : Am.rows.IsLawfulBelow (univ.map f, k) fun d ↦ p d) :
    ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧ IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ F ∧
      VisibilityReplaceFixedOfLT A G ∧ ∀ d ∈ Am.toCellScheme.below (univ.map f, k), ∃ c : Fin 19,
        Am.toCellScheme.gradedIndex d =
          Prod.map (Finset.map f) id (TwoFaceLiftCounterexample.cells.gradedIndex c) ∧
        p d = CaseSplitCounterexample.labelling A F G c := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (TL α).toScheme := congrArg StageType.toScheme he
  have hgen : ∀ x : Fin (Am.toScheme.comap f).card → Label.{u},
      (Am.toScheme.comap f).rows.IsLawfulBelow ((univ : Finset (Fin 4)), k) (fun i ↦ x i) →
      ∃ A F G : Label.{u}, IsSelfVisible 1 A ∧ IsSelfVisible 2 F ∧ IsSelfVisible 3 G ∧ G ≤ F ∧
        VisibilityReplaceFixedOfLT A G ∧
        ∀ i ∈ (Am.toScheme.comap f).toCellScheme.below ((univ : Finset (Fin 4)), k),
          ∃ c : Fin 19, (Am.toScheme.comap f).toCellScheme.gradedIndex i =
            TwoFaceLiftCounterexample.cells.gradedIndex c ∧
            x i = CaseSplitCounterexample.labelling A F G c := by
    rw [heq]
    intro x hx
    have hx' := (isLawfulBelow_TL_iff (α := α) (w := x) (fun h ↦ by
      have := h.2; simp only at this; omega)).mp hx
    obtain ⟨A, F, G, hA, hF, hG, hGF, hc, hAF⟩ :=
      (TwoFaceLiftExistsCounterexample.isLawfulBelow_iff (x := fun e ↦ x (Fin.castSucc e))).mp hx'
    refine ⟨A, F, G, hA, hF, hG, hGF, hc, fun i hi ↦ ?_⟩
    rcases cases_TL (α := α) i with rfl | ⟨c, rfl⟩
    · exfalso
      have h2 := hi.2
      rw [gradedIndex_TL_last] at h2
      simp only at h2
      omega
    · refine ⟨c, gradedIndex_TL_castSucc c, hAF c ?_⟩
      rw [CellScheme.mem_below, ← gradedIndex_TL_castSucc (α := α) c]
      exact hi
  obtain ⟨A, F, G, hA, hF, hG, hGF, hc, hall⟩ := hgen (fun i ↦ p (Am.toScheme.cellMap f i))
    ((Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme f _ p).mpr hp)
  refine ⟨A, F, G, hA, hF, hG, hGF, hc, fun d hd ↦ ?_⟩
  have hd' : d ∈ Am.toScheme.cellMap f '' (Am.toScheme.comap f).toCellScheme.below
      ((univ : Finset (Fin 4)), k) := by
    rw [Am.toScheme.image_cellMap_below f]; exact hd
  obtain ⟨i, hi, rfl⟩ := hd'
  obtain ⟨c, hgi, hpc⟩ := hall i hi
  exact ⟨c, by rw [← Am.toScheme.map_comap_gradedIndex f i, hgi], hpc⟩

/-- `TL` has one cell at each graded index. -/
theorem gradedIndex_injective_TL : Function.Injective (TL α).toCellScheme.gradedIndex := by
  have hlt : ∀ c : Fin 19, TwoFaceLiftCounterexample.cellGrade c ≠ 4 := by decide
  intro i i' h
  rcases cases_TL i with rfl | ⟨c, rfl⟩ <;> rcases cases_TL i' with rfl | ⟨c', rfl⟩
  · rfl
  · exact absurd (congrArg Prod.snd
      (gradedIndex_TL_last.symm.trans (h.trans (gradedIndex_TL_castSucc c')))).symm (hlt c')
  · exact absurd (congrArg Prod.snd
      ((gradedIndex_TL_castSucc c).symm.trans (h.trans gradedIndex_TL_last))) (hlt c)
  · rw [TwoFaceLiftCounterexample.gradedIndex_injective
      ((gradedIndex_TL_castSucc c).symm.trans (h.trans (gradedIndex_TL_castSucc c')))]

private theorem isLawfulBelow_coatomL {A F G : Label.{u}} (hA : IsSelfVisible 1 A)
    (hF : IsSelfVisible 2 F) (hG : IsSelfVisible 3 G) (hGF : G ≤ F)
    (hc : VisibilityReplaceFixedOfLT A G)
    {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (TL α)) {Lf : Finset (Fin 5) × ℕ → Label.{u}}
    (hL : ∀ d, Lf (Prod.map (Finset.map f) id (cells.gradedIndex d)) = labelling A F G d) :
    Am.rows.IsLawfulBelow (univ.map f, 3) (fun d ↦ Lf (Am.toCellScheme.gradedIndex d)) := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (TL α).toScheme := congrArg StageType.toScheme he
  have hlaw : ∀ x : Fin (Am.toScheme.comap f).card → Label.{u},
      (∀ i, x i = Lf (Prod.map (Finset.map f) id
        ((Am.toScheme.comap f).toCellScheme.gradedIndex i))) →
      (Am.toScheme.comap f).rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3) (fun i ↦ x i) := by
    rw [heq]
    intro x hx
    refine (isLawfulBelow_TL_iff (fun h ↦ absurd h.2 (by decide))).mpr ?_
    convert (isLawful_labelling hA hF hG hGF hc).isLawfulBelow ((univ : Finset (Fin 4)), 3)
      using 1
    funext d
    refine (hx _).trans ?_
    rw [gradedIndex_TL_castSucc]
    exact hL d.1
  exact (Scheme.isLawfulBelow_comap_cellMap_iff Am.toScheme f ((univ : Finset (Fin 4)), 3)
    fun d ↦ Lf (Am.toCellScheme.gradedIndex d)).mp
    (hlaw _ fun i ↦ congrArg Lf (Am.toScheme.map_comap_gradedIndex f i).symm)

/-- **`tripleLabelling` is lawful below both coatoms at the grade `3`** on a seed whose left type
is `TL` and right type `T5`: on the left under `G ≤ F_C` and `VisibilityReplaceFixedOfLT A_C G`;
on the right under `G ≤ A_D`, `G ≤ F_D`. -/
theorem isLawfulBelow_tripleLabelling {I : Seed.{u} α 3} (hIL : I.left = TL α)
    (hIR : I.right = CaseSplitCounterexample.T5 α) {AC FC AD FD G : Label.{u}}
    (hAC : IsSelfVisible 1 AC) (hFC : IsSelfVisible 2 FC) (hAD : IsSelfVisible 1 AD)
    (hFD : IsSelfVisible 2 FD) (hG : IsSelfVisible 3 G) (hGFC : G ≤ FC)
    (hcC : VisibilityReplaceFixedOfLT AC G)
    (hGAD : G ≤ AD) (hGFD : G ≤ FD) :
    I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last 4), 3)
        (fun d ↦ tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d)) ∧
      I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 3)), 3)
        (fun d ↦ tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d)) := by
  constructor
  · rw [← Coatom.univ_map_left]
    exact isLawfulBelow_coatomL hAC hFC hG hGFC hcC (hIL ▸ I.restrictFace_left)
      (tripleLabelling_left AC FC AD FD G)
  · rw [← Coatom.univ_map_right]
    exact CaseSplitCounterexample.isLawfulBelow_coatom hAD hFD hG hGAD hGFD
      (hIR ▸ I.restrictFace_right)
      (tripleLabelling_right AC FC AD FD G)

/-- A cell of `TL` carried into a stage type along an embedding whose face is `TL`. -/
theorem exists_cell_TL {f : Fin 4 ↪ Fin 5} {Am : StageType.{u} α 5}
    (hf : StageType.restrictFace f Am = some (TL α)) (d : Fin 19) :
    ∃ e : Fin Am.card, Am.toCellScheme.gradedIndex e =
      Prod.map (Finset.map f) id (cells.gradedIndex d) := by
  obtain ⟨hf', he⟩ := (StageType.restrictFace_eq_some_iff _ _).mp hf
  have heq : Am.toScheme.comap f = (TL α).toScheme := congrArg StageType.toScheme he
  obtain ⟨i, hi⟩ : ∃ i : Fin (Am.toScheme.comap f).card,
      (Am.toScheme.comap f).toCellScheme.gradedIndex i = cells.gradedIndex d := by
    rw [heq]; exact ⟨Fin.castSucc d, gradedIndex_TL_castSucc d⟩
  exact ⟨Am.toScheme.cellMap f i, by rw [← Am.toScheme.map_comap_gradedIndex f i, hi]⟩

private theorem right_eq_three : ∀ c : Fin 19,
    Prod.map (Finset.map (Coatom.right 3)) id (cells.gradedIndex c) =
      (({4} : Finset (Fin 5)), 1) → c = 3 := by decide +kernel

private theorem right_eq_sixteen : ∀ c : Fin 19,
    Prod.map (Finset.map (Coatom.right 3)) id (cells.gradedIndex c) =
      (({0, 1, 2} : Finset (Fin 5)), 3) → c = 16 := by decide +kernel

/-- **On the right coatom, the cell `({4}, 1)` carries at least the label of the cell of the
common face of grade `3`**: the coupling `G ≤ A` of `T5`. -/
theorem le_of_isLawfulBelow_right {I : Seed.{u} α 3}
    (hIR : I.right = CaseSplitCounterexample.T5 α) {w : Fin I.amalgam.card → Label.{u}}
    (hw : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 3)), 2 + 1)
      fun d ↦ w d)
    {d₂ g : Fin I.amalgam.card}
    (hd₂ : I.amalgam.toCellScheme.gradedIndex d₂ = (({4} : Finset (Fin 5)), 1))
    (hg : I.amalgam.toCellScheme.gradedIndex g = (({0, 1, 2} : Finset (Fin 5)), 3)) :
    w g ≤ w d₂ := by
  rw [← Coatom.univ_map_right] at hw
  obtain ⟨A, F, G, -, -, -, hGA, -, hall⟩ :=
    CaseSplitCounterexample.exists_labelling_of_comap (hIR ▸ I.restrictFace_right) (k := 2 + 1)
      (by omega) w hw
  have hmem2 : d₂ ∈ I.amalgam.toCellScheme.below (univ.map (Coatom.right 3), 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex d₂ ≤ _
    rw [hd₂, Coatom.univ_map_right]; decide +kernel
  have hmemg : g ∈ I.amalgam.toCellScheme.below (univ.map (Coatom.right 3), 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex g ≤ _
    rw [hg, Coatom.univ_map_right]; decide +kernel
  obtain ⟨c₂, hc₂, hw₂⟩ := hall d₂ hmem2
  obtain ⟨cg, hcg, hwg⟩ := hall g hmemg
  obtain rfl := right_eq_three c₂ (hc₂.symm.trans hd₂)
  obtain rfl := right_eq_sixteen cg (hcg.symm.trans hg)
  rw [hw₂, hwg]
  -- The matched cells of `T5` are its cells `16` (at `({0, 1, 2}, 3)`) and `3` (at `({4}, 1)`).
  change labelling A F G 16 ≤ labelling A F G 3
  rw [labelling_three rfl rfl, labelling_one rfl rfl]
  exact hGA

end Seed

/-! ### The refutation of `2FL∃(2)` -/

section Refutation

variable {α : Ordinal.{u}}

open TowerExamples (Q Q_ne_bot isSelfVisible_Q)

private theorem tripleLabelling_map {f : Label.{u} → Label.{u}} (hf : f ⊥ = ⊥)
    (AC FC AD FD G : Label.{u}) (X : Finset (Fin 5) × ℕ) :
    f (tripleLabelling AC FC AD FD G X) =
      tripleLabelling (f AC) (f FC) (f AD) (f FD) (f G) X := by
  unfold tripleLabelling
  generalize tripleKind X = c
  fin_cases c <;> simp [hf]

/-- The key of a grid point of the grade `2` at the grade `3`. -/
private theorem visibilityReplace_three_gridPoint_two (c : ℕ) :
    visibilityReplace 3 3 (gridPoint.{u} 2 c) = gridPoint 3 c := by
  rw [gridPoint, gridPoint, visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast]
  simp

private theorem gridPoint_three_lt_gridPoint_four {c B : ℕ} (h : c < B) :
    gridPoint.{u} 3 c < gridPoint 4 (B - 1) := by
  rw [gridPoint, gridPoint, WithBot.coe_lt_coe, WithTop.coe_lt_coe, ← not_le,
    omega0_mul_add_natCast_le_iff]
  rintro (h' | ⟨-, h'⟩)
  · exact absurd (Nat.cast_lt.mp h') (by omega)
  · exact absurd h' (by omega)

/-- **`2FL∃(2)` fails on every seed on five points whose left coatom type is `TL` and whose right
coatom type is `T5`.**

The proof follows the steps 1–5 of the module docstring, which are numbered in the proof.  In
step 2 the labelling of `T 2` is the extension `r₂` of `b₀` below `(univ, 2)` and
`tripleLabelling β₁ φ β₁ φ γ` on the old cells, with `φ` the value of `b₀` at the old live cells
of grade `2`, and `a` is the orbit code at `3` of its splice. -/
theorem not_twoFaceLiftExists_two_of {I : Seed.{u} α 3} (hIL : I.left = TL α)
    (hIR : I.right = CaseSplitCounterexample.T5 α) : ¬ I.TwoFaceLiftExists 2 := by
  classical
  intro H
  -- The cells.
  obtain ⟨d₁, hd₁⟩ : ∃ e : Fin I.amalgam.card,
      I.amalgam.toCellScheme.gradedIndex e = (({3} : Finset (Fin 5)), 1) := by
    obtain ⟨e, he⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 3
    exact ⟨e, he.trans (by decide +kernel)⟩
  obtain ⟨sC, hsC⟩ : ∃ e : Fin I.amalgam.card,
      I.amalgam.toCellScheme.gradedIndex e = (({0, 1, 2, 3} : Finset (Fin 5)), 2) := by
    obtain ⟨e, he⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 15
    exact ⟨e, he.trans (by decide +kernel)⟩
  obtain ⟨gE, hgE⟩ : ∃ e : Fin I.amalgam.card,
      I.amalgam.toCellScheme.gradedIndex e = (({0, 1, 2} : Finset (Fin 5)), 3) := by
    obtain ⟨e, he⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 16
    exact ⟨e, he.trans (by decide +kernel)⟩
  obtain ⟨d₂, hd₂⟩ : ∃ e : Fin I.amalgam.card,
      I.amalgam.toCellScheme.gradedIndex e = (({4} : Finset (Fin 5)), 1) := by
    obtain ⟨e, he⟩ := CaseSplitCounterexample.exists_cell (hIR ▸ I.restrictFace_right) 3
    exact ⟨e, he.trans (by decide +kernel)⟩
  have hg₁ : I.amalgam.toCellScheme.grade d₁ = 1 := congrArg Prod.snd hd₁
  have hg₂ : I.amalgam.toCellScheme.grade d₂ = 1 := congrArg Prod.snd hd₂
  have hgs : I.amalgam.toCellScheme.grade sC = 2 := congrArg Prod.snd hsC
  have hgg : I.amalgam.toCellScheme.grade gE = 3 := congrArg Prod.snd hgE
  have hk₁ : tripleKind (({3} : Finset (Fin 5)), 1) = 1 := by decide
  have hk₂ : tripleKind (({4} : Finset (Fin 5)), 1) = 3 := by decide
  have hks : tripleKind (({0, 1, 2, 3} : Finset (Fin 5)), 2) = 2 := by decide
  have hkg : tripleKind (({0, 1, 2} : Finset (Fin 5)), 3) = 5 := by decide
  set x : Fin (3 + 2) := Fin.last (3 + 1) with hx_def
  set y : Fin (3 + 2) := Fin.castSucc (Fin.last 3) with hy_def
  have hx : x ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2))) := by
    rw [hx_def]; exact mem_insert_self _ _
  have hy : y ∈ ({Fin.last (3 + 1), Fin.castSucc (Fin.last 3)} : Finset (Fin (3 + 2))) := by
    rw [hy_def]; exact mem_insert_of_mem (mem_singleton_self _)
  have hxy : x ≠ y := by decide
  have hd₁C : d₁ ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex d₁ ≤ _; rw [hd₁]; decide +kernel
  have hd₂C : d₂ ∉ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) := by
    intro h
    have h' : I.amalgam.toCellScheme.gradedIndex d₂ ≤ (univ.erase x, 2 + 1) := h
    rw [hd₂] at h'; revert h'; decide +kernel
  have hsCC : sC ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex sC ≤ _; rw [hsC]; decide +kernel
  have hgC : gE ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex gE ≤ _; rw [hgE]; decide +kernel
  have hgD : gE ∈ I.amalgam.toCellScheme.below (univ.erase y, 2 + 1) := by
    -- Membership below a pair is comparison of graded indices.
    change I.amalgam.toCellScheme.gradedIndex gE ≤ _; rw [hgE]; decide +kernel
  -- 1. The catalogue entry `b₀` at the grade `2` and its strip.
  have hsv11 : IsSelfVisible 1 (Q.{u} 1 1) := isSelfVisible_Q.mpr le_rfl
  have hsv22 : IsSelfVisible 2 (Q.{u} 1 2) := isSelfVisible_Q.mpr le_rfl
  have hcondP : VisibilityReplaceFixedOfLT (Q.{u} 1 1) ⊥ := fun h ↦ absurd h (not_lt.mpr bot_le)
  set P : Fin I.amalgam.card → Label.{u} := fun d ↦
    tripleLabelling (Q 1 1) (Q 1 2) (Q 1 1) (Q 1 2) ⊥ (I.amalgam.toCellScheme.gradedIndex d)
    with hP
  obtain ⟨hPC, hPD⟩ := isLawfulBelow_tripleLabelling (I := I) hIL hIR hsv11 hsv22 hsv11 hsv22
    (isSelfVisible_bot 3) bot_le hcondP bot_le bot_le
  have hPC2 : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last (3 + 1)), 2) fun d ↦ P d :=
    hPC.mono (X := (univ.erase (Fin.last 4), 2)) ⟨subset_rfl, by omega⟩
  have hPD2 : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 3)), 2)
      fun d ↦ P d :=
    hPD.mono (X := (univ.erase (Fin.castSucc (Fin.last 3)), 2)) ⟨subset_rfl, by omega⟩
  obtain ⟨t, hb₀, ht⟩ := Seed.exists_orbitCode_mem_catalogue_two I (w := P) hPC2 hPD2
  have hP₁ : P d₁ = Q 1 1 := by simp only [hP, tripleLabelling, hd₁, hk₁]; rfl
  set b₀ := orbitCode 2 t with hb₀_def
  set β₁ := orbitMap 2 t (Q 1 1) with hβ₁_def
  set φ := orbitMap 2 t (Q 1 2) with hφ_def
  have hb₀old (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 2) :
      b₀ (I.towerEmbed 1 d) =
        tripleLabelling β₁ φ β₁ φ ⊥ (I.amalgam.toCellScheme.gradedIndex d) := by
    rw [hb₀_def, orbitCode_apply, ht d hd, hP]
    dsimp only
    rw [tripleLabelling_map (f := orbitMap 2 t) orbitMap_bot, orbitMap_bot]
  have hb₀₁ : b₀ (I.towerEmbed 1 d₁) = β₁ := by
    rw [hb₀old d₁ (by omega), hd₁]; simp only [tripleLabelling, hk₁]; rfl
  have hb₀₂ : b₀ (I.towerEmbed 1 d₂) = β₁ := by
    rw [hb₀old d₂ (by omega), hd₂]; simp only [tripleLabelling, hk₂]; rfl
  have hb₀L := (Scheme.mem_catalogue.mp hb₀).1
  have hβ₁sv1 : IsSelfVisible 1 β₁ := by
    have := hb₀L.orderly (I.towerEmbed 1 d₁)
    rwa [Seed.grade_towerEmbed, hg₁, hb₀₁] at this
  have hφsv2 : IsSelfVisible 2 φ := by
    have := hb₀L.orderly (I.towerEmbed 1 sC)
    have hφs : tripleLabelling β₁ φ β₁ φ ⊥ (({0, 1, 2, 3} : Finset (Fin 5)), 2) = φ := by
      simp only [tripleLabelling, hks]; rfl
    rwa [Seed.grade_towerEmbed, hgs, hb₀old sC (by omega), hsC, hφs] at this
  have hβφ : β₁ ≤ φ := monotone_orbitMap 2 t (Q_le_Q (by omega))
  have hkey2 : IsOrbitKey 2 t (Q 1 1) := by
    have := isOrbitKey_of_not_isSelfVisible (k := 2) (w := t) (d := I.towerEmbed 1 d₁)
      (by rw [ht d₁ (by omega), hP₁, isSelfVisible_Q]; omega)
    rwa [ht d₁ (by omega), hP₁] at this
  set B := codeBlock 2 t (Q 1 1) with hB_def
  have hB : 1 ≤ B := by
    have hnat : ¬ (IsOrbitKey 2 t (Q 1 1) ∧ visibilityReplace 2 2 (Q.{u} 1 1) = gridPoint 2 0) := by
      rintro ⟨-, h⟩
      rw [Q, gridPoint, visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast,
        WithBot.coe_inj, WithTop.coe_inj] at h
      have := (omega0_mul_add_natCast_le_iff (a := ((1 : ℕ) : Ordinal.{u}))
        (b := ((0 : ℕ) : Ordinal.{u}))).mp h.le
      rcases this with h' | ⟨h', -⟩
      · exact absurd h' (by simp)
      · exact absurd h' (by simp)
    have h1 := le_codeBlock hnat
    have h2 := one_le_keyRank hkey2.isKey
    omega
  have hβ₁eq :
      β₁ = ((ω * (B : Ordinal.{u}) + ((1 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u}) := by
    rw [hβ₁_def, orbitMap_of_isOrbitKey hkey2, gridPoint, Q, moveToBlock_omega0_mul_add]
    rfl
  set h₂ := visibilityReplace 2 2 β₁ with hh₂_def
  have hh₂ : h₂ = gridPoint 2 B := visibilityReplace_orbitMap (Q_ne_bot 1 1)
  have hβ₁h₂ : β₁ < h₂ := by
    rw [hh₂, hβ₁eq, gridPoint, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    exact add_lt_add_right (by exact_mod_cast (by omega : (1 : ℕ) < 2)) _
  -- The extension `r₂` of `b₀` through the layer at the grade `2`, at the cap `h₂`.
  obtain ⟨r₂, hr₂, hr₂b, hr₂cap⟩ : ∃ r : (I.tower 2).toCellScheme.below (univ, 2) → Label.{u},
      (I.tower 2).rows.IsLawfulBelow (univ, 2) r ∧
      (∀ d (hd : (I.tower 1).toCellScheme.grade d ≤ 2),
        r ⟨Fin.castAdd _ d, Scheme.castAdd_mem_below (hS := I.not_univ_succ_le_tower 1) hd⟩ =
          b₀ d) ∧
      ∀ x, min (r x) h₂ = min ((I.tower 1).fieldRow 2 b₀ x.1) h₂ :=
    Scheme.exists_extension_fieldLayer (S := I.tower 1) (k := 2)
    (hS := I.not_univ_succ_le_tower 1) (p := b₀) (hb₀L.isLawfulBelow _) hb₀ (h := h₂)
    (by rw [hh₂]; exact isSelfVisible_gridPoint 2 _)
    (by rw [hh₂]; exact bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot 2 _))
    (.inl (by rw [hh₂]; exact isShort_gridPoint 2 _)) (fun _ _ ↦ rfl)
  -- 2. The labelling `p₃` of `T 2`: `r₂` below `(univ, 2)`, and `γ` at the live old cells of
  -- grade `3`.
  set γ : Label.{u} := gridPoint 4 (B - 1) with hγ_def
  have hγsv3 : IsSelfVisible 3 γ := (isSelfVisible_gridPoint 4 _).mono (by omega)
  have hγ0 : γ ≠ ⊥ := gridPoint_ne_bot 4 _
  have hγβ : γ < β₁ := by
    rw [hγ_def, hβ₁eq, gridPoint, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    exact omega0_mul_add_natCast_lt (by exact_mod_cast (by omega : B - 1 < B)) _ _
  have hγφ : γ ≤ φ := hγβ.le.trans hβφ
  set L₃ : Fin I.amalgam.card → Label.{u} := fun d ↦
    tripleLabelling β₁ φ β₁ φ γ (I.amalgam.toCellScheme.gradedIndex d) with hL₃
  obtain ⟨hL₃C, hL₃D⟩ := isLawfulBelow_tripleLabelling (I := I) hIL hIR hβ₁sv1 hφsv2 hβ₁sv1
    hφsv2 hγsv3 hγφ (fun h ↦ absurd h (not_lt.mpr hγβ.le)) hγβ.le hγφ
  set W : Fin (I.tower 2).card → Label.{u} := Function.extend (I.towerEmbed 2) L₃ (fun _ ↦ ⊥)
    with hW
  have hWe (d : Fin I.amalgam.card) : W (I.towerEmbed 2 d) = L₃ d :=
    (I.towerEmbed 2).injective.extend_apply _ _ _
  set p₃ : Fin (I.tower 2).card → Label.{u} := fun e ↦
    if he : e ∈ (I.tower 2).toCellScheme.below (univ, 2) then r₂ ⟨e, he⟩ else W e with hp₃
  have hold2 (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 2) :
      r₂ ⟨I.towerEmbed 2 d, I.towerEmbed_mem_below hd⟩ = L₃ d := by
    refine (hr₂b (I.towerEmbed 1 d) (by rw [Seed.grade_towerEmbed]; exact hd)).trans ?_
    rw [hb₀old d hd, hL₃]
    exact tripleLabelling_eq_of_le_two hd _ _ _ _ _ _
  have hpW (z : Fin (3 + 2)) (e : Fin (I.tower 2).card)
      (he : e ∈ (I.tower 2).toCellScheme.below (univ.erase z, 2 + 1)) : p₃ e = W e := by
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 2 e fun hu ↦
      Seed.ne_univ_erase z (univ_subset_iff.mp (hu.ge.trans he.1))
    rw [hp₃]
    dsimp only
    split_ifs with hu
    · have hd : I.amalgam.toCellScheme.grade d ≤ 2 := (I.grade_towerEmbed 2 d).symm.trans_le hu.2
      rw [hWe, ← hold2 d hd]
    · rfl
  have hWlaw (z : Fin (3 + 2)) (hL : I.amalgam.rows.IsLawfulBelow (univ.erase z, 2 + 1)
      fun d ↦ L₃ d) :
      (I.tower 2).rows.IsLawfulBelow (univ.erase z, 2 + 1) fun e ↦ p₃ e := by
    have hW' : (I.tower 2).rows.IsLawfulBelow (univ.erase z, 2 + 1) fun e ↦ W e := by
      rw [I.isLawfulBelow_tower_iff (Seed.ne_univ_erase z)]
      simpa only [hWe] using hL
    convert hW' using 1
    exact funext fun e ↦ hpW z e e.2
  have hp₃V : (I.tower 2).rows.IsLawfulBelow (univ, 2) fun e ↦ p₃ e := by
    convert hr₂ using 1
    funext e
    rw [hp₃]; exact dite_eq_left e.2
  have hp₃L : (I.tower 2).rows.IsLawfulBelow (univ, 2 + 1) fun e ↦ p₃ e :=
    Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, 2 + 1)) (V := (univ, 2))
      (W := (univ.erase y, 2 + 1)) (hWlaw x hL₃C) hp₃V (hWlaw y hL₃D)
      (I.mem_below_cover_tower hx hy hxy)
  set t₃ := (I.tower 2).toCellScheme.splice 3 (fun _ ↦ ⊥) p₃ with ht₃_def
  set a := orbitCode 3 t₃ with ha_def
  have ha : a ∈ (I.tower 2).catalogue (2 + 1) := Scheme.orbitCode_splice_bot_mem_catalogue hp₃L
  have ht₃L : (I.tower 2).rows.IsLawful t₃ := Scheme.isLawful_splice_bot hp₃L
  have ht₃below (e : Fin (I.tower 2).card) (he : e ∈ (I.tower 2).toCellScheme.below (univ, 2)) :
      t₃ e = r₂ ⟨e, he⟩ := by
    rw [ht₃_def, CellScheme.splice_of_le (he.2.trans (by omega)), hp₃]
    exact dite_eq_left he
  have ht₃old (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      t₃ (I.towerEmbed 2 d) = L₃ d := by
    rw [ht₃_def, CellScheme.splice_of_le (by rw [Seed.grade_towerEmbed]; exact hd), hp₃]
    dsimp only
    split_ifs with hu
    · exact hold2 d ((I.grade_towerEmbed 2 d).symm.trans_le hu.2)
    · exact hWe d
  -- The cap `h`: the code of `γ`.
  have ht₃g : t₃ (I.towerEmbed 2 gE) = γ := by
    rw [ht₃old gE (by omega), hL₃]; dsimp only; rw [hgE]; simp only [tripleLabelling, hkg]; rfl
  set h := orbitMap 3 t₃ γ with hh_def
  have hkeyγ : IsKey 3 t₃ γ := ⟨I.towerEmbed 2 gE, by rw [ht₃g]; exact hγ0, by rw [ht₃g]⟩
  have hhsv : IsSelfVisible 3 h := (isSelfVisible_orbitMap_iff hγ0).mpr (.inr hγsv3)
  have hhgrid : h = gridPoint 3 (codeBlock 3 t₃ γ) := by
    rw [← visibilityReplace_orbitMap hγ0]; exact hhsv.symm
  have hhs : IsShort 3 h := isShort_orbitMap _
  have hhbot : ⊥ < h := by
    rw [hhgrid]; exact bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot 3 _)
  have hlow (z : Fin (I.tower 2).card) (hz : visibilityReplace 3 3 (t₃ z) < γ) : a z < h := by
    by_cases hz0 : t₃ z = ⊥
    · rw [ha_def, orbitCode_apply, hz0, orbitMap_bot]; exact hhbot
    have hcb := codeBlock_lt_codeBlock hz0 hkeyγ (by rwa [hγsv3])
    rw [ha_def, orbitCode_apply, hhgrid]
    exact (orbitMap_le_gridPoint _).trans_lt (gridPoint_lt_gridPoint.mpr hcb)
  -- The labels of `a` at the old cells.
  set A₃ := orbitMap 3 t₃ β₁ with hA₃_def
  set F₃ := orbitMap 3 t₃ φ with hF₃_def
  have haold (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      a (I.towerEmbed 2 d) =
        tripleLabelling A₃ F₃ A₃ F₃ h (I.amalgam.toCellScheme.gradedIndex d) := by
    rw [ha_def, orbitCode_apply, ht₃old d hd, hL₃]
    exact tripleLabelling_map (f := orbitMap 3 t₃) orbitMap_bot _ _ _ _ _ _
  have hhA : h ≤ A₃ := monotone_orbitMap 3 t₃ hγβ.le
  have hAF : A₃ ≤ F₃ := monotone_orbitMap 3 t₃ hβφ
  have hA₃top : A₃ ≠ ⊤ := orbitMap_ne_top _
  have hA₃d₁ : a (I.towerEmbed 2 d₁) = A₃ := by
    rw [haold d₁ (by omega), hd₁]; simp only [tripleLabelling, hk₁]; rfl
  have hA₃sv : IsSelfVisible 1 A₃ := by
    have := (Scheme.mem_catalogue.mp ha).1.orderly (I.towerEmbed 2 d₁)
    rwa [Seed.grade_towerEmbed, hg₁, hA₃d₁] at this
  -- `A₃` has finite part `1`, so `VisibilityReplaceFixedOfLT A₃ ⊤`.
  have hL₃d₁ : L₃ d₁ = β₁ := by
    rw [hL₃]; dsimp only; rw [hd₁]; simp only [tripleLabelling, hk₁]; rfl
  have hkey3 : IsOrbitKey 3 t₃ β₁ := by
    have hns : ¬ IsSelfVisible 3 (t₃ (I.towerEmbed 2 d₁)) := by
      rw [ht₃old d₁ (by omega), hL₃d₁]
      intro hsv
      have h2 : IsSelfVisible 2 β₁ := hsv.mono (by omega)
      rw [hh₂_def] at hβ₁h₂
      exact absurd h2.symm hβ₁h₂.ne
    have := isOrbitKey_of_not_isSelfVisible hns
    rwa [ht₃old d₁ (by omega), hL₃d₁] at this
  have hA₃eq : A₃ = ((ω * ((codeBlock 3 t₃ β₁ : ℕ) : Ordinal.{u}) + ((1 : ℕ) : Ordinal.{u}) :
      Ordinal.{u}) : Label.{u}) := by
    rw [hA₃_def, orbitMap_of_isOrbitKey hkey3]
    conv_lhs => arg 2; rw [hβ₁eq]
    rw [gridPoint, moveToBlock_omega0_mul_add]
  have hcondA₃ : VisibilityReplaceFixedOfLT A₃ ⊤ := fun _ ↦ by
    rw [hA₃eq, visibilityReplace_coe, Ordinal.visibilityReplace_omega0_mul_add_natCast]
    simp
  -- 4. The prescription `w_C`.
  set wC : Fin I.amalgam.card → Label.{u} := fun d ↦
    tripleLabelling A₃ ⊤ ⊤ ⊤ ⊤ (I.amalgam.toCellScheme.gradedIndex d) with hwC_def
  have hwC : I.amalgam.rows.IsLawfulBelow (univ.erase x, 2 + 1) fun d ↦ wC d :=
    (isLawfulBelow_tripleLabelling (I := I) hIL hIR hA₃sv (isSelfVisible_top 2)
      (isSelfVisible_top 1) (isSelfVisible_top 2) (isSelfVisible_top 3) le_rfl hcondA₃ le_rfl
      le_rfl).1
  have hag : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, 2 + 1),
      min (wC d) h = min (a (I.towerEmbed 2 d)) h := by
    intro d hd
    rw [haold d hd.2, hwC_def]
    dsimp only
    unfold tripleLabelling
    generalize tripleKind (I.amalgam.toCellScheme.gradedIndex d) = c
    fin_cases c <;> simp [min_eq_right hhA, min_eq_right (hhA.trans hAF)]
  -- 5. The existential two-face lift.
  obtain ⟨wD, hwD, hDE, -, r, hr, hrw, hra⟩ :=
    H x hx y hy hxy a ha h hhsv hhs hhbot wC hwC hag
  have hwDg : wD gE = ⊤ := by
    rw [hDE gE hgC hgD, hwC_def]; dsimp only; rw [hgE]; simp only [tripleLabelling, hkg]; rfl
  have hwD₂ : wD d₂ = ⊤ := top_le_iff.mp (hwDg ▸ le_of_isLawfulBelow_right hIR hwD hd₂ hgE)
  -- Availability at `sC`, labelled `⊤`: a new cell `u` at `(univ, 2)`.
  obtain ⟨-, hloc, havail⟩ := Rows.isLawfulBelow_iff_forall.mp (Rows.isLawfulBelow_extendBot.mpr hr)
  obtain ⟨t0, ht0⟩ := I.exists_gradedIndex_eq_univ_tower 1
  have hsCm : I.towerEmbed 2 sC ∈ (I.tower 2).toCellScheme.below (univ, 2) :=
    I.towerEmbed_mem_below (by omega)
  have hwsC : Rows.extendBot (univ, 2) r (I.towerEmbed 2 sC) = ⊤ := by
    rw [Rows.extendBot_of_mem r hsCm, hrw sC (by omega), ite_eq_left hsCC, hwC_def]
    dsimp only; rw [hsC]; simp only [tripleLabelling, hks]; rfl
  obtain ⟨u, hu, hle⟩ := havail (I.towerEmbed 2 sC) t0 ht0.le
    (by rw [show (I.tower 2).toCellScheme.scope t0 = univ from congrArg Prod.fst ht0]
        exact subset_univ _)
    (by rw [Seed.grade_towerEmbed, hgs]; exact (congrArg Prod.snd ht0).symm)
  have hu' : (I.tower 2).toCellScheme.gradedIndex u = (univ, 2) := hu.trans ht0
  have hum : u ∈ (I.tower 2).toCellScheme.below (univ, 2) := hu'.le
  have hRu : Rows.extendBot (univ, 2) r u = ⊤ := top_le_iff.mp (hwsC ▸ hle)
  have hru : r ⟨u, hum⟩ = ⊤ := (Rows.extendBot_of_mem r hum).symm.trans hRu
  have hau : h ≤ a u := by
    have := hra ⟨u, hum⟩
    rw [hru, min_top_left] at this
    exact min_eq_right_iff.mp this.symm
  -- 3. So the key of `t₃ u` is at least `γ`, and `r₂ u` is at least the strip cap `h₂`.
  have hkeyu : γ ≤ visibilityReplace 3 3 (t₃ u) :=
    not_lt.mp fun hlt ↦ absurd hau (not_le.mpr (hlow u hlt))
  obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := I.tower 1) (k := 2)
    (hS := I.not_univ_succ_le_tower 1) (u := u) hu'
  have hcap := hr₂cap ⟨_, hum⟩
  rw [Scheme.fieldRow_natAdd] at hcap
  obtain ⟨hAHmem, hagree⟩ := agreementHeight_spec (bot_mem_grid _ _) b₀
    ((I.tower 1).catalogueEntry 2 i)
  have hh₂u : h₂ ≤ r₂ ⟨_, hum⟩ := by
    by_contra hlt
    rw [not_le] at hlt
    rw [min_eq_left hlt.le] at hcap
    set AH := agreementHeight ((I.tower 1).fieldGrid 2) b₀ ((I.tower 1).catalogueEntry 2 i)
      with hAH
    have hAHlt : AH < h₂ := by
      by_contra hge
      rw [not_lt] at hge
      rw [min_eq_right hge] at hcap
      exact absurd hcap hlt.ne
    rw [min_eq_left hAHlt.le] at hcap
    rw [ht₃below _ hum, hcap] at hkeyu
    rcases mem_grid.mp hAHmem with h0 | ⟨c, -, hc⟩
    · rw [h0, visibilityReplace_bot] at hkeyu
      exact absurd hkeyu (not_le.mpr (bot_lt_iff_ne_bot.mpr hγ0))
    · rw [hc, visibilityReplace_three_gridPoint_two] at hkeyu
      have hcB : c < B := by
        rw [hc, hh₂] at hAHlt; exact gridPoint_lt_gridPoint.mp hAHlt
      exact absurd hkeyu (not_le.mpr (gridPoint_three_lt_gridPoint_four hcB))
  have hah := le_of_min_eq_of_le hcap hh₂u
  have hagree₂ (e : Fin (I.tower 1).card) :
      min (b₀ e) h₂ = min ((I.tower 1).catalogueEntry 2 i e) h₂ := by
    calc min (b₀ e) h₂ = min (min (b₀ e) (agreementHeight ((I.tower 1).fieldGrid 2) b₀
          ((I.tower 1).catalogueEntry 2 i))) h₂ := by rw [min_assoc, min_eq_right hah]
      _ = min (min ((I.tower 1).catalogueEntry 2 i e) (agreementHeight
          ((I.tower 1).fieldGrid 2) b₀ ((I.tower 1).catalogueEntry 2 i))) h₂ := by
          rw [hagree e]
      _ = _ := by rw [min_assoc, min_eq_right hah]
  have he₁ : (I.tower 1).catalogueEntry 2 i (I.towerEmbed 1 d₁) = β₁ :=
    eq_of_min_eq_of_lt (by rw [← hagree₂, hb₀₁]) hβ₁h₂
  have he₂ : (I.tower 1).catalogueEntry 2 i (I.towerEmbed 1 d₂) = β₁ :=
    eq_of_min_eq_of_lt (by rw [← hagree₂, hb₀₂]) hβ₁h₂
  -- Locality at `u`.
  have hrow (d : Fin I.amalgam.card)
      (hd : I.towerEmbed 2 d ∈ (I.tower 2).toCellScheme.below
        ((I.tower 2).toCellScheme.gradedIndex (Fin.natAdd _ i))) :
      (I.tower 2).rows.row (Fin.natAdd _ i) ⟨I.towerEmbed 2 d, hd⟩ =
        (I.tower 1).catalogueEntry 2 i (I.towerEmbed 1 d) := by
    have := Scheme.fieldLayer_row_natAdd (S := I.tower 1) (k := 2)
      (hS := I.not_univ_succ_le_tower 1) i ⟨I.towerEmbed 2 d, hd⟩
    exact this.trans (Scheme.fieldRow_castAdd _ _)
  have hm (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 2) :
      I.towerEmbed 2 d ∈ (I.tower 2).toCellScheme.below
        ((I.tower 2).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [hu']; exact I.towerEmbed_mem_below hd
  have hlocu := hloc _ hum
  have h21 := hlocu.le_of_le (d := ⟨I.towerEmbed 2 d₂, hm d₂ (by omega)⟩)
    (d' := ⟨I.towerEmbed 2 d₁, hm d₁ (by omega)⟩)
    (by rw [hrow, hrow, he₁, he₂])
    (by simp only [Seed.grade_towerEmbed, hg₁, hg₂, le_refl])
  simp only at h21
  have hle₁ : I.amalgam.toCellScheme.grade d₁ ≤ 2 := by omega
  have hle₂ : I.amalgam.toCellScheme.grade d₂ ≤ 2 := by omega
  rw [Rows.extendBot_of_mem r (I.towerEmbed_mem_below hle₂),
    Rows.extendBot_of_mem r (I.towerEmbed_mem_below hle₁),
    hRu, hrw d₂ hle₂, hrw d₁ hle₁, ite_eq_right hd₂C, ite_eq_left hd₁C, hwD₂, hwC_def] at h21
  simp only [hd₁, tripleLabelling, hk₁, min_top_right] at h21
  exact hA₃top (top_le_iff.mp h21)

/-- **`2FL∃(2)` fails for the asymmetric seed.** -/
theorem not_twoFaceLiftExists_two_seedL : ¬ (seedL α).TwoFaceLiftExists 2 :=
  not_twoFaceLiftExists_two_of rfl rfl

end Refutation

/-- **The invariant of the tower fails at the grade `3` for the asymmetric seed**: it would give
`2FL∃(2)` (`Seed.twoFaceLiftExists_of_towerInvariant`). -/
theorem not_towerInvariant_three_seedL (α : Ordinal.{u}) : ¬ (seedL α).TowerInvariant 3 :=
  fun h ↦ not_twoFaceLiftExists_two_seedL ((seedL α).twoFaceLiftExists_of_towerInvariant h)

/-- **Nor at the top grade `4`** (`Seed.towerInvariant_top_iff`): the tower of the asymmetric seed
is not a completion below the full grade (its top scheme is not bountiful). -/
theorem not_towerInvariant_top_seedL (α : Ordinal.{u}) : ¬ (seedL α).TowerInvariant (3 + 1) :=
  fun h ↦ not_twoFaceLiftExists_two_seedL
    ((seedL α).towerInvariant_top_iff.mp h 2 le_rfl (by omega))

/-- **`2FL∃(j)` at the grades `2 ≤ j < m` fails as a statement about every legal seed**, at every
stage: the tower does not complete every seed (`Seed.towerInvariant_top_iff`). -/
theorem not_forall_twoFaceLiftExists (α : Ordinal.{u}) :
    ¬ ∀ (m : ℕ) (I : Seed.{u} α m) (j : ℕ), 2 ≤ j → j < m → I.TwoFaceLiftExists j :=
  fun h ↦ not_twoFaceLiftExists_two_seedL (h 3 (seedL α) 2 le_rfl (by omega))

/-- **The raised union fill fails at the grade `2` for the asymmetric seed**: the invariant at the
grade `2` holds (from `2FL(1)`), and with it the raised union fill would give `2FL∃(2)`
(`Seed.twoFaceLiftExists_of_raisedUnionFill`). -/
theorem not_raisedUnionFill_two_seedL (α : Ordinal.{u}) : ¬ (seedL α).RaisedUnionFill 2 := fun h ↦
  not_twoFaceLiftExists_two_seedL ((seedL α).twoFaceLiftExists_of_raisedUnionFill
    ((seedL α).towerInvariant_succ (by omega) (seedL α).towerInvariant_one
      (seedL α).twoFaceLift_one) h)

/-- **Both per-seed hypotheses of the library fail as well**: `2FL(2)` (it would give `2FL∃(2)`,
`2 ≤ m = 3`) and deadness at the grade `3` (with the invariant at `2`). -/
theorem not_twoFaceLift_or_deadAt_seedL (α : Ordinal.{u}) :
    ¬ ((seedL α).TwoFaceLift 2 ∨ (seedL α).DeadAt 2) := by
  rintro (h | h)
  · exact not_twoFaceLiftExists_two_seedL ((seedL α).twoFaceLiftExists_of_twoFaceLift (by omega) h)
  · exact not_twoFaceLiftExists_two_seedL ((seedL α).twoFaceLiftExists_of_deadAt
      ((seedL α).towerInvariant_succ (by omega) (seedL α).towerInvariant_one
        (seedL α).twoFaceLift_one) h)

end VaughtConjecture.TwoFaceLiftExistsCounterexample

end

-- VaughtConjecture.Extension.ProfileCatalogue
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CapTransport
-- import VaughtConjecture.Extension.MultiLayerStep
-- import VaughtConjecture.Extension.TwoFaceLiftExistsCounterexample

/-!
# Profile catalogues on five points, tested at the configuration of the seedL refutation

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`; here
a catalogue of new cells indexed by profiles of the whole amalgam, tested at the seeds of the
coatom types `TL` and `T5`, where the tower of the step fails); semantic contract, items 2–4.

Let `I` be a seed on five points (`m = 3`), with coatoms `C = {0, 1, 2, 3}` (`coatomC`) and
`D = {0, 1, 2, 4}` (`coatomD`).

**Profiles and catalogues.**  A *profile* (`Profile`) is a labelling of all the cells of the
amalgam of `I`, of every grade, the cells of grade above the grade of the catalogue included.  The
*bounded value set* at the bound `N` consists, at the cells of grade `k`, of `⊥` and the grid
points `ω * b + k` with `b ≤ N` (`Label.grid k N`); a profile is *normalized* (`IsNormalized`) when
its values lie in it.  The *grade-`j` cut* of the amalgam is the set of its cells of grade at most
`j`; a profile is *lawful on the grade-`j` cut* (`IsCutLawful`) when it is lawful below `(C, j)`
and below `(D, j)`, its values above the grade `j` being unconstrained.  The *profile catalogue at
the grade `j`* (`catalogue I N j`) is the finite set of normalized profiles lawful on the
grade-`j` cut.

**The profile scheme** (`profileScheme I N J`, literally `OrderedLayer.multiLayerScheme` with the
multiplicities `mult I N J` and the rows `rows I N J`).  For `1 ≤ j ≤ J` it has one new cell at
`(univ, j)` per entry of the catalogue at the grade `j` (`mult`, `entry`), and none above the
grade `J`.  The row of the new cell of a profile `P` reads every old cell by `P` and every new cell
by the *agreement height* (`Label.agreementHeight`) of `P` and the profile of that cell in the
*cut grid* `Label.grid 3 (N + 1)` (`cutGrid`), computed over all the cells of the amalgam
(`rows_multiOldCell`, `rows_multiNewCell`).

**Two departures from the construction it is meant to test.**  (1) The rows at lower new cells are
agreement heights of whole profiles, not a selected section of the profile (a fixed extension
operator through the lower layers with capped agreement).  (2) Profiles are normalized into a fixed
bounded value set, whereas `roadmap/README.md`, Layer 3, 3.1, (R6), 2.5 directs indexing by
rank-normalized (canonical) patterns, as in the canonical field layer.  So this module does not test
that construction as intended; it tests this scheme.

**Ambient labellings.**  A capped lift from `(C, 3)` into `(univ, 3)` (`CellScheme.Rows.CappedLift`)
keeps, at a cap, the capped observation of a labelling lawful below `(univ, 3)`, the *ambient
labelling*.  The ambient labellings used here are *field labellings* (`fieldLabelling`,
`isLawfulBelow_fieldLabelling`): old labels `L` lawful below `(C, 3)` and `(D, 3)`, and at the new
cells the agreement heights of a profile `P` of the catalogues of the grades `1 ≤ j ≤ J`, equal to
`L` up to the grade `J`; they are lawful below `(univ, 3)` by the ultrametric inequality
(`Label.agreementHeight_tri`).

**The test**, for every seed whose coatom types are `TL` and `T5` (the hypotheses of
`TwoFaceLiftExistsCounterexample.not_twoFaceLiftExists_two_of`, `seedL` among them).  Profiles of
five parameters are `tripleProfile A_C F_C A_D F_D G` (`CaseSplitCounterexample.tripleLabelling`
at the graded indices).  The *tie profile* `(ω + 1, ω + 2, ω + 1, ω + 2, 3)` reads `({3}, 1)` and
`({4}, 1)` alike, as the catalogue entry `b₀` of the refutation does.  A capped lift from `(C, 3)`
at a prescription `(A, ⊤, ⊤)` on `C` with `A ≠ ⊤` reaches its cap at a new cell at `(univ, 2)`
whose profile reads `({3}, 1)` strictly below `({4}, 1)` (`exists_separating_of_lift`, steps 4
and 5 of the refutation).

* **Top layer `2`: the refutation transfers** (`not_exists_lift_two`, `not_cappedLift_two`, every
  `N ≥ 1`).  At the field labelling of the tie profile with `4` at the live cells of grade `3`
  (`isLawfulBelow_ambientTwo`), the cap `4`, its label at `({0, 1, 2}, 3)`, and the prescription
  `(ω + 1, ⊤, ⊤)`, no capped lift exists: a profile reading `({3}, 1)` strictly below `({4}, 1)`
  has agreement height at most `3` with the tie profile (`agreementHeight_tie_lt_capFour`), since
  agreement heights are grid points `ω * b + 3` and the tie value `ω + 1` has finite part `1`; the
  cap `4` lies between, as `ω * (B - 1) + 4` does in the refutation.  No cell of grade at most `2`
  reads `({0, 1, 2}, 3)`, so the values of profiles there cannot raise these agreement heights.
* **Top layer `3`: the refuting ambient is excluded** (`not_isLawfulBelow_three`, `N ≥ 2`).  No
  labelling lawful below `(univ, 3)` carries the labels of the top layer `2` at `(univ, 2)` with a
  label at least `4` at `({0, 1, 2}, 3)`: a new cell `w` at `(univ, 3)` reads that cell at the value
  `G_w` of its profile, and a profile of the catalogue at the grade `2`, other than the tie profile,
  agreeing with the profile of `w` capped at `G_w` then carries a label at least `4`.  That the
  rows at the grade `3` see the cap in general is argued from this and `not_exists_lift_two`, not
  compiled.
* **The configured tie lift** (`exists_lift_tie`, every top layer `J ≤ 3`, every `N ≥ 3`).  At the
  field labelling of the tie profile with its own cap `3` at `({0, 1, 2}, 3)` and the prescription
  `(ω + 1, ⊤, ⊤)`, a capped lift exists.  This configuration is not the refuted one (the cap is `3`,
  not `4`, so the seedL mechanism is absent by construction), the lift exists with the top layer
  `2` as well, and it is one ambient labelling and one cap, not the lift at every ambient
  labelling.  At `N = 1`, `J = 3` the same configuration has no lift (`not_exists_lift_tie_one`;
  for every `J ≥ 2`, `not_exists_lift_tie_one_of_two_le`); `N = 2` is open.
* **Top layer `3` at the top of the bounded value set: the lift fails** (`not_exists_lift_top`,
  `not_cappedLift_three`, every `N ≥ 1`; the lift fails at every top layer `J ≥ 2` as well,
  `not_exists_lift_top_of_two_le`).  At the field labelling of the top profile
  `(ω * N + 1, ω * N + 2, ω * N + 1, ω * N + 2, ω * (N - 1) + 3)`, the cap `ω * (N - 1) + 3` and the
  prescription `(ω * N + 1, ⊤, ⊤)`, no capped lift exists: a profile reading `({3}, 1)` strictly
  below `({4}, 1)` and reaching the cap would need a normalized value of grade `1` above
  `ω * N + 1` (`agreementHeight_top_lt`).  It is not the seedL mechanism.  The flat catalogue over
  a fixed alphabet also fails to lift capped, at the top of its alphabet
  (`SmallArityExamples.not_cappedLift_flatRows`, with different combinatorics); the two failures
  are proved separately, and neither is derived from the other.

**The fields of `Seed.MultiLayerStep` for the profile scheme** (with top layer `J = 2` or `3`).
`pos` fails by construction (`mult I N J 3 = 0`: no new cell at `(univ, 4)`), so neither scheme can
be a completion below the full grade as it stands; `row_lt` (coding) and `isLawfulBelow_row`
(consistency) are not proved; of the capped lifts, `cappedLift_left` at `k = 3` is refuted
(`not_cappedLift_two`, `not_cappedLift_three`) and every other one is not proved;
`exists_isLawful` is not proved.

**Status.**  Compiled in this repository (theorem named): the statements named above.  Argued, not
formalized: that the rows at the grade `3` see the cap in general; that the transfer at the top
layer `2` holds for every grid of agreement heights self-visible at the grade `2`, since such a
grid point at most a label of finite part `1` lies in a lower block.  Prospective (a proposed
repair, until its preservation properties compile): normalization by rank, leaving room above every
normalized value, against the failure at the top of the bounded value set.  Prospective: the fields
of `Seed.MultiLayerStep` listed above as not proved, the capped lift at every ambient labelling, and
a completion below the full grade by profile catalogues for every seed.  Nothing here gives a
completion for any seed, `StageType.HasApexCoatomExtensions`, or hypothesis 8 of the main theorem;
the uniform completion stays open.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The new cells have the shape of [Kni26, Definition 4.3.14] (cells of full scope indexed by
patterns of the cells below, rows between them given by meet heights); the patterns here are
profiles of the whole amalgam, and neither printed proof of [Kni26, Lemma 4.3.16] or
[Kni26, Lemma 4.3.20] is used.
-/

universe u

namespace VaughtConjecture.ProfileCatalogue

open Finset Label CellScheme OrderedLayer
open Ordinal hiding univ

variable {α : Ordinal.{u}} (I : Seed.{u} α 3) (N : ℕ)

/-! ### Profiles and their catalogues -/

/-- A **profile**: a labelling of all the cells of the amalgam, of every grade. -/
abbrev Profile : Type (u + 1) := Fin I.amalgam.card → Label.{u}

/-- A profile is **normalized** at the bound `N` when its value at every cell of grade `k` lies in
the grid at grade `k` with block bound `N`: `⊥` or a grid point `ω * b + k` with `b ≤ N`. -/
def IsNormalized (P : Profile I) : Prop :=
  ∀ d, P d ∈ grid (I.amalgam.toCellScheme.grade d) N

/-- The **grade-`j` cut** of the amalgam is the set of its cells of grade at most `j`; each lies
below `(C, j)` or below `(D, j)`.  A profile is **lawful on the grade-`j` cut** when it is lawful
below `(C, j)` and below `(D, j)`; its values at the cells of grade above `j` are not
constrained. -/
def IsCutLawful (j : ℕ) (P : Profile I) : Prop :=
  I.amalgam.rows.IsLawfulBelow (coatomC, j) (fun d ↦ P d) ∧
    I.amalgam.rows.IsLawfulBelow (coatomD, j) (fun d ↦ P d)

open Classical in
/-- The **profile catalogue at the grade `j`**: the normalized profiles lawful on the grade-`j`
cut.  It is finite, since the grids are. -/
noncomputable def catalogue (j : ℕ) : Finset (Profile I) :=
  (Fintype.piFinset fun d ↦ grid (I.amalgam.toCellScheme.grade d) N).filter (IsCutLawful I j)

variable {I N}

/-- Membership in the catalogue: normalized and lawful on the cut. -/
theorem mem_catalogue {j : ℕ} {P : Profile I} :
    P ∈ catalogue I N j ↔ IsNormalized I N P ∧ IsCutLawful I j P := by
  classical
  simp [catalogue, IsNormalized, Fintype.mem_piFinset]

variable (I N)

/-- The `i`-th entry of the catalogue at the grade `j`, in the order of `Finset.equivFin`, and the
profile constantly `⊥` past its size. -/
noncomputable def entry (j i : ℕ) : Profile I :=
  if h : i < (catalogue I N j).card then ((catalogue I N j).equivFin.symm ⟨i, h⟩ : Profile I)
  else fun _ ↦ ⊥

variable {I N}

/-- The entries of the catalogue below its size are in it. -/
theorem entry_mem {j i : ℕ} (hi : i < (catalogue I N j).card) :
    entry I N j i ∈ catalogue I N j := by
  rw [entry, dite_eq_left hi]
  exact ((catalogue I N j).equivFin.symm ⟨i, hi⟩).2

/-- Every profile of the catalogue is an entry below its size. -/
theorem exists_entry_eq {j : ℕ} {P : Profile I} (hP : P ∈ catalogue I N j) :
    ∃ i, i < (catalogue I N j).card ∧ entry I N j i = P := by
  refine ⟨(catalogue I N j).equivFin ⟨P, hP⟩, ((catalogue I N j).equivFin ⟨P, hP⟩).2, ?_⟩
  rw [entry, dite_eq_left ((catalogue I N j).equivFin ⟨P, hP⟩).2]
  simp

/-- A profile of the catalogue at a grade is in the catalogue at every lower grade. -/
theorem mem_catalogue_of_le {j j' : ℕ} {P : Profile I} (hP : P ∈ catalogue I N j) (hj : j' ≤ j) :
    P ∈ catalogue I N j' := by
  obtain ⟨hn, hC, hD⟩ := mem_catalogue.mp hP
  exact mem_catalogue.mpr ⟨hn, hC.mono (X := (coatomC, j')) ⟨subset_rfl, hj⟩,
    hD.mono (X := (coatomD, j')) ⟨subset_rfl, hj⟩⟩

variable (I N)

/-! ### The profile scheme -/

/-- The multiplicities of the profile scheme with top layer `J`: one new cell at `(univ, k + 1)`
per entry of the catalogue at the grade `k + 1` for `k + 1 ≤ J`, and none above. -/
noncomputable def mult (J : ℕ) (k : Fin 4) : ℕ :=
  if (k : ℕ) < J then (catalogue I N ((k : ℕ) + 1)).card else 0

/-- The profile of the cell with index `z` of the profile scheme with top layer `J`: the entry of
the catalogue that the new cell of that index carries.  It is not used at the old cells. -/
noncomputable def cellProfile (J z : ℕ) : Profile I :=
  if z < I.amalgam.card + mult I N J 0 then entry I N 1 (z - I.amalgam.card)
  else if z < I.amalgam.card + mult I N J 0 + mult I N J 1 then
    entry I N 2 (z - I.amalgam.card - mult I N J 0)
  else if z < I.amalgam.card + mult I N J 0 + mult I N J 1 + mult I N J 2 then
    entry I N 3 (z - I.amalgam.card - mult I N J 0 - mult I N J 1)
  else entry I N 4 (z - I.amalgam.card - mult I N J 0 - mult I N J 1 - mult I N J 2)

/-- The cut grid: the grid at the grade `3` with block bound `N + 1`. -/
noncomputable abbrev cutGrid : Finset Label.{u} := grid 3 (N + 1)

/-- The rows of the profile scheme: the new cell of an entry `P` reads every old cell by `P` and
every new cell by the agreement height of `P` and its profile in the cut grid. -/
noncomputable def rows (J : ℕ) : MultiRows I (mult I N J) := fun k i z ↦
  if hz : (z : ℕ) < I.amalgam.card then entry I N ((k : ℕ) + 1) i ⟨z, hz⟩
  else agreementHeight (cutGrid N) (entry I N ((k : ℕ) + 1) i) (cellProfile I N J z)

/-- **The profile scheme with top layer `J`**: the amalgam followed by one new cell at
`(univ, j)` per entry of the catalogue at the grade `j`, for `1 ≤ j ≤ min J 4`, with the rows
`rows I N J`. -/
noncomputable abbrev profileScheme (J : ℕ) : Scheme.{u} 5 :=
  multiLayerScheme I (mult I N J) (rows I N J)

variable {I N} {J : ℕ}

/-- There are new cells of grade `k + 1` only for `k < J`. -/
theorem lt_of_lt_mult {k : Fin 4} (i : Fin (mult I N J k)) : (k : ℕ) < J := by
  by_contra h
  have := i.isLt
  simp [mult, h] at this

/-- For `k < J`, the multiplicity at `(univ, k + 1)` is the size of the catalogue there. -/
theorem mult_of_lt {k : Fin 4} (hk : (k : ℕ) < J) :
    mult I N J k = (catalogue I N ((k : ℕ) + 1)).card := by
  unfold mult; exact ite_eq_left hk

/-- The index of a new cell is below the size of its catalogue. -/
theorem lt_card_of_lt_mult {k : Fin 4} (i : Fin (mult I N J k)) :
    (i : ℕ) < (catalogue I N ((k : ℕ) + 1)).card :=
  mult_of_lt (lt_of_lt_mult i) ▸ i.isLt

/-- The profile of a new cell of grade `k + 1` is in the catalogue at the grade `k + 1`. -/
theorem entry_mem_of_lt_mult {k : Fin 4} (i : Fin (mult I N J k)) :
    entry I N ((k : ℕ) + 1) i ∈ catalogue I N ((k : ℕ) + 1) :=
  entry_mem (lt_card_of_lt_mult i)

/-- The new cell of grade `k + 1` with index `i` carries the entry `i` of the catalogue at the
grade `k + 1`. -/
theorem cellProfile_multiNewCell (k : Fin 4) (i : Fin (mult I N J k)) :
    cellProfile I N J (multiNewCell I (mult I N J) k i) = entry I N ((k : ℕ) + 1) i := by
  match k, i with
  | ⟨0, _⟩, i =>
    have hi : (i : ℕ) < mult I N J 0 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile I N J (I.amalgam.card + i) = _
    rw [cellProfile, ite_eq_left (by omega)]
    congr 1; omega
  | ⟨1, _⟩, i =>
    have hi : (i : ℕ) < mult I N J 1 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile I N J (I.amalgam.card + mult I N J 0 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  | ⟨2, _⟩, i =>
    have hi : (i : ℕ) < mult I N J 2 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile I N J (I.amalgam.card + mult I N J 0 + mult I N J 1 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  | ⟨3, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change cellProfile I N J (I.amalgam.card + mult I N J 0 + mult I N J 1 + mult I N J 2 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega

/-- The value of a new cell index is at least the number of cells of the amalgam. -/
theorem le_val_multiNewCell (k : Fin 4) (i : Fin (mult I N J k)) :
    I.amalgam.card ≤ (multiNewCell I (mult I N J) k i : ℕ) := by
  match k, i with
  | ⟨0, _⟩, i => exact Nat.le_add_right _ _
  | ⟨1, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult I N J 0 + i; omega
  | ⟨2, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult I N J 0 + mult I N J 1 + i; omega
  | ⟨3, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult I N J 0 + mult I N J 1 + mult I N J 2 + i; omega

/-- **The row of a new cell at an old cell** is its profile there. -/
theorem rows_multiOldCell (k : Fin 4) (i : ℕ) (d : Fin I.amalgam.card) :
    rows I N J k i (multiOldCell I (mult I N J) d) = entry I N ((k : ℕ) + 1) i d := by
  rw [rows, dite_eq_left (show (multiOldCell I (mult I N J) d : ℕ) < I.amalgam.card from d.isLt)]
  rfl

/-- **The row of a new cell at a new cell** is the agreement height of their profiles in the cut
grid. -/
theorem rows_multiNewCell (k : Fin 4) (i : ℕ) (k' : Fin 4) (i' : Fin (mult I N J k')) :
    rows I N J k i (multiNewCell I (mult I N J) k' i') =
      agreementHeight (cutGrid N) (entry I N ((k : ℕ) + 1) i) (entry I N ((k' : ℕ) + 1) i') := by
  rw [rows, dite_eq_right (fun h ↦ absurd h (not_lt.mpr (le_val_multiNewCell k' i'))),
    cellProfile_multiNewCell]

/-! ### Field labellings -/

variable (I N J) in
/-- The **field labelling** of `L` and `P`: `L` at the old cells, and at a new cell the agreement
height of `P` and its profile in the cut grid. -/
noncomputable def fieldLabelling (L P : Profile I) (z : Fin (multiCard I (mult I N J))) :
    Label.{u} :=
  if hz : (z : ℕ) < I.amalgam.card then L ⟨z, hz⟩
  else agreementHeight (cutGrid N) P (cellProfile I N J z)

/-- The field labelling at an old cell. -/
theorem fieldLabelling_multiOldCell (L P : Profile I) (d : Fin I.amalgam.card) :
    fieldLabelling I N J L P (multiOldCell I (mult I N J) d) = L d := by
  rw [fieldLabelling,
    dite_eq_left (show (multiOldCell I (mult I N J) d : ℕ) < I.amalgam.card from d.isLt)]
  rfl

/-- The field labelling at a new cell: the agreement height of `P` and its profile. -/
theorem fieldLabelling_multiNewCell (L P : Profile I) (k : Fin 4) (i : Fin (mult I N J k)) :
    fieldLabelling I N J L P (multiNewCell I (mult I N J) k i) =
      agreementHeight (cutGrid N) P (entry I N ((k : ℕ) + 1) i) := by
  rw [fieldLabelling, dite_eq_right (fun h ↦ absurd h (not_lt.mpr (le_val_multiNewCell k i))),
    cellProfile_multiNewCell]

/-- The members of the cut grid are at most its ceiling `ω * (N + 1) + 3`. -/
theorem agreementHeight_le_ceiling (P Q : Profile I) :
    agreementHeight (cutGrid N) P Q ≤ gridPoint 3 (N + 1) :=
  le_gridPoint_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) P Q).1

/-- A profile has the ceiling of the cut grid as agreement height with itself. -/
theorem agreementHeight_self_eq (P : Profile I) :
    agreementHeight (cutGrid N) P P = gridPoint 3 (N + 1) :=
  agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) P

/-- **The field labelling is lawful below `(univ, 3)`.**  Let `L` be lawful below `(C, 3)` and
`(D, 3)`, at most the ceiling of the cut grid, and equal to `P` at the cells of grade at most
`J`, and let `P` be an entry of the catalogue at every grade `1 ≤ j ≤ J`.  The row of the new
cell of a profile `P'` reads by `P'` and the field labelling reads by `P`: the two agree capped at
the agreement height of `P` and `P'`, the label of that cell, at the old cells by its definition
and at the new cells by the ultrametric inequality
(`Label.agreementHeight_tri`); availability into `(univ, j)` is given by the cell of `P`, whose
label is the ceiling. -/
theorem isLawfulBelow_fieldLabelling {L P : Profile I}
    (hLC : I.amalgam.rows.IsLawfulBelow (coatomC, 3) fun d ↦ L d)
    (hLD : I.amalgam.rows.IsLawfulBelow (coatomD, 3) fun d ↦ L d)
    (hLP : ∀ d, I.amalgam.toCellScheme.grade d ≤ J → L d = P d)
    (hL : ∀ d, L d ≤ gridPoint 3 (N + 1))
    (hP : ∀ j, 1 ≤ j → j ≤ J → P ∈ catalogue I N j) :
    (profileScheme I N J).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
      fun z ↦ fieldLabelling I N J L P z := by
  classical
  have hold (B : Finset (Fin 5)) (hB : B ≠ univ)
      (hLB : I.amalgam.rows.IsLawfulBelow (B, 3) fun d ↦ L d) :
      (profileScheme I N J).rows.IsLawfulBelow (B, 3) fun z ↦ fieldLabelling I N J L P z := by
    refine (isLawfulBelow_multiOldCell_iff hB).mpr ?_
    simpa only [fieldLabelling_multiOldCell] using hLB
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp (hold coatomC (by decide) hLC)
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp (hold coatomD (by decide) hLD)
  have hceil (z : Fin (multiCard I (mult I N J))) :
      fieldLabelling I N J L P z ≤ gridPoint 3 (N + 1) := by
    rcases multiCell_cases (r := rows I N J) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rw [fieldLabelling_multiOldCell]; exact hL d
    · rw [fieldLabelling_multiNewCell]; exact agreementHeight_le_ceiling _ _
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · rcases multiCell_cases (r := rows I N J) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi hz (scope_multiOldCell_ne d) with h | h
      exacts [hoC _ h, hoD _ h]
    · rw [fieldLabelling_multiNewCell]
      exact (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) _ _).1).mono hz.2
  · rcases multiCell_cases (r := rows I N J) s with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi hs (scope_multiOldCell_ne d) with h | h
      exacts [hlC _ h, hlD _ h]
    · have hkJ := lt_of_lt_mult i
      have hκv : IsSelfVisible ((k : ℕ) + 1)
          (agreementHeight (cutGrid N) P (entry I N ((k : ℕ) + 1) i)) :=
        (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) _ _).1).mono
          (by have := hs.2; rw [gradedIndex_multiNewCell] at this; exact this)
      refine ⟨constStepSuppressor ((k : ℕ) + 1) _, id,
        ⟨antitone_constStepSuppressor _ _, isSelfVisible_constStepSuppressor hκv, rfl,
          monotone_id, fun _ _ _ _ _ ↦ rfl⟩, fun t ↦ ?_⟩
      have htk : (profileScheme I N J).toCellScheme.grade t ≤ (k : ℕ) + 1 :=
        t.2.2.trans_eq (congrArg Prod.snd (gradedIndex_multiNewCell (r := rows I N J) k i))
      rw [row_multiNewCell, constStepSuppressor_of_le _ htk, id]
      obtain ⟨t, ht⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      rw [fieldLabelling_multiNewCell]
      rcases multiCell_cases (r := rows I N J) t with ⟨d, rfl⟩ | ⟨k', i', rfl⟩
      · rw [grade_multiOldCell] at htk
        rw [fieldLabelling_multiOldCell, rows_multiOldCell, hLP d (by omega)]
        exact (agreementHeight_spec (bot_mem_grid 3 _) _ _).2 d
      · rw [fieldLabelling_multiNewCell, rows_multiNewCell]
        exact agreementHeight_tri (bot_mem_grid 3 _) _ _ _
  · rcases multiCell_cases (r := rows I N J) t with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi ht (scope_multiOldCell_ne d) with h | h
      exacts [haC s _ h hst hg, haD s _ h hst hg]
    · have hkJ := lt_of_lt_mult i
      obtain ⟨i', hi', he⟩ := exists_entry_eq (hP ((k : ℕ) + 1) (by omega) (by omega))
      have hi'm : i' < mult I N J k := by rwa [mult_of_lt hkJ]
      refine ⟨multiNewCell I (mult I N J) k ⟨i', hi'm⟩, by
        rw [gradedIndex_multiNewCell, gradedIndex_multiNewCell], ?_⟩
      rw [fieldLabelling_multiNewCell]
      -- The profile of the cell `u` is the entry `i'`.
      change _ ≤ agreementHeight (cutGrid N) P (entry I N ((k : ℕ) + 1) i')
      rw [he, agreementHeight_self_eq]
      exact hceil s

/-! ### The seeds of `TL` and `T5`: the test -/

section Test

open TwoFaceLiftExistsCounterexample (TL VisibilityReplaceFixedOfLT exists_cell_TL
  le_of_isLawfulBelow_right)
open CaseSplitCounterexample (T5 tripleLabelling tripleKind liveG liveG_three)

variable (I) in
/-- The **profile of five parameters**: `tripleLabelling AC FC AD FD G` read at the graded
indices of the amalgam, that is `A_C`, `F_C` at the live cells of grade `1`, `2` of `C`, `A_D`,
`F_D` at those of `D`, `G` at the live cells of grade `3`, and `⊥` elsewhere. -/
noncomputable def tripleProfile (AC FC AD FD G : Label.{u}) : Profile I :=
  fun d ↦ tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d)

/-- A profile of five parameters at a cell. -/
theorem tripleProfile_apply (AC FC AD FD G : Label.{u}) (d : Fin I.amalgam.card) :
    tripleProfile I AC FC AD FD G d =
      tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d) := rfl

/-- `tripleLabelling` at a graded index of a given kind. -/
private theorem tripleLabelling_of_kind {AC FC AD FD G : Label.{u}} {X : Finset (Fin 5) × ℕ}
    {c : Fin 6} (h : tripleKind X = c) :
    tripleLabelling AC FC AD FD G X = ![⊥, AC, FC, AD, FD, G] c := by
  rw [tripleLabelling, h]

/-- The live graded indices of the first coatom have grade `1` or `2`. -/
private theorem liveC_snd : ∀ Y ∈ TwoFaceLiftCounterexample.liveC, Y.2 = 1 ∨ Y.2 = 2 := by decide

/-- The live graded indices of the second coatom have grade `1` or `2`. -/
private theorem liveD_snd : ∀ Y ∈ TwoFaceLiftCounterexample.liveD, Y.2 = 1 ∨ Y.2 = 2 := by decide

/-- The kinds of `tripleKind` have the grades of their parameters. -/
private theorem snd_of_tripleKind (X : Finset (Fin 5) × ℕ) :
    (tripleKind X = 1 ∨ tripleKind X = 3 → X.2 = 1) ∧
      (tripleKind X = 2 ∨ tripleKind X = 4 → X.2 = 2) ∧ (tripleKind X = 5 → X.2 = 3) := by
  unfold tripleKind
  by_cases hC : X ∈ TwoFaceLiftCounterexample.liveC
  · rcases liveC_snd X hC with h | h <;> simp [hC, h]
  · by_cases hD : X ∈ TwoFaceLiftCounterexample.liveD
    · rcases liveD_snd X hD with h | h <;> simp [hC, hD, h]
    · by_cases hG : X ∈ liveG
      · simp [hC, hD, hG, liveG_three X hG]
      · simp [hC, hD, hG]

/-- A profile of five parameters is normalized when its parameters are. -/
theorem isNormalized_tripleProfile {AC FC AD FD G : Label.{u}} (hAC : AC ∈ grid 1 N)
    (hFC : FC ∈ grid 2 N) (hAD : AD ∈ grid 1 N) (hFD : FD ∈ grid 2 N) (hG : G ∈ grid 3 N) :
    IsNormalized I N (tripleProfile I AC FC AD FD G) := by
  intro d
  obtain ⟨h13, h24, h5⟩ := snd_of_tripleKind (I.amalgam.toCellScheme.gradedIndex d)
  -- The grade of `d` is the second component of its graded index.
  change tripleLabelling AC FC AD FD G (I.amalgam.toCellScheme.gradedIndex d) ∈
    grid (I.amalgam.toCellScheme.gradedIndex d).2 N
  unfold tripleLabelling
  generalize tripleKind (I.amalgam.toCellScheme.gradedIndex d) = c at h13 h24 h5
  fin_cases c <;> simp_all [bot_mem_grid]

/-! #### The parameters of the test -/

/-- The value `ω + 1` of the tie profile at the live cells of grade `1` of both coatoms. -/
noncomputable abbrev tieA : Label.{u} := gridPoint 1 1

/-- The value `ω + 2` of the tie profile at the live cells of grade `2`. -/
noncomputable abbrev tieF : Label.{u} := gridPoint 2 1

/-- The value `3` of the tie profile at the live cells of grade `3`. -/
noncomputable abbrev tieG : Label.{u} := gridPoint 3 0

/-- The cap `4`, strictly between the largest agreement height `3` of the tie profile with a
profile that separates `({3}, 1)` and `({4}, 1)` and the value `ω + 1` of the tie profile there. -/
noncomputable abbrev capFour : Label.{u} := gridPoint 4 0

variable (I) in
/-- The **tie profile**: `ω + 1` at the live cells of grade `1` of both coatoms (so it reads
`({3}, 1)` and `({4}, 1)` alike), `ω + 2` at those of grade `2`, `3` at those of grade `3`. -/
noncomputable abbrev tieProfile : Profile I := tripleProfile I tieA tieF tieA tieF tieG

variable (I) in
/-- The old labels of the ambient labelling at the top layer `2`: the tie profile, except `4` at
the live cells of grade `3`. -/
noncomputable abbrev twoOld : Profile I := tripleProfile I tieA tieF tieA tieF capFour

variable (I N) in
/-- **The prescription `(A, ⊤, ⊤)` on `C`**: `A` at the live cells of grade `1` of `C` and `⊤` at
the other live cells, read at the graded indices of the profile scheme with top layer `J`. -/
noncomputable def prescription (J : ℕ) (A : Label.{u}) (z : Fin (profileScheme I N J).card) :
    Label.{u} :=
  tripleLabelling A ⊤ ⊤ ⊤ ⊤ ((profileScheme I N J).toCellScheme.gradedIndex z)

/-- The prescription at an old cell. -/
theorem prescription_multiOldCell (A : Label.{u}) (d : Fin I.amalgam.card) :
    prescription I N J A (multiOldCell I (mult I N J) d) =
      tripleLabelling A ⊤ ⊤ ⊤ ⊤ (I.amalgam.toCellScheme.gradedIndex d) := by
  rw [prescription, gradedIndex_multiOldCell]

/-- The old labels of the ambient labelling at the top layer `2` lie below the ceiling. -/
theorem twoOld_le (hN : 1 ≤ N) (d : Fin I.amalgam.card) : twoOld I d ≤ gridPoint 3 (N + 1) := by
  -- The old label at `d` is `tripleLabelling` at the graded index of `d`.
  change tripleLabelling tieA tieF tieA tieF capFour (I.amalgam.toCellScheme.gradedIndex d) ≤ _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex] <;> omega

/-- The tie profile lies below every grid point of grade `3` past the block `0`. -/
theorem tieProfile_lt {b : ℕ} (hb : 1 ≤ b) (d : Fin I.amalgam.card) :
    tieProfile I d < gridPoint 3 b := by
  -- The tie profile at `d` is `tripleLabelling` at the graded index of `d`.
  change tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d) < _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;>
    simp [bot_lt_iff_ne_bot, gridPoint_ne_bot, gridPoint_lt_gridPoint_iff_lex] <;> omega

/-- **The agreement cut below the cap.**  A profile other than the tie profile has agreement
height with it at most `3`, below the cap `4`: an agreement height at least `4` is a grid point
`ω * b + 3` with `b ≥ 1`, above every value of the tie profile, at which the agreement is
equality. -/
theorem agreementHeight_tie_lt_capFour {Q : Profile I} (hQ : Q ≠ tieProfile I) :
    agreementHeight (cutGrid N) (tieProfile I) Q < capFour := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨hmem, hag⟩ := agreementHeight_spec (bot_mem_grid 3 (N + 1)) (tieProfile I) Q
  rcases mem_grid.mp hmem with h0 | ⟨b, -, hb⟩
  · rw [h0] at hge; exact gridPoint_ne_bot 4 0 (le_bot_iff.mp hge)
  · rw [hb, gridPoint_le_gridPoint_iff_lex] at hge
    refine hQ (funext fun d ↦ eq_of_min_eq_of_lt (hag d) ?_)
    rw [hb]; exact tieProfile_lt (by omega) d

/-- The tie profile with the value at the live cells of grade `1` of `D` raised to `ω * 2 + 1`. -/
noncomputable abbrev raisedProfile : Profile I :=
  tripleProfile I tieA tieF (gridPoint 1 2) tieF tieG

/-- The profile of the cells of full scope that read `({3}, 1)` strictly below `({4}, 1)`, used for
the lift at the top layer `3`: `ω + 1` at the live cells of grade `1` of `C`, `ω * 3 + 1`,
`ω * 3 + 2` at the other live cells of grade `1` and `2`, and `ω * 2 + 3` at those of grade `3`. -/
noncomputable abbrev liftProfile : Profile I :=
  tripleProfile I tieA (gridPoint 2 3) (gridPoint 1 3) (gridPoint 2 3) (gridPoint 3 2)

/-- The start `ω * 2` of the block `2`, the threshold of the reduction in the lift. -/
noncomputable abbrev blockTwo : Ordinal.{u} := ω * ((2 : ℕ) : Ordinal.{u})

/-- The start `ω * 2` of the block `2` is a limit. -/
private theorem isSuccPrelimit_blockTwo : Order.IsSuccPrelimit blockTwo.{u} :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)

/-- The grid points of the blocks `0` and `1` lie below `ω * 2`. -/
private theorem gridPoint_lt_blockTwo {k b : ℕ} (hb : b < 2) :
    gridPoint.{u} k b < (blockTwo : Label.{u}) := by
  rw [gridPoint, WithBot.coe_lt_coe, WithTop.coe_lt_coe, blockTwo]
  simpa using omega0_mul_add_natCast_lt (Nat.cast_lt.mpr hb) k 0

/-- The grid points of the blocks from `2` on lie at or above `ω * 2`. -/
private theorem blockTwo_le_gridPoint {k b : ℕ} (hb : 2 ≤ b) :
    (blockTwo : Label.{u}) ≤ gridPoint k b := by
  rw [gridPoint, WithBot.coe_le_coe, WithTop.coe_le_coe, blockTwo]
  exact (mul_le_mul_right (Nat.cast_le.mpr hb) ω).trans le_self_add

/-- The reduction to the block `2` keeps a label capped at `3`. -/
private theorem min_reduce_tieG (x : Label.{u}) : min (reduce blockTwo x) tieG = min x tieG := by
  by_cases hx : x < (blockTwo : Label.{u})
  · rw [reduce_of_lt hx]
  · rw [reduce_of_le (not_lt.mp hx), min_top_left, min_eq_right]
    exact ((gridPoint_lt_blockTwo (by omega)).trans_le (not_lt.mp hx)).le

/-- The reduction to the block `2` is a witness bounded by the grade `3`. -/
private theorem isWitness_reduce_blockTwo : IsWitness (stepSuppressor.{u} 3) (reduce blockTwo) :=
  ⟨(IsWitness.id_step 3).antitone, (IsWitness.id_step 3).isSelfVisible, reduce_bot,
    monotone_reduce _, fun x k _ i _ ↦ reduce_visibilityReplace isSuccPrelimit_blockTwo k i x⟩

/-- **The ambient labelling at the top layer `2` agrees with the prescription capped at `4`**
below `(C, 3)`: they differ only at live cells where both are at least `4`. -/
theorem min_ambientTwo_eq (z : (profileScheme I N 2).toCellScheme.below (coatomC, 3)) :
    min (fieldLabelling I N 2 (twoOld I) (tieProfile I) z) capFour =
      min (prescription I N 2 tieA z) capFour := by
  obtain ⟨d, hd⟩ := exists_eq_multiOldCell (r := rows I N 2) (z := z.1) fun h ↦ by
    have h1 : (profileScheme I N 2).toCellScheme.scope z.1 ⊆ coatomC := z.2.1
    rw [h] at h1
    exact absurd h1 (by decide)
  rw [hd, fieldLabelling_multiOldCell, prescription_multiOldCell]
  -- The old label at `d` is `tripleLabelling` at the graded index of `d`.
  change min (tripleLabelling tieA tieF tieA tieF capFour (I.amalgam.toCellScheme.gradedIndex d))
    capFour = _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex]

/-- The tie profile lies below the ceiling of the cut grid. -/
theorem tieProfile_le (d : Fin I.amalgam.card) : tieProfile I d ≤ gridPoint 3 (N + 1) :=
  (tieProfile_lt (by omega) d).le

/-- The lift profile lies below the ceiling of the cut grid, for `N ≥ 3`. -/
theorem liftProfile_le (hN : 3 ≤ N) (d : Fin I.amalgam.card) :
    liftProfile (I := I) d ≤ gridPoint 3 (N + 1) := by
  -- The lift profile at `d` is `tripleLabelling` at the graded index of `d`.
  change tripleLabelling tieA (gridPoint 2 3) (gridPoint 1 3) (gridPoint 2 3) (gridPoint 3 2)
    (I.amalgam.toCellScheme.gradedIndex d) ≤ _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex] <;> omega

/-- The lift profile and the tie profile agree capped at `3`. -/
theorem min_liftProfile_eq (d : Fin I.amalgam.card) :
    min (liftProfile (I := I) d) tieG = min (tieProfile I d) tieG := by
  -- Both profiles at `d` are `tripleLabelling` at the graded index of `d`.
  change min (tripleLabelling tieA (gridPoint 2 3) (gridPoint 1 3) (gridPoint 2 3) (gridPoint 3 2)
    (I.amalgam.toCellScheme.gradedIndex d)) tieG =
      min (tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d)) tieG
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex]

/-- The raised profile and the tie profile agree capped at `3`. -/
theorem min_raisedProfile_eq (d : Fin I.amalgam.card) :
    min (raisedProfile (I := I) d) tieG = min (tieProfile I d) tieG := by
  -- Both profiles at `d` are `tripleLabelling` at the graded index of `d`.
  change min (tripleLabelling tieA tieF (gridPoint 1 2) tieF tieG
    (I.amalgam.toCellScheme.gradedIndex d)) tieG =
      min (tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d)) tieG
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex]

/-- The reduction to the block `2` sends the lift profile to the prescription. -/
theorem reduce_liftProfile (d : Fin I.amalgam.card) :
    reduce blockTwo (liftProfile (I := I) d) =
      tripleLabelling tieA ⊤ ⊤ ⊤ ⊤ (I.amalgam.toCellScheme.gradedIndex d) := by
  -- The lift profile at `d` is `tripleLabelling` at the graded index of `d`.
  change reduce blockTwo (tripleLabelling tieA (gridPoint 2 3) (gridPoint 1 3) (gridPoint 2 3)
    (gridPoint 3 2) (I.amalgam.toCellScheme.gradedIndex d)) = _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c
  · exact reduce_bot
  · exact reduce_of_lt (gridPoint_lt_blockTwo (by omega))
  all_goals exact reduce_of_le (blockTwo_le_gridPoint (by omega))

/-- **The field labelling of the tie profile agrees with the prescription `(ω + 1, ⊤, ⊤)` capped
at `3`** below `(C, 3)`, at every top layer `J`. -/
theorem min_ambientTie_eq (z : (profileScheme I N J).toCellScheme.below (coatomC, 3)) :
    min (fieldLabelling I N J (tieProfile I) (tieProfile I) z) tieG =
      min (prescription I N J tieA z) tieG := by
  obtain ⟨d, hd⟩ := exists_eq_multiOldCell (r := rows I N J) (z := z.1) fun h ↦ by
    have h1 : (profileScheme I N J).toCellScheme.scope z.1 ⊆ coatomC := z.2.1
    rw [h] at h1
    exact absurd h1 (by decide)
  rw [hd, fieldLabelling_multiOldCell, prescription_multiOldCell]
  -- The tie profile at `d` is `tripleLabelling` at the graded index of `d`.
  change min (tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d))
    tieG = _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex]

variable (I) in
/-- The **top profile** at the bound `N`: `ω * N + 1` at the live cells of grade `1` of
both coatoms, the largest normalized value there, `ω * N + 2` at those of grade `2`, and
`ω * (N - 1) + 3` at those of grade `3`, the largest normalized value below `ω * N + 1`. -/
noncomputable abbrev topProfile (N : ℕ) : Profile I :=
  tripleProfile I (gridPoint 1 N) (gridPoint 2 N) (gridPoint 1 N) (gridPoint 2 N)
    (gridPoint 3 (N - 1))

/-- The top profile lies below the ceiling of the cut grid. -/
theorem topProfile_le (d : Fin I.amalgam.card) : topProfile I N d ≤ gridPoint 3 (N + 1) := by
  -- The top profile at `d` is `tripleLabelling` at the graded index of `d`.
  change tripleLabelling (gridPoint 1 N) (gridPoint 2 N) (gridPoint 1 N) (gridPoint 2 N)
    (gridPoint 3 (N - 1)) (I.amalgam.toCellScheme.gradedIndex d) ≤ _
  unfold tripleLabelling
  generalize tripleKind _ = c
  fin_cases c <;> simp [gridPoint_le_gridPoint_iff_lex]

/-- **The ambient labelling of the top profile agrees with the prescription `(ω * N + 1, ⊤, ⊤)`
capped at `ω * (N - 1) + 3`** below `(C, 3)`. -/
theorem min_ambientTop_eq (hN : 1 ≤ N)
    (z : (profileScheme I N 3).toCellScheme.below (coatomC, 3)) :
    min (fieldLabelling I N 3 (topProfile I N) (topProfile I N) z) (gridPoint 3 (N - 1)) =
      min (prescription I N 3 (gridPoint 1 N) z) (gridPoint 3 (N - 1)) := by
  obtain ⟨d, hd⟩ := exists_eq_multiOldCell (r := rows I N 3) (z := z.1) fun h ↦ by
    have h1 : (profileScheme I N 3).toCellScheme.scope z.1 ⊆ coatomC := z.2.1
    rw [h] at h1
    exact absurd h1 (by decide)
  rw [hd, fieldLabelling_multiOldCell, prescription_multiOldCell]
  -- The top profile at `d` is `tripleLabelling` at the graded index of `d`.
  change min (tripleLabelling (gridPoint 1 N) (gridPoint 2 N) (gridPoint 1 N) (gridPoint 2 N)
    (gridPoint 3 (N - 1)) (I.amalgam.toCellScheme.gradedIndex d)) (gridPoint 3 (N - 1)) = _
  unfold tripleLabelling
  generalize tripleKind _ = c
  have h₁ : gridPoint.{u} 3 (N - 1) ≤ gridPoint 1 N := gridPoint_le_gridPoint_iff_lex.mpr (by omega)
  have h₂ : gridPoint.{u} 3 (N - 1) ≤ gridPoint 2 N := gridPoint_le_gridPoint_iff_lex.mpr (by omega)
  fin_cases c <;> simp [min_eq_right h₁, min_eq_right h₂]

/-- **The agreement cut below the top cap.**  A normalized profile `Q` reading `({3}, 1)` strictly
below `({4}, 1)` has agreement height with the top profile below `ω * (N - 1) + 3`: an agreement
height at least `ω * (N - 1) + 3` either lies above `ω * N + 1`, and then `Q` is `ω * N + 1` at both
cells, or is `ω * (N - 1) + 3` itself, and then `Q` at `({3}, 1)` is a normalized value of grade `1`
at least `ω * (N - 1) + 3`, which is `ω * N + 1`, the largest one. -/
theorem agreementHeight_top_lt (hN : 1 ≤ N) {Q : Profile I} (hQ : IsNormalized I N Q)
    {d₁ d₂ : Fin I.amalgam.card}
    (hd₁ : I.amalgam.toCellScheme.gradedIndex d₁ = (({3} : Finset (Fin 5)), 1))
    (hd₂ : I.amalgam.toCellScheme.gradedIndex d₂ = (({4} : Finset (Fin 5)), 1))
    (hsep : Q d₁ < Q d₂) :
    agreementHeight (cutGrid N) (topProfile I N) Q < gridPoint 3 (N - 1) := by
  obtain ⟨hmem, hag⟩ := agreementHeight_spec (bot_mem_grid 3 (N + 1)) (topProfile I N) Q
  have ht₁ : topProfile I N d₁ = gridPoint 1 N := by
    rw [topProfile, tripleProfile_apply, hd₁, tripleLabelling_of_kind (c := 1) (by decide)]; rfl
  have ht₂ : topProfile I N d₂ = gridPoint 1 N := by
    rw [topProfile, tripleProfile_apply, hd₂, tripleLabelling_of_kind (c := 3) (by decide)]; rfl
  have hQ₁ : Q d₁ ∈ grid 1 N := by
    have := hQ d₁; rwa [show I.amalgam.toCellScheme.grade d₁ = 1 from congrArg Prod.snd hd₁] at this
  have hQ₂ : Q d₂ ∈ grid 1 N := by
    have := hQ d₂; rwa [show I.amalgam.toCellScheme.grade d₂ = 1 from congrArg Prod.snd hd₂] at this
  by_contra hge
  rw [not_lt] at hge
  by_cases hlt : gridPoint 1 N < agreementHeight (cutGrid N) (topProfile I N) Q
  · have e₁ := eq_of_min_eq_of_lt (hag d₁) (ht₁ ▸ hlt)
    have e₂ := eq_of_min_eq_of_lt (hag d₂) (ht₂ ▸ hlt)
    rw [e₁, e₂, ht₁, ht₂] at hsep
    exact lt_irrefl _ hsep
  · rw [not_lt] at hlt
    have h₁ := hag d₁
    rw [ht₁, min_eq_right hlt] at h₁
    have hcQ := min_eq_right_iff.mp h₁.symm
    rcases mem_grid.mp hmem with h0 | ⟨b, -, hb⟩
    · rw [h0] at hge; exact gridPoint_ne_bot 3 (N - 1) (le_bot_iff.mp hge)
    rcases mem_grid.mp hQ₁ with h0 | ⟨b₁, hb₁, hb₁e⟩
    · rw [h0, hb] at hcQ; exact gridPoint_ne_bot 3 b (le_bot_iff.mp hcQ)
    rw [hb, gridPoint_le_gridPoint_iff_lex] at hge
    rw [hb, hb₁e, gridPoint_le_gridPoint_iff_lex] at hcQ
    have hN₁ : b₁ = N := by omega
    rw [hb₁e, hN₁] at hsep
    exact absurd (hsep.trans_le (le_gridPoint_of_mem_grid hQ₂)) (lt_irrefl _)

section Seeds

variable (hIL : I.left = TL α) (hIR : I.right = T5 α)
include hIL hIR

/-- **A profile of five parameters is in the catalogue at the grades `j ≤ 3`** when its parameters
are normalized and satisfy the couplings of `TL` (`G ≤ F_C`, `VisibilityReplaceFixedOfLT A_C G`)
and of `T5` (`G ≤ A_D`, `G ≤ F_D`). -/
theorem tripleProfile_mem_catalogue {j : ℕ} (hj : j ≤ 3) {AC FC AD FD G : Label.{u}}
    (hAC : AC ∈ grid 1 N) (hFC : FC ∈ grid 2 N) (hAD : AD ∈ grid 1 N) (hFD : FD ∈ grid 2 N)
    (hG : G ∈ grid 3 N) (hGFC : G ≤ FC) (hcC : VisibilityReplaceFixedOfLT AC G) (hGAD : G ≤ AD)
    (hGFD : G ≤ FD) : tripleProfile I AC FC AD FD G ∈ catalogue I N j := by
  obtain ⟨hC, hD⟩ := TwoFaceLiftExistsCounterexample.isLawfulBelow_tripleLabelling hIL hIR
    (isSelfVisible_of_mem_grid hAC) (isSelfVisible_of_mem_grid hFC)
    (isSelfVisible_of_mem_grid hAD) (isSelfVisible_of_mem_grid hFD)
    (isSelfVisible_of_mem_grid hG) hGFC hcC hGAD hGFD
  exact mem_catalogue.mpr ⟨isNormalized_tripleProfile hAC hFC hAD hFD hG,
    hC.mono (X := (coatomC, j)) ⟨subset_rfl, hj⟩, hD.mono (X := (coatomD, j)) ⟨subset_rfl, hj⟩⟩

/-- The tie profile is in the catalogue at the grades `j ≤ 3`. -/
theorem tieProfile_mem_catalogue (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 3) :
    tieProfile I ∈ catalogue I N j :=
  tripleProfile_mem_catalogue hIL hIR hj (gridPoint_mem_grid hN) (gridPoint_mem_grid hN)
    (gridPoint_mem_grid hN) (gridPoint_mem_grid hN) (gridPoint_mem_grid (Nat.zero_le N))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (fun _ ↦ visibilityReplace_three_one_gridPoint_one 1)
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))

/-- The cells `({3}, 1)`, `({0, 1, 2, 3}, 2)`, `({0, 1, 2}, 3)` and `({4}, 1)` of the amalgam. -/
theorem exists_test_cells : ∃ d₁ sC gE d₂ : Fin I.amalgam.card,
    I.amalgam.toCellScheme.gradedIndex d₁ = (({3} : Finset (Fin 5)), 1) ∧
      I.amalgam.toCellScheme.gradedIndex sC = (({0, 1, 2, 3} : Finset (Fin 5)), 2) ∧
      I.amalgam.toCellScheme.gradedIndex gE = (({0, 1, 2} : Finset (Fin 5)), 3) ∧
      I.amalgam.toCellScheme.gradedIndex d₂ = (({4} : Finset (Fin 5)), 1) := by
  obtain ⟨d₁, h₁⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 3
  obtain ⟨sC, hs⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 15
  obtain ⟨gE, hg⟩ := exists_cell_TL (hIL ▸ I.restrictFace_left) 16
  obtain ⟨d₂, h₂⟩ := CaseSplitCounterexample.exists_cell (hIR ▸ I.restrictFace_right) 3
  exact ⟨d₁, sC, gE, d₂, h₁.trans (by decide +kernel), hs.trans (by decide +kernel),
    hg.trans (by decide +kernel), h₂.trans (by decide +kernel)⟩

/-- **The prescription `(ω * b + 1, ⊤, ⊤)` on `C` is lawful below `(C, 3)`**: the value
`ω * b + 1` has finite part `1`, so the coupling of `TL` holds. -/
theorem isLawfulBelow_prescription (J b : ℕ) :
    (profileScheme I N J).rows.IsLawfulBelow (coatomC, 3)
      fun z ↦ prescription I N J (gridPoint 1 b) z := by
  refine (isLawfulBelow_multiOldCell_iff (by decide)).mpr ?_
  simp only [prescription_multiOldCell]
  exact (TwoFaceLiftExistsCounterexample.isLawfulBelow_tripleLabelling hIL hIR
    (isSelfVisible_gridPoint 1 b) (isSelfVisible_top 2) (isSelfVisible_top 1)
    (isSelfVisible_top 2) (isSelfVisible_top 3) le_rfl
    (fun _ ↦ visibilityReplace_three_one_gridPoint_one b) le_rfl le_rfl).1

/-- **A lift at the prescription `(A, ⊤, ⊤)` reaches its cap at a new cell at `(univ, 2)` whose
profile reads `({3}, 1)` strictly below `({4}, 1)`.**  In the profile scheme with top layer
`J ≥ 2` (bound `N ≥ 1`), let `w` be lawful below `(univ, 3)`, equal to the prescription
`(A, ⊤, ⊤)` below `(C, 3)` with `A ≠ ⊤`, and equal to a labelling `q` capped at `h`.  Then some new
cell at `(univ, 2)` has a profile `Q` with `Q ({3}, 1) < Q ({4}, 1)` and `h ≤ q` there.

This is the argument of `TwoFaceLiftExistsCounterexample.not_twoFaceLiftExists_two_of` (steps 4
and 5) and of `ThinCompletion.exists_separating_cell`, in the profile scheme: `w` is `⊤` at
`({0, 1, 2}, 3)`, hence at `({4}, 1)` by the coupling of `T5`, and `⊤` at
`({0, 1, 2, 3}, 2)`, hence, by availability, at a new cell `u` at `(univ, 2)`; locality at `u`
reads `({3}, 1)` (label `A`) strictly below `({4}, 1)` (label `⊤`); and `w u = ⊤` with the capped
agreement gives `h ≤ q u`. -/
theorem exists_separating_of_lift (hJ : 2 ≤ J) (hN : 1 ≤ N) {A h : Label.{u}} (hA : A ≠ ⊤)
    {q : Fin (profileScheme I N J).card → Label.{u}}
    {w : (profileScheme I N J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u}}
    (hw : (profileScheme I N J).rows.IsLawfulBelow (univ, 3) w)
    (hag : ∀ z, min (w z) h = min (q z) h)
    (hres : ∀ z : (profileScheme I N J).toCellScheme.below (coatomC, 3),
      w (Set.inclusion ((profileScheme I N J).toCellScheme.below_mono
        (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
        z) = prescription I N J A z) :
    ∃ (d₁ d₂ : Fin I.amalgam.card) (i : Fin (mult I N J 1)),
      I.amalgam.toCellScheme.gradedIndex d₁ = (({3} : Finset (Fin 5)), 1) ∧
      I.amalgam.toCellScheme.gradedIndex d₂ = (({4} : Finset (Fin 5)), 1) ∧
      entry I N 2 i d₁ < entry I N 2 i d₂ ∧ h ≤ q (multiNewCell I (mult I N J) 1 i) := by
  classical
  obtain ⟨d₁, sC, gE, d₂, hd₁, hsC, hgE, hd₂⟩ := exists_test_cells hIL hIR
  have hWl := Rows.isLawfulBelow_extendBot.mpr hw
  obtain ⟨-, hloc, havail⟩ := Rows.isLawfulBelow_iff_forall.mp hWl
  set W := Rows.extendBot ((univ : Finset (Fin 5)), 3) w with hW
  have hWC (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.gradedIndex d ≤ (coatomC, 3)) :
      W (multiOldCell I (mult I N J) d) =
        tripleLabelling A ⊤ ⊤ ⊤ ⊤ (I.amalgam.toCellScheme.gradedIndex d) := by
    have hm : multiOldCell I (mult I N J) d ∈
        (profileScheme I N J).toCellScheme.below (coatomC, 3) := multiOldCell_mem_below hd
    have := hres ⟨_, hm⟩
    rw [prescription_multiOldCell] at this
    rw [hW, Rows.extendBot_of_mem w ((profileScheme I N J).toCellScheme.below_mono
      (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩) hm)]
    exact this
  have hWd₁ : W (multiOldCell I (mult I N J) d₁) = A := by
    rw [hWC d₁ (by rw [hd₁]; decide), hd₁, tripleLabelling_of_kind (c := 1) (by decide)]; rfl
  have hWsC : W (multiOldCell I (mult I N J) sC) = ⊤ := by
    rw [hWC sC (by rw [hsC]; decide), hsC, tripleLabelling_of_kind (c := 2) (by decide)]; rfl
  have hWg : W (multiOldCell I (mult I N J) gE) = ⊤ := by
    rw [hWC gE (by rw [hgE]; decide), hgE, tripleLabelling_of_kind (c := 5) (by decide)]; rfl
  have hWd₂ : W (multiOldCell I (mult I N J) d₂) = ⊤ := by
    have hWD : I.amalgam.rows.IsLawfulBelow (coatomD, 2 + 1)
        fun d ↦ W (multiOldCell I (mult I N J) d) :=
      (isLawfulBelow_multiOldCell_iff (r := rows I N J) (w := W) (by decide)).mp
        (hWl.mono (X := (coatomD, 3)) ⟨subset_univ _, le_rfl⟩)
    exact top_le_iff.mp (hWg ▸ le_of_isLawfulBelow_right hIR
      (w := fun d ↦ W (multiOldCell I (mult I N J) d)) hWD hd₂ hgE)
  -- The cell of the tie profile at `(univ, 2)`, and availability from `({0, 1, 2, 3}, 2)`.
  obtain ⟨i₀, hi₀, -⟩ := exists_entry_eq (tieProfile_mem_catalogue hIL hIR hN (j := 2) (by omega))
  have hi₀m : i₀ < mult I N J 1 := by rwa [mult_of_lt (by simp only [Fin.val_one]; omega)]
  obtain ⟨u, hu, hle⟩ := havail (multiOldCell I (mult I N J) sC) _
    (multiNewCell_mem_below (r := rows I N J) ⟨i₀, hi₀m⟩ (by decide))
    (by rw [scope_multiNewCell]; exact subset_univ _)
    (by rw [grade_multiOldCell, grade_multiNewCell]; exact congrArg Prod.snd hsC)
  rw [gradedIndex_multiNewCell] at hu
  obtain ⟨k, i, hk, rfl⟩ := exists_eq_multiNewCell hu
  obtain rfl : k = 1 := Fin.ext (by simp only [Fin.val_one] at hk ⊢; omega)
  have hWu : W (multiNewCell I (mult I N J) 1 i) = ⊤ := top_le_iff.mp (hWsC ▸ hle)
  have hum : multiNewCell I (mult I N J) 1 i ∈
      (profileScheme I N J).toCellScheme.below ((univ : Finset (Fin 5)), 3) :=
    multiNewCell_mem_below i (by decide)
  have hmem (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d = 1) :
      multiOldCell I (mult I N J) d ∈ (profileScheme I N J).toCellScheme.below
        ((profileScheme I N J).toCellScheme.gradedIndex (multiNewCell I (mult I N J) 1 i)) := by
    rw [CellScheme.mem_below, gradedIndex_multiOldCell, gradedIndex_multiNewCell]
    -- The second component of the graded index of `d` is its grade.
    exact ⟨subset_univ _, by change I.amalgam.toCellScheme.grade d ≤ _; simp [hd]⟩
  have hg₁ : I.amalgam.toCellScheme.grade d₁ = 1 := congrArg Prod.snd hd₁
  have hg₂ : I.amalgam.toCellScheme.grade d₂ = 1 := congrArg Prod.snd hd₂
  refine ⟨d₁, d₂, i, hd₁, hd₂, ?_, ?_⟩
  · -- Locality at `u`: its profile reads `({3}, 1)` strictly below `({4}, 1)`.
    by_contra hns
    rw [not_lt] at hns
    have h21 := (hloc _ hum).le_of_le (d := ⟨_, hmem d₂ hg₂⟩) (d' := ⟨_, hmem d₁ hg₁⟩)
      (by rw [row_multiNewCell, row_multiNewCell, rows_multiOldCell, rows_multiOldCell]
          exact hns)
      (by
        -- The grades of the two old cells, read in the profile scheme.
        change (profileScheme I N J).toCellScheme.grade (multiOldCell I (mult I N J) d₁) ≤
          (profileScheme I N J).toCellScheme.grade (multiOldCell I (mult I N J) d₂)
        rw [grade_multiOldCell, grade_multiOldCell, hg₁, hg₂])
    simp only [hWu, hWd₁, hWd₂, min_top_right] at h21
    exact hA (top_le_iff.mp h21)
  · -- The capped agreement at `u`.
    have hcap := hag ⟨_, hum⟩
    rw [show w ⟨_, hum⟩ = ⊤ from (Rows.extendBot_of_mem w hum).symm.trans hWu,
      min_top_left] at hcap
    exact min_eq_right_iff.mp hcap.symm

/-! #### The top layer `2`: the lift fails -/

/-- **The ambient labelling at the top layer `2` is lawful below `(univ, 3)`**: the field labelling
of `twoOld` and the tie profile. -/
theorem isLawfulBelow_ambientTwo (hN : 1 ≤ N) :
    (profileScheme I N 2).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
      fun z ↦ fieldLabelling I N 2 (twoOld I) (tieProfile I) z := by
  have hL := TwoFaceLiftExistsCounterexample.isLawfulBelow_tripleLabelling hIL hIR
    (isSelfVisible_gridPoint 1 1) (isSelfVisible_gridPoint 2 1) (isSelfVisible_gridPoint 1 1)
    (isSelfVisible_gridPoint 2 1) ((isSelfVisible_gridPoint 4 0).mono (by omega))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (fun _ ↦ visibilityReplace_three_one_gridPoint_one 1)
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
  exact isLawfulBelow_fieldLabelling hL.1 hL.2
    (fun d hd ↦ CaseSplitCounterexample.tripleLabelling_eq_of_le_two hd _ _ _ _ _ _)
    (twoOld_le hN) fun j _ hj ↦ tieProfile_mem_catalogue hIL hIR hN (by omega)

/-- **At the top layer `2`, no capped lift exists at the configuration of the seedL
refutation.**  At the ambient labelling `fieldLabelling I N 2 (twoOld I) (tieProfile I)` (lawful,
`isLawfulBelow_ambientTwo`), with the cap `4`, its label at `({0, 1, 2}, 3)`, and the prescription
`(ω + 1, ⊤, ⊤)` on `C`, the ambient label at `({3}, 1)` (lawful, `isLawfulBelow_prescription`; equal
to the ambient labelling capped at `4`, `min_ambientTwo_eq`), no labelling lawful below
`(univ, 3)` restricts to the prescription and agrees with the ambient labelling capped at `4`:
the cell given by `exists_separating_of_lift` has a profile other than the tie profile, whose
agreement height with the tie profile, its ambient label, is at most `3`
(`agreementHeight_tie_lt_capFour`). -/
theorem not_exists_lift_two (hN : 1 ≤ N) :
    ¬ ∃ w : (profileScheme I N 2).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I N 2).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) capFour =
        min (fieldLabelling I N 2 (twoOld I) (tieProfile I) z) capFour) ∧
      ∀ z : (profileScheme I N 2).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I N 2).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I N 2 tieA z := by
  rintro ⟨w, hw, hag, hres⟩
  obtain ⟨d₁, d₂, i, hd₁, hd₂, hsep, hcap⟩ :=
    exists_separating_of_lift hIL hIR le_rfl hN (gridPoint_ne_top 1 1) hw hag hres
  rw [fieldLabelling_multiNewCell] at hcap
  have hne : entry I N 2 i ≠ tieProfile I := by
    intro h
    rw [h] at hsep
    -- The tie profile at the two cells is `tripleLabelling` at their graded indices.
    change tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d₁) <
      tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d₂) at hsep
    rw [hd₁, hd₂, tripleLabelling_of_kind (c := 1) (by decide),
      tripleLabelling_of_kind (c := 3) (by decide)] at hsep
    exact lt_irrefl _ hsep
  exact absurd (agreementHeight_tie_lt_capFour hne) (not_lt.mpr hcap)

/-- **The profile scheme with top layer `2` does not lift capped from `(C, 3)` to
`(univ, 3)`**, for every bound `N ≥ 1`: the configuration of `not_exists_lift_two`. -/
theorem not_cappedLift_two (hN : 1 ≤ N) :
    ¬ (profileScheme I N 2).rows.CappedLift (X := (coatomC, 3))
      (Y := ((univ : Finset (Fin 5)), 3)) ⟨subset_univ _, le_rfl⟩ := by
  intro h
  obtain ⟨w, hw, hcap, hres⟩ := (Rows.cappedLift_iff_forall_exists _).mp h capFour
    ((isSelfVisible_gridPoint 4 0).mono (by omega)) (fun z ↦ prescription I N 2 tieA z)
    (fun z ↦ fieldLabelling I N 2 (twoOld I) (tieProfile I) z)
    (isLawfulBelow_prescription hIL hIR 2 1)
    (isLawfulBelow_ambientTwo hIL hIR hN) fun z ↦ min_ambientTwo_eq z
  exact not_exists_lift_two hIL hIR hN ⟨w, hw, hcap, hres⟩


/-! #### The top layer `3` -/

/-- **The layer at the grade `3` excludes the ambient labelling of the top layer `2`.**  In the
profile scheme with top layer `3` (bound `N ≥ 2`), no labelling lawful below
`(univ, 3)` has a label at least `4` at the cell `({0, 1, 2}, 3)` and, at every new cell of
grade `2`, the label of `fieldLabelling I N 2 (twoOld I) (tieProfile I)` at the corresponding cell:
the agreement height of its profile with the tie profile.

Availability from `({0, 1, 2}, 3)` gives a new cell `w` at `(univ, 3)` with label at least `4`;
locality at `w` reads `({0, 1, 2}, 3)` at the value `G_w` of its profile `P_w` there, and reads
every new cell of grade `2` at the agreement height of its profile with `P_w`.  A profile `Q` of
the catalogue at the grade `2` other than the tie profile with agreement height at least `G_w`
with `P_w` exists: `P_w` itself if it is not the tie profile, and the raised profile if it is.  The
witness of the locality at `w` then gives the cell of `Q` a label at least `4`, while its label is
its agreement height with the tie profile, at most `3` (`agreementHeight_tie_lt_capFour`). -/
theorem not_isLawfulBelow_three (hN : 2 ≤ N) {W : Fin (profileScheme I N 3).card → Label.{u}}
    (hW : (profileScheme I N 3).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) fun z ↦ W z)
    (hg : ∀ d, I.amalgam.toCellScheme.gradedIndex d = (({0, 1, 2} : Finset (Fin 5)), 3) →
      capFour ≤ W (multiOldCell I (mult I N 3) d))
    (hnew : ∀ i : Fin (mult I N 3 1), W (multiNewCell I (mult I N 3) 1 i) =
      agreementHeight (cutGrid N) (tieProfile I) (entry I N 2 i)) : False := by
  classical
  obtain ⟨d₁, -, gE, d₂, hd₁, -, hgE, hd₂⟩ := exists_test_cells hIL hIR
  obtain ⟨-, hloc, havail⟩ := Rows.isLawfulBelow_iff_forall.mp hW
  -- The cell of the tie profile at `(univ, 3)`, and availability from `({0, 1, 2}, 3)`.
  obtain ⟨i₀, hi₀, -⟩ := exists_entry_eq
    (tieProfile_mem_catalogue hIL hIR (by omega : 1 ≤ N) (j := 3) le_rfl)
  have hi₀m : i₀ < mult I N 3 2 := by rwa [mult_of_lt (by decide)]
  obtain ⟨w, hw, hle⟩ := havail (multiOldCell I (mult I N 3) gE) _
    (multiNewCell_mem_below (r := rows I N 3) ⟨i₀, hi₀m⟩ (by decide))
    (by rw [scope_multiNewCell]; exact subset_univ _)
    (by rw [grade_multiOldCell, grade_multiNewCell]; exact congrArg Prod.snd hgE)
  rw [gradedIndex_multiNewCell] at hw
  obtain ⟨k, i, hk, rfl⟩ := exists_eq_multiNewCell hw
  have hk' : (k : ℕ) + 1 = 3 := hk
  have hP3 : entry I N ((k : ℕ) + 1) i ∈ catalogue I N 3 := by
    have h := entry_mem_of_lt_mult i
    rw [hk'] at h ⊢
    exact h
  obtain ⟨γ, σ, hwit, heq⟩ := hloc _ (multiNewCell_mem_below i (by omega))
  -- Locality at `w`, at the cell `({0, 1, 2}, 3)`.
  have hgm : multiOldCell I (mult I N 3) gE ∈ (profileScheme I N 3).toCellScheme.below
      ((profileScheme I N 3).toCellScheme.gradedIndex (multiNewCell I (mult I N 3) k i)) := by
    rw [CellScheme.mem_below, gradedIndex_multiOldCell, gradedIndex_multiNewCell, hgE]
    exact ⟨subset_univ _, by omega⟩
  have hg3 := heq ⟨_, hgm⟩
  rw [row_multiNewCell] at hg3
  beta_reduce at hg3
  rw [rows_multiOldCell, min_eq_left hle, grade_multiOldCell,
    show I.amalgam.toCellScheme.grade gE = 3 from congrArg Prod.snd hgE] at hg3
  -- A profile of the catalogue at the grade `2`, not the tie profile, close to `P_w`.
  obtain ⟨Q, hQ, hQge, hQne⟩ : ∃ Q ∈ catalogue I N 2,
      entry I N ((k : ℕ) + 1) i gE ≤ agreementHeight (cutGrid N) (entry I N ((k : ℕ) + 1) i) Q ∧
        Q ≠ tieProfile I := by
    by_cases hPt : entry I N ((k : ℕ) + 1) i = tieProfile I
    · refine ⟨raisedProfile, tripleProfile_mem_catalogue hIL hIR (by omega)
        (gridPoint_mem_grid (by omega)) (gridPoint_mem_grid (by omega))
        (gridPoint_mem_grid hN) (gridPoint_mem_grid (by omega)) (gridPoint_mem_grid (by omega))
        (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
        (fun _ ↦ visibilityReplace_three_one_gridPoint_one 1)
        (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
        (gridPoint_le_gridPoint_iff_lex.mpr (by omega)),
        ?_, fun h ↦ ?_⟩
      · rw [hPt]
        -- The tie profile at `({0, 1, 2}, 3)` is `3`.
        change tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex gE) ≤ _
        rw [hgE, tripleLabelling_of_kind (c := 5) (by decide)]
        exact le_agreementHeight (gridPoint_mem_grid (by omega)) fun d ↦
          (min_raisedProfile_eq d).symm
      · have h₂ := congrFun h d₂
        -- Both profiles at `({4}, 1)` are `tripleLabelling` at its graded index.
        change tripleLabelling tieA tieF (gridPoint 1 2) tieF tieG
          (I.amalgam.toCellScheme.gradedIndex d₂) =
            tripleLabelling tieA tieF tieA tieF tieG (I.amalgam.toCellScheme.gradedIndex d₂) at h₂
        rw [hd₂, tripleLabelling_of_kind (c := 3) (by decide),
          tripleLabelling_of_kind (c := 3) (by decide)] at h₂
        exact absurd (le_of_eq h₂) (not_le.mpr (gridPoint_lt_gridPoint.mpr (by omega)))
    · refine ⟨_, mem_catalogue_of_le hP3 (by omega), ?_, hPt⟩
      rw [agreementHeight_self_eq]
      have hmem := (mem_catalogue.mp hP3).1 gE
      rw [show I.amalgam.toCellScheme.grade gE = 3 from congrArg Prod.snd hgE] at hmem
      exact (le_gridPoint_of_mem_grid hmem).trans (gridPoint_le_gridPoint.mpr (by omega))
  -- Locality at `w`, at the cell of `Q` at `(univ, 2)`.
  obtain ⟨i₂, hi₂, he₂⟩ := exists_entry_eq hQ
  have hi₂m : i₂ < mult I N 3 1 := by rwa [mult_of_lt (by decide)]
  have hum : multiNewCell I (mult I N 3) 1 ⟨i₂, hi₂m⟩ ∈ (profileScheme I N 3).toCellScheme.below
      ((profileScheme I N 3).toCellScheme.gradedIndex (multiNewCell I (mult I N 3) k i)) := by
    rw [CellScheme.mem_below, gradedIndex_multiNewCell, gradedIndex_multiNewCell]
    exact ⟨subset_rfl, by simp only [Fin.isValue, Fin.val_one]; omega⟩
  have hu2 := heq ⟨_, hum⟩
  rw [row_multiNewCell] at hu2
  beta_reduce at hu2
  rw [rows_multiNewCell, grade_multiNewCell, hnew] at hu2
  have he₂' : entry I N (((1 : Fin 4) : ℕ) + 1) i₂ = Q := he₂
  have he₂'' : entry I N 2 ((⟨i₂, hi₂m⟩ : Fin (mult I N 3 1)) : ℕ) = Q := he₂
  rw [he₂', he₂''] at hu2
  -- The chain `4 ≤ W g ≤ W u = agreementHeight (tie, Q) < 4`.
  have hchain : capFour ≤ agreementHeight (cutGrid N) (tieProfile I) Q :=
    calc capFour ≤ W (multiOldCell I (mult I N 3) gE) := hg gE hgE
      _ = min (σ (entry I N ((k : ℕ) + 1) i gE)) (γ 3) := hg3
      _ ≤ min (σ (agreementHeight (cutGrid N) (entry I N ((k : ℕ) + 1) i) Q))
          (γ (((1 : Fin 4) : ℕ) + 1)) :=
        min_le_min (hwit.monotone hQge) (hwit.antitone (by simp))
      _ = min (agreementHeight (cutGrid N) (tieProfile I) Q)
          (W (multiNewCell I (mult I N 3) k i)) := hu2.symm
      _ ≤ _ := min_le_left _ _
  exact absurd (agreementHeight_tie_lt_capFour hQne) (not_lt.mpr hchain)

/-- **The field labelling of the tie profile is lawful below `(univ, 3)`**, at every top layer
`J ≤ 3`. -/
theorem isLawfulBelow_ambientTie (hJ : J ≤ 3) (hN : 1 ≤ N) :
    (profileScheme I N J).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
      fun z ↦ fieldLabelling I N J (tieProfile I) (tieProfile I) z := by
  have hL := (mem_catalogue.mp (tieProfile_mem_catalogue hIL hIR hN (j := 3) le_rfl)).2
  exact isLawfulBelow_fieldLabelling hL.1 hL.2 (fun _ _ ↦ rfl) tieProfile_le
    fun j _ hj ↦ tieProfile_mem_catalogue hIL hIR hN (hj.trans hJ)

/-- **The configured capped lift at the tie profile with its own cap**, at every top layer `J ≤ 3`,
in particular `J = 2` and `J = 3`. (This generalizes to `J ≤ 3` the statement for `J = 3` of the
first version of this module.) At the *ambient labelling* (the labelling lawful below `(univ, 3)`
whose capped observation the lift keeps) `fieldLabelling I N J (tieProfile I) (tieProfile I)`
(lawful, `isLawfulBelow_ambientTie`), whose label at `({0, 1, 2}, 3)` is `3` and at `({3}, 1)` and
`({4}, 1)` the tie `ω + 1`, with the cap `3` and the prescription `(ω + 1, ⊤, ⊤)` on `C` (lawful,
`isLawfulBelow_prescription`, equal to the ambient labelling capped at `3` below `(C, 3)`,
`min_ambientTie_eq`), some labelling lawful below `(univ, 3)` restricts to the prescription and
agrees with the ambient labelling capped at `3`, for every bound `N ≥ 3` of the bounded value set.

This is a configured lift, at one ambient labelling and one cap; it is not the capped lift at every
ambient labelling, which fails for `J = 2, 3` (`not_cappedLift_two`, `not_cappedLift_three`). It is
not the refuted configuration either: the cap is the tie profile's own value `3` at
`({0, 1, 2}, 3)`, not `4`, so the seedL mechanism is absent by construction, and the lift holds with
the top layer `2` as well. At
`N = 1`, `J = 3` the same configuration has no lift (`not_exists_lift_tie_one`; for every `J ≥ 2`,
`not_exists_lift_tie_one_of_two_le`); `N = 2` is open.

The lift is the field labelling of the lift profile (`ω + 1` at the live cells of grade `1` of `C`,
values in the blocks `2` and `3` at the other live cells), reduced to the block `2` (`Label.reduce`,
a witness bounded by the grade `3`, `isWitness_reduce_blockTwo`): on the old cells it is the
prescription (`reduce_liftProfile`); the lift profile agrees with the tie profile capped at `3`, so
their agreement heights with every profile agree capped at `3` (`Label.agreementHeight_tri`), which
is the capped agreement at the new cells; lawfulness is the positive-cap transport
`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`. -/
theorem exists_lift_tie (hJ3 : J ≤ 3) (hN : 3 ≤ N) :
    ∃ w : (profileScheme I N J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I N J).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) tieG =
        min (fieldLabelling I N J (tieProfile I) (tieProfile I) z) tieG) ∧
      ∀ z : (profileScheme I N J).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I N J).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I N J tieA z := by
  have hlift (j : ℕ) (hj : j ≤ 3) : liftProfile (I := I) ∈ catalogue I N j :=
    tripleProfile_mem_catalogue hIL hIR hj (gridPoint_mem_grid (by omega))
      (gridPoint_mem_grid hN) (gridPoint_mem_grid hN) (gridPoint_mem_grid hN)
      (gridPoint_mem_grid (by omega)) (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
      (fun _ ↦ visibilityReplace_three_one_gridPoint_one 1)
      (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
      (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
  have hL := (mem_catalogue.mp (hlift 3 le_rfl)).2
  have hr := isLawfulBelow_fieldLabelling (J := J) hL.1 hL.2 (fun _ _ ↦ rfl) (liftProfile_le hN)
    fun j _ hj ↦ hlift j (hj.trans hJ3)
  have hq := isLawfulBelow_ambientTie hIL hIR (N := N) hJ3 (by omega)
  have hκ : tieG ≤ agreementHeight (cutGrid N) (liftProfile (I := I)) (tieProfile I) :=
    le_agreementHeight (gridPoint_mem_grid (by omega)) min_liftProfile_eq
  have hag (z : Fin (profileScheme I N J).card) :
      min (reduce blockTwo (fieldLabelling I N J liftProfile liftProfile z)) tieG =
        min (fieldLabelling I N J (tieProfile I) (tieProfile I) z) tieG := by
    rw [min_reduce_tieG]
    rcases multiCell_cases (r := rows I N J) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rw [fieldLabelling_multiOldCell, fieldLabelling_multiOldCell]
      exact min_liftProfile_eq d
    · rw [fieldLabelling_multiNewCell, fieldLabelling_multiNewCell]
      calc min (agreementHeight (cutGrid N) liftProfile (entry I N ((k : ℕ) + 1) i)) tieG
          = min (min (agreementHeight (cutGrid N) liftProfile (entry I N ((k : ℕ) + 1) i))
              (agreementHeight (cutGrid N) liftProfile (tieProfile I))) tieG := by
            rw [min_assoc, min_eq_right hκ]
        _ = min (min (agreementHeight (cutGrid N) (tieProfile I) (entry I N ((k : ℕ) + 1) i))
              (agreementHeight (cutGrid N) liftProfile (tieProfile I))) tieG := by
            rw [agreementHeight_tri (bot_mem_grid 3 _)]
        _ = _ := by rw [min_assoc, min_eq_right hκ]
  refine ⟨fun z ↦ reduce blockTwo (fieldLabelling I N J liftProfile liftProfile z),
    hr.map_of_min_eq hq (fun z ↦ z.2.2) isWitness_reduce_blockTwo (gridPoint_ne_bot 3 0)
      fun z ↦ hag z, fun z ↦ hag z, fun z ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_eq_multiOldCell (r := rows I N J) (z := z.1) fun h ↦ by
    have h1 : (profileScheme I N J).toCellScheme.scope z.1 ⊆ coatomC := z.2.1
    rw [h] at h1
    exact absurd h1 (by decide)
  -- The lift at the cell `z` of `(C, 3)`, an old cell.
  change reduce blockTwo (fieldLabelling I N J liftProfile liftProfile z.1) = _
  rw [hd, fieldLabelling_multiOldCell, prescription_multiOldCell]
  exact reduce_liftProfile d

/-! #### The top layer `3` at the top of the bounded value set: the lift fails -/

/-- The top profile is in the catalogue at the grades `j ≤ 3`. -/
theorem topProfile_mem_catalogue (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 3) :
    topProfile I N ∈ catalogue I N j :=
  tripleProfile_mem_catalogue hIL hIR hj (gridPoint_mem_grid le_rfl) (gridPoint_mem_grid le_rfl)
    (gridPoint_mem_grid le_rfl) (gridPoint_mem_grid le_rfl) (gridPoint_mem_grid (by omega))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (fun _ ↦ visibilityReplace_three_one_gridPoint_one N)
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))
    (gridPoint_le_gridPoint_iff_lex.mpr (by omega))

/-- **The ambient labelling of the top profile is lawful below `(univ, 3)`.** -/
theorem isLawfulBelow_ambientTop (hN : 1 ≤ N) :
    (profileScheme I N 3).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
      fun z ↦ fieldLabelling I N 3 (topProfile I N) (topProfile I N) z := by
  have hL := (mem_catalogue.mp (topProfile_mem_catalogue hIL hIR hN (j := 3) le_rfl)).2
  exact isLawfulBelow_fieldLabelling hL.1 hL.2 (fun _ _ ↦ rfl) topProfile_le
    fun j _ hj ↦ topProfile_mem_catalogue hIL hIR hN hj

/-- **At the top layer `3`, no capped lift exists at the top of the bounded value set.**  At the
ambient labelling of the top profile (lawful, `isLawfulBelow_ambientTop`), with the cap
`ω * (N - 1) + 3`, its label at `({0, 1, 2}, 3)`, and the prescription `(ω * N + 1, ⊤, ⊤)` on `C`,
its label at `({3}, 1)` (lawful, `isLawfulBelow_prescription`; equal to the ambient labelling
capped at the cap, `min_ambientTop_eq`), no labelling lawful below `(univ, 3)` restricts to the
prescription and agrees with the ambient labelling capped at the cap: the cell given by
`exists_separating_of_lift` would need a normalized value of grade `1` above `ω * N + 1`
(`agreementHeight_top_lt`). -/
theorem not_exists_lift_top (hN : 1 ≤ N) :
    ¬ ∃ w : (profileScheme I N 3).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I N 3).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) (gridPoint 3 (N - 1)) =
        min (fieldLabelling I N 3 (topProfile I N) (topProfile I N) z) (gridPoint 3 (N - 1))) ∧
      ∀ z : (profileScheme I N 3).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I N 3).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I N 3 (gridPoint 1 N) z := by
  rintro ⟨w, hw, hag, hres⟩
  obtain ⟨d₁, d₂, i, hd₁, hd₂, hsep, hcap⟩ :=
    exists_separating_of_lift hIL hIR (by omega) hN (gridPoint_ne_top 1 N) hw hag hres
  rw [fieldLabelling_multiNewCell] at hcap
  exact absurd (agreementHeight_top_lt hN (mem_catalogue.mp (entry_mem_of_lt_mult i)).1 hd₁ hd₂
    hsep) (not_lt.mpr hcap)

/-- **The profile scheme with top layer `3` does not lift capped from `(C, 3)` to
`(univ, 3)`**, for every bound `N ≥ 1`: the configuration of `not_exists_lift_top`. -/
theorem not_cappedLift_three (hN : 1 ≤ N) :
    ¬ (profileScheme I N 3).rows.CappedLift (X := (coatomC, 3))
      (Y := ((univ : Finset (Fin 5)), 3)) ⟨subset_univ _, le_rfl⟩ := by
  intro h
  obtain ⟨w, hw, hcap, hres⟩ := (Rows.cappedLift_iff_forall_exists _).mp h (gridPoint 3 (N - 1))
    (isSelfVisible_gridPoint 3 _) (fun z ↦ prescription I N 3 (gridPoint 1 N) z)
    (fun z ↦ fieldLabelling I N 3 (topProfile I N) (topProfile I N) z)
    (isLawfulBelow_prescription hIL hIR 3 N) (isLawfulBelow_ambientTop hIL hIR hN)
    fun z ↦ min_ambientTop_eq hN z
  exact not_exists_lift_top hIL hIR hN ⟨w, hw, hcap, hres⟩

/-- **At the bound `N = 1`, the configured tie lift does not exist** at the top layer `3`: the top
profile at `N = 1` is the tie profile (`topProfile I 1 = tieProfile I`, by definition), so this is
`not_exists_lift_top` at `N = 1`, at the configuration of `exists_lift_tie`. -/
theorem not_exists_lift_tie_one :
    ¬ ∃ w : (profileScheme I 1 3).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I 1 3).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) tieG =
        min (fieldLabelling I 1 3 (tieProfile I) (tieProfile I) z) tieG) ∧
      ∀ z : (profileScheme I 1 3).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I 1 3).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I 1 3 tieA z :=
  not_exists_lift_top hIL hIR le_rfl

/-- **At the top of the bounded value set the lift fails at every top layer `J ≥ 2`**: the
statement of `not_exists_lift_top` in the profile scheme with top layer `J`, by the same argument
(`exists_separating_of_lift`, `agreementHeight_top_lt`). -/
theorem not_exists_lift_top_of_two_le (hJ : 2 ≤ J) (hN : 1 ≤ N) :
    ¬ ∃ w : (profileScheme I N J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I N J).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) (gridPoint 3 (N - 1)) =
        min (fieldLabelling I N J (topProfile I N) (topProfile I N) z) (gridPoint 3 (N - 1))) ∧
      ∀ z : (profileScheme I N J).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I N J).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I N J (gridPoint 1 N) z := by
  rintro ⟨w, hw, hag, hres⟩
  obtain ⟨d₁, d₂, i, hd₁, hd₂, hsep, hcap⟩ :=
    exists_separating_of_lift hIL hIR hJ hN (gridPoint_ne_top 1 N) hw hag hres
  rw [fieldLabelling_multiNewCell] at hcap
  exact absurd (agreementHeight_top_lt hN (mem_catalogue.mp (entry_mem_of_lt_mult i)).1 hd₁ hd₂
    hsep) (not_lt.mpr hcap)

/-- **At the bound `N = 1`, the configured tie lift does not exist at any top layer `J ≥ 2`**
(`not_exists_lift_top_of_two_le` at `N = 1`, where the top profile is the tie profile). -/
theorem not_exists_lift_tie_one_of_two_le (hJ : 2 ≤ J) :
    ¬ ∃ w : (profileScheme I 1 J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (profileScheme I 1 J).rows.IsLawfulBelow (univ, 3) w ∧
      (∀ z, min (w z) tieG =
        min (fieldLabelling I 1 J (tieProfile I) (tieProfile I) z) tieG) ∧
      ∀ z : (profileScheme I 1 J).toCellScheme.below (coatomC, 3),
        w (Set.inclusion ((profileScheme I 1 J).toCellScheme.below_mono
          (show ((coatomC, 3) : Finset (Fin 5) × ℕ) ≤ (univ, 3) from ⟨subset_univ _, le_rfl⟩))
          z) = prescription I 1 J tieA z :=
  not_exists_lift_top_of_two_le hIL hIR hJ le_rfl

end Seeds

end Test

end VaughtConjecture.ProfileCatalogue

end

-- VaughtConjecture.Extension.ProfileScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.ProfileCatalogue

/-!
# Profile schemes over an arbitrary family of catalogues

The construction of `VaughtConjecture.Extension.ProfileCatalogue`, with the catalogue at each grade
and the block bound of the cut grid as parameters: for a family `cat` of finite sets of profiles
(labellings of the cells of the amalgam) and a bound `B`, the scheme `scheme cat B J` has one new
cell at `(univ, j)` per entry of `cat j`, `j ≤ J`, whose row reads the old cells by its profile and
the new cells by agreement heights of whole profiles in `Label.grid 3 B`.  The field labellings of
such a scheme are lawful below `(univ, K)`, `K ≤ 3` (`isLawfulBelow_fieldLabelling`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`, Layer 3,
3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileScheme

open Finset Label CellScheme OrderedLayer
open ProfileCatalogue (Profile IsCutLawful)

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} (cat : ℕ → Finset (Profile I)) (B : ℕ)

/-- The `i`-th entry of the catalogue `cat j`, in the order of `Finset.equivFin`, and the profile
constantly `⊥` past its size. -/
noncomputable def entry (j i : ℕ) : Profile I :=
  if h : i < (cat j).card then ((cat j).equivFin.symm ⟨i, h⟩ : Profile I) else fun _ ↦ ⊥

variable {cat} in
/-- The entries of a catalogue below its size are in it. -/
theorem entry_mem {j i : ℕ} (hi : i < (cat j).card) : entry cat j i ∈ cat j := by
  rw [entry, dite_eq_left hi]
  exact ((cat j).equivFin.symm ⟨i, hi⟩).2

variable {cat} in
/-- Every profile of a catalogue is an entry below its size. -/
theorem exists_entry_eq {j : ℕ} {P : Profile I} (hP : P ∈ cat j) :
    ∃ i, i < (cat j).card ∧ entry cat j i = P := by
  refine ⟨(cat j).equivFin ⟨P, hP⟩, ((cat j).equivFin ⟨P, hP⟩).2, ?_⟩
  rw [entry, dite_eq_left ((cat j).equivFin ⟨P, hP⟩).2]
  simp

/-! ### The profile scheme
-/

/-- The multiplicities of the profile scheme with top layer `J`: one new cell at `(univ, k + 1)` per
entry of the catalogue at the grade `k + 1` for `k + 1 ≤ J`, and none above. -/
noncomputable def mult (J : ℕ) (k : Fin 4) : ℕ :=
  if (k : ℕ) < J then (cat ((k : ℕ) + 1)).card else 0

/-- The profile of the cell with index `z` of the profile scheme with top layer `J`: the entry of
the catalogue that the new cell of that index carries.  It is not used at the old cells. -/
noncomputable def cellProfile (J z : ℕ) : Profile I :=
  if z < I.amalgam.card + mult cat J 0 then entry cat 1 (z - I.amalgam.card)
  else if z < I.amalgam.card + mult cat J 0 + mult cat J 1 then
    entry cat 2 (z - I.amalgam.card - mult cat J 0)
  else if z < I.amalgam.card + mult cat J 0 + mult cat J 1 + mult cat J 2 then
    entry cat 3 (z - I.amalgam.card - mult cat J 0 - mult cat J 1)
  else entry cat 4 (z - I.amalgam.card - mult cat J 0 - mult cat J 1 - mult cat J 2)

/-- The rows of the profile scheme: the new cell of an entry `P` reads every old cell by `P` and
every new cell by the agreement height of `P` and its profile in the cut grid. -/
noncomputable def rows (J : ℕ) : MultiRows I (mult cat J) := fun k i z ↦
  if hz : (z : ℕ) < I.amalgam.card then entry cat ((k : ℕ) + 1) i ⟨z, hz⟩
  else agreementHeight (grid 3 B) (entry cat ((k : ℕ) + 1) i) (cellProfile cat J z)

/-- **The profile scheme with top layer `J`**: the amalgam followed by one new cell at `(univ, j)`
per entry of the catalogue at the grade `j`, for `1 ≤ j ≤ min J 4`, with the rows `rows cat B J`. -/
noncomputable abbrev scheme (J : ℕ) : Scheme.{u} 5 :=
  multiLayerScheme I (mult cat J) (rows cat B J)

variable {cat B} {J : ℕ}

/-- There are new cells of grade `k + 1` only for `k < J`. -/
theorem lt_of_lt_mult {k : Fin 4} (i : Fin (mult cat J k)) : (k : ℕ) < J := by
  by_contra h
  have := i.isLt
  simp [mult, h] at this

/-- For `k < J`, the multiplicity at `(univ, k + 1)` is the size of the catalogue there. -/
theorem mult_of_lt {k : Fin 4} (hk : (k : ℕ) < J) :
    mult cat J k = (cat ((k : ℕ) + 1)).card := by
  unfold mult; exact ite_eq_left hk

/-- The index of a new cell is below the size of its catalogue. -/
theorem lt_card_of_lt_mult {k : Fin 4} (i : Fin (mult cat J k)) :
    (i : ℕ) < (cat ((k : ℕ) + 1)).card :=
  mult_of_lt (lt_of_lt_mult i) ▸ i.isLt

/-- The profile of a new cell of grade `k + 1` is in the catalogue at the grade `k + 1`. -/
theorem entry_mem_of_lt_mult {k : Fin 4} (i : Fin (mult cat J k)) :
    entry cat ((k : ℕ) + 1) i ∈ cat ((k : ℕ) + 1) :=
  entry_mem (lt_card_of_lt_mult i)

/-- The new cell of grade `k + 1` with index `i` carries the entry `i` of the catalogue at the grade
`k + 1`. -/
theorem cellProfile_multiNewCell (k : Fin 4) (i : Fin (mult cat J k)) :
    cellProfile cat J (multiNewCell I (mult cat J) k i) = entry cat ((k : ℕ) + 1) i := by
  match k, i with
  | ⟨0, _⟩, i =>
    have hi : (i : ℕ) < mult cat J 0 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile cat J (I.amalgam.card + i) = _
    rw [cellProfile, ite_eq_left (by omega)]
    congr 1; omega
  | ⟨1, _⟩, i =>
    have hi : (i : ℕ) < mult cat J 1 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile cat J (I.amalgam.card + mult cat J 0 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  | ⟨2, _⟩, i =>
    have hi : (i : ℕ) < mult cat J 2 := i.isLt
    -- The index of the new cell, as a natural number.
    change cellProfile cat J (I.amalgam.card + mult cat J 0 + mult cat J 1 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  | ⟨3, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change cellProfile cat J (I.amalgam.card + mult cat J 0 + mult cat J 1 + mult cat J 2 + i) = _
    rw [cellProfile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega

/-- The value of a new cell index is at least the number of cells of the amalgam. -/
theorem le_val_multiNewCell (k : Fin 4) (i : Fin (mult cat J k)) :
    I.amalgam.card ≤ (multiNewCell I (mult cat J) k i : ℕ) := by
  match k, i with
  | ⟨0, _⟩, i => exact Nat.le_add_right _ _
  | ⟨1, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult cat J 0 + i; omega
  | ⟨2, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult cat J 0 + mult cat J 1 + i; omega
  | ⟨3, _⟩, i =>
    -- The index of the new cell, as a natural number.
    change _ ≤ I.amalgam.card + mult cat J 0 + mult cat J 1 + mult cat J 2 + i; omega

/-- **The row of a new cell at an old cell** is its profile there. -/
theorem rows_multiOldCell (k : Fin 4) (i : ℕ) (d : Fin I.amalgam.card) :
    rows cat B J k i (multiOldCell I (mult cat J) d) = entry cat ((k : ℕ) + 1) i d := by
  rw [rows, dite_eq_left (show (multiOldCell I (mult cat J) d : ℕ) < I.amalgam.card from d.isLt)]
  rfl

/-- **The row of a new cell at a new cell** is the agreement height of their profiles in the cut
grid. -/
theorem rows_multiNewCell (k : Fin 4) (i : ℕ) (k' : Fin 4) (i' : Fin (mult cat J k')) :
    rows cat B J k i (multiNewCell I (mult cat J) k' i') =
      agreementHeight (grid 3 B) (entry cat ((k : ℕ) + 1) i) (entry cat ((k' : ℕ) + 1) i') := by
  rw [rows, dite_eq_right (fun h ↦ absurd h (not_lt.mpr (le_val_multiNewCell k' i'))),
    cellProfile_multiNewCell]

/-! ### Field labellings
-/

variable (cat B J) in
/-- The **field labelling** of `L` and `P`: `L` at the old cells, and at a new cell the agreement
height of `P` and its profile in the cut grid. -/
noncomputable def fieldLabelling (L P : Profile I) (z : Fin (multiCard I (mult cat J))) :
    Label.{u} :=
  if hz : (z : ℕ) < I.amalgam.card then L ⟨z, hz⟩
  else agreementHeight (grid 3 B) P (cellProfile cat J z)

/-- The field labelling at an old cell. -/
theorem fieldLabelling_multiOldCell (L P : Profile I) (d : Fin I.amalgam.card) :
    fieldLabelling cat B J L P (multiOldCell I (mult cat J) d) = L d := by
  rw [fieldLabelling,
    dite_eq_left (show (multiOldCell I (mult cat J) d : ℕ) < I.amalgam.card from d.isLt)]
  rfl

/-- The field labelling at a new cell: the agreement height of `P` and its profile. -/
theorem fieldLabelling_multiNewCell (L P : Profile I) (k : Fin 4) (i : Fin (mult cat J k)) :
    fieldLabelling cat B J L P (multiNewCell I (mult cat J) k i) =
      agreementHeight (grid 3 B) P (entry cat ((k : ℕ) + 1) i) := by
  rw [fieldLabelling, dite_eq_right (fun h ↦ absurd h (not_lt.mpr (le_val_multiNewCell k i))),
    cellProfile_multiNewCell]

/-- The members of the cut grid are at most its ceiling `ω * B + 3`. -/
theorem agreementHeight_le_ceiling (P Q : Profile I) :
    agreementHeight (grid 3 B) P Q ≤ gridPoint 3 B :=
  le_gridPoint_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) P Q).1

/-- A profile has the ceiling of the cut grid as agreement height with itself. -/
theorem agreementHeight_self_eq (P : Profile I) :
    agreementHeight (grid 3 B) P P = gridPoint 3 B :=
  agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) P

/-- **The field labelling is lawful below `(univ, K)`, `K ≤ 3`.**  Let `L` be lawful below `(C, K)`
and `(D, K)`, at most the ceiling of the cut grid, and equal to `P` at the cells of grade at most
`J`, and let `P` be an entry of the catalogue at every grade `1 ≤ j ≤ J`.  The row of the new cell
of a profile `P'` reads by `P'` and the field labelling reads by `P`: the two agree capped at the
agreement height of `P` and `P'`, the label of that cell, at the old cells by its definition and at
the new cells by the ultrametric inequality (`Label.agreementHeight_tri`); availability into
`(univ, j)` is given by the cell of `P`, whose label is the ceiling. -/
theorem isLawfulBelow_fieldLabelling {K : ℕ} (hK : K ≤ 3) {L P : Profile I}
    (hLC : I.amalgam.rows.IsLawfulBelow (coatomC, K) fun d ↦ L d)
    (hLD : I.amalgam.rows.IsLawfulBelow (coatomD, K) fun d ↦ L d)
    (hLP : ∀ d, I.amalgam.toCellScheme.grade d ≤ J → L d = P d)
    (hL : ∀ d, L d ≤ gridPoint 3 B)
    (hP : ∀ j, 1 ≤ j → j ≤ J → P ∈ cat j) :
    (scheme cat B J).rows.IsLawfulBelow ((univ : Finset (Fin 5)), K)
      fun z ↦ fieldLabelling cat B J L P z := by
  classical
  have hold (X : Finset (Fin 5)) (hX : X ≠ univ)
      (hLB : I.amalgam.rows.IsLawfulBelow (X, K) fun d ↦ L d) :
      (scheme cat B J).rows.IsLawfulBelow (X, K) fun z ↦ fieldLabelling cat B J L P z := by
    refine (isLawfulBelow_multiOldCell_iff hX).mpr ?_
    simpa only [fieldLabelling_multiOldCell] using hLB
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp (hold coatomC (by decide) hLC)
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp (hold coatomD (by decide) hLD)
  have hceil (z : Fin (multiCard I (mult cat J))) :
      fieldLabelling cat B J L P z ≤ gridPoint 3 B := by
    rcases multiCell_cases (r := rows cat B J) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rw [fieldLabelling_multiOldCell]; exact hL d
    · rw [fieldLabelling_multiNewCell]; exact agreementHeight_le_ceiling _ _
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · rcases multiCell_cases (r := rows cat B J) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi hz (scope_multiOldCell_ne d) with h | h
      exacts [hoC _ h, hoD _ h]
    · rw [fieldLabelling_multiNewCell]
      exact (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) _ _).1).mono
        (hz.2.trans hK)
  · rcases multiCell_cases (r := rows cat B J) s with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi hs (scope_multiOldCell_ne d) with h | h
      exacts [hlC _ h, hlD _ h]
    · have hkJ := lt_of_lt_mult i
      have hκv : IsSelfVisible ((k : ℕ) + 1)
          (agreementHeight (grid 3 B) P (entry cat ((k : ℕ) + 1) i)) :=
        (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) _ _).1).mono
          (by have := hs.2; rw [gradedIndex_multiNewCell] at this; exact this.trans hK)
      refine ⟨constStepSuppressor ((k : ℕ) + 1) _, id,
        ⟨antitone_constStepSuppressor _ _, isSelfVisible_constStepSuppressor hκv, rfl,
          monotone_id, fun _ _ _ _ _ ↦ rfl⟩, fun t ↦ ?_⟩
      have htk : (scheme cat B J).toCellScheme.grade t ≤ (k : ℕ) + 1 :=
        t.2.2.trans_eq (congrArg Prod.snd (gradedIndex_multiNewCell (r := rows cat B J) k i))
      rw [row_multiNewCell, constStepSuppressor_of_le _ htk, id]
      obtain ⟨t, ht⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      rw [fieldLabelling_multiNewCell]
      rcases multiCell_cases (r := rows cat B J) t with ⟨d, rfl⟩ | ⟨k', i', rfl⟩
      · rw [grade_multiOldCell] at htk
        rw [fieldLabelling_multiOldCell, rows_multiOldCell, hLP d (by omega)]
        exact (agreementHeight_spec (bot_mem_grid 3 _) _ _).2 d
      · rw [fieldLabelling_multiNewCell, rows_multiNewCell]
        exact agreementHeight_tri (bot_mem_grid 3 _) _ _ _
  · rcases multiCell_cases (r := rows cat B J) t with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
    · rcases mem_below_coatom_of_ne_multi ht (scope_multiOldCell_ne d) with h | h
      exacts [haC s _ h hst hg, haD s _ h hst hg]
    · have hkJ := lt_of_lt_mult i
      obtain ⟨i', hi', he⟩ := exists_entry_eq (hP ((k : ℕ) + 1) (by omega) (by omega))
      have hi'm : i' < mult cat J k := by rwa [mult_of_lt hkJ]
      refine ⟨multiNewCell I (mult cat J) k ⟨i', hi'm⟩, by
        rw [gradedIndex_multiNewCell, gradedIndex_multiNewCell], ?_⟩
      rw [fieldLabelling_multiNewCell]
      -- The profile of the cell `u` is the entry `i'`.
      change _ ≤ agreementHeight (grid 3 B) P (entry cat ((k : ℕ) + 1) i')
      rw [he, agreementHeight_self_eq]
      exact hceil s

end VaughtConjecture.ProfileScheme

end

-- VaughtConjecture.Extension.CanonicalMultiScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Extension.MultiLayerStep
-- import VaughtConjecture.Extension.OrderedLayerTop
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Extension.Tower

/-!
# The canonical multi-layer scheme: copies of the full cells of the coatoms

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`: a
finite family of new cells defined for every seed on five points, what holds for every seed, and a
sufficient hypothesis for its step that does not); semantic contract, items 2–4.

Let `I` be a seed on five points (`m = 3`), with coatoms `C = {0, 1, 2, 3}`, `D = {0, 1, 2, 4}`
and common face `C ∩ D = {0, 1, 2}`.

**The family** (`OrderedLayer.canonicalMultiScheme I R`).  At each grade `k + 1 = 1, …, 4` there
are two new cells of full scope, the *copies* `multiNewCell k 0` and `multiNewCell k 1` of the
*originals* `copyOrig I k 0` and `copyOrig I k 1`, cells of the amalgam at the full coatom graded
faces `(C, k + 1)` and `(D, k + 1)` (`OrderedLayer.copyOrig`, chosen by completeness of the
amalgam; the proofs use only the graded index of an original, `OrderedLayer.gradedIndex_copyOrig`,
so they hold for any choice of originals).  So the multiplicities are `2, 2, 2, 2`
(`OrderedLayer.canonicalMult`).  Each cell has a *base* in the amalgam (`OrderedLayer.copyBase`):
an old cell is its own base, a copy has its original as base.  The rows are given by *copy rows*
`R k i`, labellings of the amalgam: the row of the copy `(k, i)` reads every cell through its
base, `z ↦ R k i (copyBase z)` (`OrderedLayer.canonicalRows`).  In particular a copy reads every
copy of grade at most `k + 1` exactly as it reads that copy's original.  *Canonical* refers to the
cells and the shape of the rows, which the seed fixes up to the choice of originals; the values of
the rows, the copy rows `R`, are a parameter.

**What holds for every seed and all copy rows** (compiled):

* well-formedness and completeness (two cells at each `(univ, k)`), from
  `VaughtConjecture.Extension.MultiLayerStep`;
* **forcedness** (`OrderedLayer.eq_copyOrig_of_isLawfulBelow`): every labelling lawful below
  `(univ, j)` carries at each copy of grade at most `j` the label of its original.  Each copy reads
  itself and the other copy of its grade as it reads their originals, and availability puts each
  original below one of the two copies; in a linear order these force both values
  (`OrderedLayer.eq_of_forced_pair`);
* **one direction of the classification**
  (`OrderedLayer.isLawfulBelow_coatom_of_isLawfulBelow_univ`,
  `OrderedLayer.eq_copyBase_of_isLawfulBelow`): a labelling lawful below `(univ, j)` is, on the old
  cells, a labelling of the amalgam lawful below `(C, j)` and below `(D, j)` (so a pair of coatom
  labellings agreeing on the common face), and it is that labelling read through the bases;
* **the lifts from the common face** (`Seed.HasCommonFaceLifts`, proved for every seed:
  `Seed.hasCommonFaceLifts`): the capped lifts of the amalgam from `(C ∩ D, min k 3)` into `(C, k)`
  and into `(D, k)`, `1 ≤ k ≤ 4`, from the bountifulness of the amalgam (a field of the seed,
  given for the amalgam of two legal coatom types by `Coatom.isBountiful_amalgamType`).

**The product clause** (`Seed.CanonicalProduct I R j`, a named hypothesis on the seed, the copy
rows and the grade): the converse of the classification, that every labelling of the amalgam
lawful below `(C, j)` and `(D, j)`, read through the bases, is lawful below `(univ, j)`.  It is
exactly the statement that the lawful labellings below `(univ, j)` are the pairs of coatom
labellings agreeing on the common face (`OrderedLayer.isLawfulBelow_canonical_iff`).  It is not a
field of the multi-layer step (`Seed.MultiLayerStep`) but a sufficient hypothesis for it: the only
hypothesis of `Seed.canonicalMultiStep_of_product` beyond copy rows coded and lawful below both
coatoms (the form below the top grade adds bottom apexes and the top row).  It is not necessary:
for `seedHG` the step holds at the grade `4` although the clause fails there (below).  Its content
is locality at the copies, one row reading the other coatom's parameters for every pair at once.

**From the product clause** (compiled):

* the capped lift from `(C, k)` (resp. `(D, k)`) into `(univ, k)` is the prescription glued with the
  lift of the ambient from the common face into the other coatom
  (`OrderedLayer.cappedLift_of_canonicalProduct`):
  the lift of the other coatom's type from `(C ∩ D, min k 3)` is the lift of the family;
* the step (`Seed.canonicalMultiStep_of_product`): the product clause at the grades `1, …, 4`, with
  copy rows that are coded and lawful below both coatoms, gives the multi-layer step, hence a
  completion below the full grade (`Seed.nonempty_completionBelowFullGrade_of_canonicalProduct`);
  its hypothesis at the grade `4` fails at all six compiled seeds (below), so this form applies at
  none of them;
* for a seed with bottom apexes and the top row at the grade `4`, the product clause at the grades
  `1, 2, 3`, with copy rows at those grades coded and lawful below both coatoms, suffices
  (`Seed.canonicalMultiStep_of_productBelowTop`), the grade `4` coming from the grade `3`
  (`OrderedLayer.cappedLift_four_of_oldCells`) and not from the product clause.  The top row
  restricts the lawful labellings below `(univ, 4)`: one that is not `⊥` at the first copy of
  grade `4` is `⊥` below the grade `4` (`OrderedLayer.eq_bot_of_grade_four_canonical`), so the
  labellings of the decoding refutation (`⊤` at a copy of grade `4`, `1` or `2` at a cell of grade
  `1`) are not lawful there.

**Status at the compiled seeds** (compiled).  For every copy rows, the product clause fails at the
grades `2`, `3`, `4` for `seed4`, `seed5`, `seedL`, `seedLM`, `seedLL` (two parameters of grade
`1`, one on each coatom, cross below a copy labelled `⊤`), and at the grade `4` for all six seeds,
`seedHG` included (a copy labelled `⊤` at the grade `4` cannot read a parameter of grade `1` at
both `1` and `2`): `VaughtConjecture.Extension.CanonicalMultiSchemeCounterexample`.  For `seedHG`
it holds at the grades `1`, `2`, `3` with the rows of `CrossedCouplingCounterexample.schemeHG`, so
the canonical multi-layer scheme completes every seed of `TH` and `TG`
(`Seed.canonicalMultiStep_of_TH_TG`, `VaughtConjecture.Extension.CanonicalMultiSchemeExamples`),
the grade `4` coming from the top row and not from the product clause.  So the product clause is
not uniform in the seed, and what is refuted is the family *as a fibre product* at those seeds and
grades, not the family's step (which holds for `seedHG` at the grade `4`) and not the completion.
Copy rows restricting the pairs: the oriented rows of an ordered-layer step whose layer rows are
oriented (both copies of a grade read every old cell as the new cell of the layer scheme does)
give the step exactly when that ordered-layer step holds, an exact reformulation of it
(`VaughtConjecture.Extension.CanonicalMultiSchemeOriented`).  So the family has a step at `seed4`,
`seed5`, `seedL`, `seedLM`, `seedLL`, which their ordered-layer steps already complete, and the
oriented rows give none at `seedHG`.  A seed *has a step of the canonical multi-layer scheme*
(`Seed.HasCanonicalMultiStep`) when some copy rows give the step; it then has a completion below
the full grade (`Seed.HasCanonicalMultiStep.nonempty_completionBelowFullGrade`).  Whether every
seed has one is open.  The own-side rows, under which each copy of `(B, k)` reads the cells of its
own coatom above those of the other (opposite orientations for the two copies of a grade), are not
such a choice: every step of the family at `seedHG`, `seedL` and `seedLM` has a copy forced to read
the other way, so the own-side rows give those seeds no step
(`VaughtConjecture.Extension.CanonicalMultiSchemeOwnSide`,
`VaughtConjecture.Extension.CanonicalMultiSchemeOwnSideExamples`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The completion has the shape of [Kni26, Definition 4.3.14] (the old cells kept, the new cells of
full scope, several at one graded face); its rows are not those of that definition, and neither
printed proof of [Kni26, Lemma 4.3.16] or [Kni26, Lemma 4.3.20] is used.
-/

universe u

namespace VaughtConjecture.OrderedLayer

open Finset Label CellScheme

/-! ### The originals -/

/-- The coatom of the `i`-th copy at each grade: `C` for `i = 0`, `D` for `i = 1`. -/
def copyCoatom (i : Fin 2) : Finset (Fin 5) := if i = 0 then coatomC else coatomD

/-- The coatom of the first copy is `C`. -/
@[simp] theorem copyCoatom_zero : copyCoatom 0 = coatomC := rfl

/-- The coatom of the second copy is `D`. -/
@[simp] theorem copyCoatom_one : copyCoatom 1 = coatomD := rfl

/-- The coatom of a copy is `C` or `D`. -/
theorem copyCoatom_eq (i : Fin 2) : copyCoatom i = coatomC ∨ copyCoatom i = coatomD := by
  unfold copyCoatom; split_ifs
  exacts [.inl rfl, .inr rfl]

/-- The coatom of a copy is not the ground set. -/
theorem copyCoatom_ne_univ (i : Fin 2) : copyCoatom i ≠ univ := by
  rcases copyCoatom_eq i with h | h <;> rw [h] <;> decide

/-- The coatom of a copy has four points. -/
theorem card_copyCoatom (i : Fin 2) : #(copyCoatom i) = 4 := by
  rcases copyCoatom_eq i with h | h <;> rw [h] <;> decide

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-- The full coatom graded faces `(C, k + 1)` and `(D, k + 1)` are graded faces of the amalgam. -/
theorem copyCoatom_mem_gradedFaces (k : Fin 4) (i : Fin 2) :
    (copyCoatom i, (k : ℕ) + 1) ∈ I.amalgam.toCellScheme.gradedFaces := by
  refine ⟨?_, Nat.succ_pos _, ?_⟩
  · rcases copyCoatom_eq i with h | h <;> rw [h]
    exacts [coatomC_mem_faces I, coatomD_mem_faces I]
  · rw [card_copyCoatom]; omega

/-- **The original** of the `i`-th copy of grade `k + 1`: a cell of the amalgam at the full coatom
graded face `(copyCoatom i, k + 1)`, chosen by completeness of the amalgam. -/
noncomputable def copyOrig (k : Fin 4) (i : Fin 2) : Fin I.amalgam.card :=
  (I.exists_gradedIndex_eq _ (copyCoatom_mem_gradedFaces I k i) (copyCoatom_ne_univ i)).choose

/-- The original of the `i`-th copy of grade `k + 1` has graded index `(copyCoatom i, k + 1)`. -/
theorem gradedIndex_copyOrig (k : Fin 4) (i : Fin 2) :
    I.amalgam.toCellScheme.gradedIndex (copyOrig I k i) = (copyCoatom i, (k : ℕ) + 1) :=
  (I.exists_gradedIndex_eq _ (copyCoatom_mem_gradedFaces I k i) (copyCoatom_ne_univ i)).choose_spec

/-- The original of a copy of grade `k + 1` has grade `k + 1`. -/
theorem grade_copyOrig (k : Fin 4) (i : Fin 2) :
    I.amalgam.toCellScheme.grade (copyOrig I k i) = (k : ℕ) + 1 :=
  congrArg Prod.snd (gradedIndex_copyOrig I k i)

/-! ### The canonical multi-layer scheme -/

/-- The canonical multiplicities: two copies at each graded face of full scope. -/
abbrev canonicalMult : Fin 4 → ℕ := fun _ ↦ 2

/-- **The base** of a cell of the canonical multi-layer scheme: an old cell is its own base, the
`i`-th copy of grade `k + 1` has base its original `copyOrig I k i`. -/
noncomputable def copyBase (z : Fin (multiCard I canonicalMult)) : Fin I.amalgam.card :=
  Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases id (copyOrig I 0)) (copyOrig I 1))
    (copyOrig I 2)) (copyOrig I 3) z

/-- An old cell is its own base. -/
@[simp] theorem copyBase_multiOldCell (d : Fin I.amalgam.card) :
    copyBase I (multiOldCell I canonicalMult d) = d := by
  simp [copyBase, multiOldCell]

/-- A copy has its original as base. -/
@[simp] theorem copyBase_multiNewCell (k : Fin 4) (i : Fin 2) :
    copyBase I (multiNewCell I canonicalMult k i) = copyOrig I k i := by
  fin_cases k <;> simp [copyBase, multiNewCell]

/-- **Copy rows**: for each grade `k + 1` and each `i`, a labelling of the amalgam, read by the
`i`-th copy through the bases. -/
abbrev CopyRows : Type (u + 1) := Fin 4 → Fin 2 → Fin I.amalgam.card → Label.{u}

variable {I} (R : CopyRows I)

variable (I) in
/-- **The canonical rows** of copy rows `R`: the `i`-th copy of grade `k + 1` reads every cell
through its base, by `R k i`. -/
noncomputable def canonicalRows (R : CopyRows I) : MultiRows I canonicalMult :=
  fun k i z ↦ if h : i < 2 then R k ⟨i, h⟩ (copyBase I z) else ⊥

/-- The canonical rows read through the bases. -/
@[simp] theorem canonicalRows_apply (k : Fin 4) (i : Fin 2) (z : Fin (multiCard I canonicalMult)) :
    canonicalRows I R k i z = R k i (copyBase I z) := by
  simp [canonicalRows, i.isLt]

variable (I) in
/-- **The canonical multi-layer scheme** of a seed on five points with copy rows `R`: the amalgam
followed by the two copies of `(C, k)` and `(D, k)` at each `(univ, k)`, `k = 1, …, 4`, each
reading through the bases. -/
noncomputable abbrev canonicalMultiScheme (R : CopyRows I) : Scheme.{u} 5 :=
  multiLayerScheme I canonicalMult (canonicalRows I R)

/-- **The row of a copy** reads every cell below it through its base. -/
theorem row_canonical (k : Fin 4) (i : Fin 2)
    (t : (canonicalMultiScheme I R).toCellScheme.below
      ((canonicalMultiScheme I R).toCellScheme.gradedIndex (multiNewCell I canonicalMult k i))) :
    (canonicalMultiScheme I R).rows.row (multiNewCell I canonicalMult k i) t =
      R k i (copyBase I t.1) :=
  (row_multiNewCell (r := canonicalRows I R) k i t).trans (canonicalRows_apply R k i t.1)

/-- A cell and its base have one grade. -/
theorem grade_copyBase (z : Fin (canonicalMultiScheme I R).card) :
    I.amalgam.toCellScheme.grade (copyBase I z) =
      (canonicalMultiScheme I R).toCellScheme.grade z := by
  rcases multiCell_cases (r := canonicalRows I R) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
  · rw [copyBase_multiOldCell, grade_multiOldCell]
  · rw [copyBase_multiNewCell, grade_copyOrig, grade_multiNewCell]

/-- The base of a cell below `(univ, j)`, as an old cell, is below `(univ, j)`. -/
theorem multiOldCell_copyBase_mem_below {j : ℕ} {z : Fin (canonicalMultiScheme I R).card}
    (hz : z ∈ (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), j)) :
    multiOldCell I canonicalMult (copyBase I z) ∈
      (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), j) :=
  multiOldCell_mem_below ⟨subset_univ _, (grade_copyBase R z).trans_le hz.2⟩

/-! ### Forcedness -/

/-- **Forcedness**: below `(univ, j)`, a lawful labelling carries at each copy of grade at most `j`
the label of its original.  Each copy reads itself and the other copy of its grade as their
originals, and each original is at most one of the two copies (availability). -/
theorem eq_copyOrig_of_isLawfulBelow {j : ℕ} {w : Fin (canonicalMultiScheme I R).card → Label.{u}}
    (hw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), j)
      fun z ↦ w z)
    {k : Fin 4} (hk : (k : ℕ) + 1 ≤ j) (i : Fin 2) :
    w (multiNewCell I canonicalMult k i) = w (multiOldCell I canonicalMult (copyOrig I k i)) := by
  obtain ⟨-, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  -- The copies `multiNewCell k i` and the originals `multiOldCell (copyOrig k i)`.
  have gκ (i : Fin 2) : (canonicalMultiScheme I R).toCellScheme.grade
      (multiNewCell I canonicalMult k i) = (k : ℕ) + 1 :=
    grade_multiNewCell (r := canonicalRows I R) k i
  have go (i : Fin 2) : (canonicalMultiScheme I R).toCellScheme.grade
      (multiOldCell I canonicalMult (copyOrig I k i)) = (k : ℕ) + 1 := by
    rw [grade_multiOldCell, grade_copyOrig]
  have bel (i : Fin 2) (z : Fin (canonicalMultiScheme I R).card)
      (hz : (canonicalMultiScheme I R).toCellScheme.grade z = (k : ℕ) + 1) :
      z ∈ (canonicalMultiScheme I R).toCellScheme.below
        ((canonicalMultiScheme I R).toCellScheme.gradedIndex
          (multiNewCell I canonicalMult k i)) := by
    rw [gradedIndex_multiNewCell]; exact ⟨subset_univ _, hz.le⟩
  have memU (i : Fin 2) : multiNewCell I canonicalMult k i ∈
      (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), j) :=
    multiNewCell_mem_below (r := canonicalRows I R) i hk
  -- Each copy reads each original as the corresponding copy.
  have read (i i' : Fin 2) : min (w (multiOldCell I canonicalMult (copyOrig I k i')))
      (w (multiNewCell I canonicalMult k i)) =
        min (w (multiNewCell I canonicalMult k i')) (w (multiNewCell I canonicalMult k i)) := by
    have L := hl _ (memU i)
    have hrow : (canonicalMultiScheme I R).rows.row (multiNewCell I canonicalMult k i)
          ⟨_, bel i _ (go i')⟩ =
        (canonicalMultiScheme I R).rows.row (multiNewCell I canonicalMult k i)
          ⟨_, bel i _ (gκ i')⟩ := by
      rw [row_canonical, row_canonical, copyBase_multiOldCell, copyBase_multiNewCell]
    have hg := (go i').trans (gκ i').symm
    exact le_antisymm (L.le_of_le hrow.le hg.ge) (L.le_of_le hrow.ge hg.le)
  have self (i : Fin 2) : w (multiNewCell I canonicalMult k i) ≤
      w (multiOldCell I canonicalMult (copyOrig I k i)) := by
    have := read i i
    rw [min_self] at this
    exact this ▸ min_le_left _ _
  -- Availability: each original is at most one of the two copies.
  have avail (i' : Fin 2) : w (multiOldCell I canonicalMult (copyOrig I k i')) ≤
      w (multiNewCell I canonicalMult k 0) ∨ w (multiOldCell I canonicalMult (copyOrig I k i')) ≤
        w (multiNewCell I canonicalMult k 1) := by
    obtain ⟨u, hu, hle⟩ := ha _ _ (memU 0)
      (by rw [scope_multiNewCell]; exact subset_univ _) ((go i').trans (gκ 0).symm)
    obtain ⟨k', i'', hk', rfl⟩ := exists_eq_multiNewCell (hu.trans (gradedIndex_multiNewCell k 0))
    obtain rfl : k' = k := Fin.ext (by omega)
    match i'' with
    | ⟨0, _⟩ => exact .inl hle
    | ⟨1, _⟩ => exact .inr hle
  obtain ⟨h0, h1⟩ := eq_of_forced_pair (self 0) (self 1) (read 0 1) (read 1 0) (avail 0) (avail 1)
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- **Below `(univ, j)`, a lawful labelling is read through the bases**: at every cell below
`(univ, j)` it carries the label of the base. -/
theorem eq_copyBase_of_isLawfulBelow {j : ℕ} {w : Fin (canonicalMultiScheme I R).card → Label.{u}}
    (hw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), j)
      fun z ↦ w z)
    {z : Fin (canonicalMultiScheme I R).card}
    (hz : z ∈ (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), j)) :
    w z = w (multiOldCell I canonicalMult (copyBase I z)) := by
  rcases multiCell_cases (r := canonicalRows I R) z with ⟨d, rfl⟩ | ⟨k, i, rfl⟩
  · rw [copyBase_multiOldCell]
  · rw [copyBase_multiNewCell]
    exact eq_copyOrig_of_isLawfulBelow R hw ((grade_multiNewCell k i).symm.trans_le hz.2) i

/-- **One direction of the classification**: below `(univ, j)`, a lawful labelling is, on the old
cells, lawful below each coatom at the grade `j`. -/
theorem isLawfulBelow_coatom_of_isLawfulBelow_univ {j : ℕ}
    {w : Fin (canonicalMultiScheme I R).card → Label.{u}}
    (hw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), j)
      fun z ↦ w z)
    {B : Finset (Fin 5)} (hB : B ≠ univ) :
    I.amalgam.rows.IsLawfulBelow (B, j) fun d ↦ w (multiOldCell I canonicalMult d) :=
  (isLawfulBelow_multiOldCell_iff hB).mp (hw.mono (X := (B, j)) ⟨subset_univ _, le_rfl⟩)

end VaughtConjecture.OrderedLayer

namespace VaughtConjecture.Seed

open Finset Label CellScheme OrderedLayer

variable {α : Ordinal.{u}} (I : Seed.{u} α 3) (R : CopyRows I)

/-! ### The product clause and the common face -/

/-- **The product clause** at the grade `j`: every labelling of the amalgam lawful below `(C, j)`
and below `(D, j)`, read through the bases, is lawful below `(univ, j)` in the canonical
multi-layer scheme of the copy rows `R`.  With forcedness it says that the lawful labellings below
`(univ, j)` are exactly the pairs of coatom labellings agreeing on the common face
(`OrderedLayer.isLawfulBelow_canonical_iff`). -/
def CanonicalProduct (j : ℕ) : Prop :=
  ∀ v : Fin I.amalgam.card → Label.{u},
    I.amalgam.rows.IsLawfulBelow (coatomC, j) (fun d ↦ v d) →
    I.amalgam.rows.IsLawfulBelow (coatomD, j) (fun d ↦ v d) →
    (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), j)
      fun z ↦ v (copyBase I z)

/-- The common face `C ∩ D = {0, 1, 2}` is a face of the amalgam. -/
theorem inter_coatoms_mem_faces : coatomC ∩ coatomD ∈ I.amalgam.toCellScheme.faces := by
  have h : coatomC ∩ coatomD =
      (univ.erase (Fin.last (3 + 1))).erase (Fin.castSucc (Fin.last 3)) := by
    decide
  rw [h]
  exact I.commonFace_mem_faces

/-- **The lifts from the common face into each coatom**, at every grade `1 ≤ k ≤ 4`: the capped
lifts of the amalgam from `(C ∩ D, min k 3)` into `(C, k)` and into `(D, k)`.  These are the
capped lifts of each coatom type from its face on `{0, 1, 2}` (the cells below `(C ∩ D, 4)` are
those below `(C ∩ D, 3)`). -/
def HasCommonFaceLifts : Prop :=
  ∀ k, 1 ≤ k → k ≤ 4 →
    I.amalgam.rows.CappedLift (X := (coatomC ∩ coatomD, min k 3)) (Y := (coatomC, k))
        ⟨inter_subset_left, min_le_left _ _⟩ ∧
      I.amalgam.rows.CappedLift (X := (coatomC ∩ coatomD, min k 3)) (Y := (coatomD, k))
        ⟨inter_subset_right, min_le_left _ _⟩

/-- **Every seed on five points has the lifts from the common face**: they are capped lifts
between graded faces of the amalgam, whose rows are bountiful. -/
theorem hasCommonFaceLifts : I.HasCommonFaceLifts := by
  intro k hk1 hk4
  have hF : ((coatomC ∩ coatomD : Finset (Fin 5)), min k 3) ∈ I.amalgam.toCellScheme.gradedFaces :=
    ⟨I.inter_coatoms_mem_faces, lt_min hk1 (by omega),
      (min_le_right _ _).trans (by decide : 3 ≤ #(coatomC ∩ coatomD))⟩
  have hC : ((coatomC : Finset (Fin 5)), k) ∈ I.amalgam.toCellScheme.gradedFaces :=
    ⟨coatomC_mem_faces I, hk1, hk4.trans (show (4 : ℕ) ≤ #coatomC by decide)⟩
  have hD : ((coatomD : Finset (Fin 5)), k) ∈ I.amalgam.toCellScheme.gradedFaces :=
    ⟨coatomD_mem_faces I, hk1, hk4.trans (show (4 : ℕ) ≤ #coatomD by decide)⟩
  exact ⟨I.isBountiful hF hC _, I.isBountiful hF hD _⟩

end VaughtConjecture.Seed

namespace VaughtConjecture.OrderedLayer

open Finset Label CellScheme

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} (R : CopyRows I)

/-! ### The classification under the product clause -/

/-- **The classification**: under the product clause at the grade `j`, a labelling is lawful below
`(univ, j)` exactly when it is lawful below both coatoms at the grade `j` on the old cells and is
read through the bases below `(univ, j)`. -/
theorem isLawfulBelow_canonical_iff {j : ℕ} (hP : I.CanonicalProduct R j)
    {w : Fin (canonicalMultiScheme I R).card → Label.{u}} :
    (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), j) (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow (coatomC, j) (fun d ↦ w (multiOldCell I canonicalMult d)) ∧
      I.amalgam.rows.IsLawfulBelow (coatomD, j) (fun d ↦ w (multiOldCell I canonicalMult d)) ∧
      ∀ z ∈ (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), j),
        w z = w (multiOldCell I canonicalMult (copyBase I z)) := by
  refine ⟨fun hw ↦ ⟨isLawfulBelow_coatom_of_isLawfulBelow_univ R hw (by decide),
    isLawfulBelow_coatom_of_isLawfulBelow_univ R hw (by decide),
    fun z hz ↦ eq_copyBase_of_isLawfulBelow R hw hz⟩, fun ⟨hC, hD, he⟩ ↦ ?_⟩
  exact (Rows.isLawfulBelow_congr he).mpr
    (hP (fun d ↦ w (multiOldCell I canonicalMult d)) hC hD)

/-- A cell below both coatoms at the grade `k` lies below the common face at the grade
`min k 3`. -/
theorem mem_below_inter_coatoms {k : ℕ} {d : Fin I.amalgam.card}
    (hC : d ∈ I.amalgam.toCellScheme.below (coatomC, k))
    (hD : d ∈ I.amalgam.toCellScheme.below (coatomD, k)) :
    d ∈ I.amalgam.toCellScheme.below (coatomC ∩ coatomD, min k 3) := by
  have hsub := subset_inter hC.1 hD.1
  exact ⟨hsub, le_min hC.2 ((I.amalgam.isWellFormed.isWellFormed.grade_le_card d).trans
    ((card_le_card hsub).trans (by decide : #(coatomC ∩ coatomD) ≤ 3)))⟩

/-- **The capped lift from a coatom into the full scope, from the product clause.**  Let `B` be one
coatom and `B'` the other.  Under the product clause at the grade `k` and the lift of the amalgam
from the common face into `B'`, the canonical multi-layer scheme lifts capped from `(B, k)` to
`(univ, k)`: glue the prescription on `B` with the lift into `B'` of the ambient's labelling of
`B'` (prescribed on the common face by the prescription), and read the result through the bases.
The ambient is read through the bases (forcedness), so the cap agreement holds at the copies. -/
theorem cappedLift_of_canonicalProduct {B B' : Finset (Fin 5)}
    (hBB' : (B = coatomC ∧ B' = coatomD) ∨ (B = coatomD ∧ B' = coatomC)) {k : ℕ}
    (hP : I.CanonicalProduct R k)
    (hsub : coatomC ∩ coatomD ⊆ B')
    (hF : I.amalgam.rows.CappedLift (X := (coatomC ∩ coatomD, min k 3)) (Y := (B', k))
      ⟨hsub, min_le_left _ _⟩) :
    (canonicalMultiScheme I R).rows.CappedLift (X := (B, k)) (Y := ((univ : Finset (Fin 5)), k))
      ⟨subset_univ _, le_rfl⟩ := by
  classical
  have hB : B ≠ univ := by rcases hBB' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hB' : B' ≠ univ := by rcases hBB' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  -- A cell below both coatoms at the grade `k` is below the common face.
  have hface (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (B, k))
      (hd' : d ∈ I.amalgam.toCellScheme.below (B', k)) :
      d ∈ I.amalgam.toCellScheme.below (coatomC ∩ coatomD, min k 3) := by
    rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [mem_below_inter_coatoms hd hd', mem_below_inter_coatoms hd' hd]
  -- An old cell below `(univ, k)` lies below one of the two coatoms.
  have hcov (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ k) :
      d ∈ I.amalgam.toCellScheme.below (B, k) ∨ d ∈ I.amalgam.toCellScheme.below (B', k) := by
    rcases I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d)
      (I.scope_ne_univ d) with h | h <;> rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨h, hd⟩, .inr ⟨h, hd⟩, .inr ⟨h, hd⟩, .inl ⟨h, hd⟩]
  have hFB : ((coatomC ∩ coatomD : Finset (Fin 5)), min k 3) ≤ (B, k) :=
    ⟨by rcases hBB' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [inter_subset_left, inter_subset_right], min_le_left _ _⟩
  refine (Rows.cappedLift_iff_forall_exists _).mpr fun c hc p q hp hq hpq ↦ ?_
  -- The prescription and the ambient as labellings of all cells.
  set P := Rows.extendBot (D := (canonicalMultiScheme I R).toCellScheme) (B, k) p with hPdef
  set Q := Rows.extendBot (D := (canonicalMultiScheme I R).toCellScheme)
    ((univ : Finset (Fin 5)), k) q with hQdef
  have hQ : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), k)
      fun z ↦ Q z := Rows.isLawfulBelow_extendBot.mpr hq
  have hPA : I.amalgam.rows.IsLawfulBelow (B, k) fun d ↦ P (multiOldCell I canonicalMult d) :=
    (isLawfulBelow_multiOldCell_iff hB).mp (Rows.isLawfulBelow_extendBot.mpr hp)
  have hQA : I.amalgam.rows.IsLawfulBelow (B', k) fun d ↦ Q (multiOldCell I canonicalMult d) :=
    (isLawfulBelow_multiOldCell_iff hB').mp (hQ.mono (X := (B', k)) ⟨subset_univ _, le_rfl⟩)
  -- The prescription agrees with the ambient capped at `c` at the old cells below `B`.
  have hagree (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (B, k)) :
      min (Q (multiOldCell I canonicalMult d)) c = min (P (multiOldCell I canonicalMult d)) c := by
    have hm : multiOldCell I canonicalMult d ∈
        (canonicalMultiScheme I R).toCellScheme.below (B, k) :=
      multiOldCell_mem_below hd
    have hmU : multiOldCell I canonicalMult d ∈
        (canonicalMultiScheme I R).toCellScheme.below ((univ : Finset (Fin 5)), k) :=
      multiOldCell_mem_below ⟨subset_univ _, hd.2⟩
    rw [hQdef, hPdef, Rows.extendBot_of_mem q hmU, Rows.extendBot_of_mem p hm]
    exact hpq ⟨_, hm⟩
  -- The lift of the ambient on `B'` from the common face, prescribed there by `P`.
  obtain ⟨r, hr, hrc, hrp⟩ := (Rows.cappedLift_iff_forall_exists _).mp hF c hc
    (fun d ↦ P (multiOldCell I canonicalMult d.1)) (fun d ↦ Q (multiOldCell I canonicalMult d.1))
    (hPA.mono hFB) hQA fun d ↦ hagree d.1 (I.amalgam.toCellScheme.below_mono hFB d.2)
  -- The glued labelling of the amalgam.
  set V : Fin I.amalgam.card → Label.{u} := fun d ↦
    if hd : d ∈ I.amalgam.toCellScheme.below (B, k) then P (multiOldCell I canonicalMult d)
    else Rows.extendBot (B', k) r d with hVdef
  have hVB (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (B, k)) :
      V d = P (multiOldCell I canonicalMult d) := dite_eq_left hd
  have hVB' (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (B', k)) :
      V d = r ⟨d, hd⟩ := by
    by_cases hdB : d ∈ I.amalgam.toCellScheme.below (B, k)
    · rw [hVB d hdB]
      exact (hrp ⟨d, hface d hdB hd⟩).symm
    · rw [hVdef]
      simp only [dite_eq_right hdB]
      exact Rows.extendBot_of_mem r hd
  have hVlB : I.amalgam.rows.IsLawfulBelow (B, k) fun d ↦ V d :=
    (Rows.isLawfulBelow_congr hVB).mpr hPA
  have hVlB' : I.amalgam.rows.IsLawfulBelow (B', k) fun d ↦ V d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hVB' d hd).trans
      (Rows.extendBot_of_mem r hd).symm).mpr (Rows.isLawfulBelow_extendBot.mpr hr)
  have hlaw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), k)
      fun z ↦ V (copyBase I z) := by
    rcases hBB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hP V hVlB hVlB', hP V hVlB' hVlB]
  refine ⟨fun z ↦ V (copyBase I z), hlaw, fun z ↦ ?_, fun d ↦ ?_⟩
  · -- The cap agreement: the ambient is read through the bases.
    have hqz : q z = Q (multiOldCell I canonicalMult (copyBase I z)) := by
      rw [← eq_copyBase_of_isLawfulBelow R hQ z.2, hQdef, Rows.extendBot_of_mem q z.2]
    -- The labelling at a cell below the cap is `V` at its base, by definition.
    change min (V (copyBase I z.1)) c = _
    rw [hqz]
    have hgz : I.amalgam.toCellScheme.grade (copyBase I z) ≤ k :=
      (grade_copyBase R z.1).trans_le z.2.2
    rcases hcov _ hgz with h | h
    · rw [hVB _ h, hagree _ h]
    · by_cases hdB : copyBase I z.1 ∈ I.amalgam.toCellScheme.below (B, k)
      · rw [hVB _ hdB, hagree _ hdB]
      · rw [hVB' _ h]
        exact hrc ⟨_, h⟩
  · -- The restriction to `(B, k)` is the prescription.
    obtain ⟨e, he⟩ := exists_eq_multiOldCell (r := canonicalRows I R) (z := d.1)
      fun hU ↦ hB (univ_subset_iff.mp (hU ▸ d.2.1))
    have heB : e ∈ I.amalgam.toCellScheme.below (B, k) := by
      have := d.2
      rw [he, CellScheme.mem_below, gradedIndex_multiOldCell] at this
      exact this
    -- The restricted labelling at `d` is `V` at its base, by definition.
    change V (copyBase I d.1) = p d
    rw [he, copyBase_multiOldCell, hVB e heB, hPdef, ← he, Rows.extendBot_of_mem p d.2]

end VaughtConjecture.OrderedLayer

namespace VaughtConjecture.Seed

open Finset Label CellScheme OrderedLayer

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} {R : CopyRows I}

/-! ### The step from the product clause -/

/-- **The multi-layer step from the product clause.**  Under the product clause at the grades
`1, …, 4`, copy rows that are coded and lawful below both coatoms give the multi-layer step of the
canonical multi-layer scheme: the rows are consistent by the product clause, the lifts into the
full scope are the lifts from the common face (`Seed.hasCommonFaceLifts`), and the glued labelling
read through the bases is lawful.  The hypothesis at the grade `4` fails at all six compiled seeds,
for every copy rows (`Seed.not_canonicalProduct_seedHG` and its companions), so this form applies
at none of them; the form that applies to `seedHG` is
`Seed.canonicalMultiStep_of_productBelowTop`. -/
theorem canonicalMultiStep_of_product
    (hP : ∀ j, 1 ≤ j → j ≤ 4 → I.CanonicalProduct R j)
    (hcode : ∀ (k : Fin 4) (i : Fin 2) (d : Fin I.amalgam.card),
      I.amalgam.toCellScheme.grade d ≤ (k : ℕ) + 1 →
        R k i d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hpair : ∀ (k : Fin 4) (i : Fin 2),
      I.amalgam.rows.IsLawfulBelow (coatomC, (k : ℕ) + 1) (fun d ↦ R k i d) ∧
        I.amalgam.rows.IsLawfulBelow (coatomD, (k : ℕ) + 1) (fun d ↦ R k i d)) :
    I.MultiLayerStep canonicalMult (canonicalRows I R) where
  pos _ := two_pos
  row_lt k i z hz := by
    rw [canonicalRows_apply R k i z]
    exact hcode k i _ ((grade_copyBase R z).trans_le hz.2)
  isLawfulBelow_row k i := by
    have := hP ((k : ℕ) + 1) (by omega) (by omega) (R k i) (hpair k i).1 (hpair k i).2
    simpa only [canonicalRows_apply] using this
  cappedLift_left k hk1 hk4 := cappedLift_of_canonicalProduct R (.inl ⟨rfl, rfl⟩) (hP k hk1 hk4)
    inter_subset_right (I.hasCommonFaceLifts k hk1 hk4).2
  cappedLift_right k hk1 hk4 := cappedLift_of_canonicalProduct R (.inr ⟨rfl, rfl⟩) (hP k hk1 hk4)
    inter_subset_left (I.hasCommonFaceLifts k hk1 hk4).1
  exists_isLawful := by
    have hlab := I.amalgam.isLawful
    refine ⟨fun z ↦ I.amalgam.label (copyBase I z), ?_,
      fun d ↦ congrArg I.amalgam.label (copyBase_multiOldCell I d)⟩
    exact (hP 4 (by omega) le_rfl _ (hlab.isLawfulBelow _) (hlab.isLawfulBelow _)).isLawful
      fun z ↦ mem_below_univ_four_multi z

/-- **The completion from the product clause**: a seed on five points with copy rows satisfying the
product clause at the grades `1, …, 4`, coded and lawful below both coatoms, has a completion below
the full grade (the canonical multi-layer scheme). -/
theorem nonempty_completionBelowFullGrade_of_canonicalProduct
    (hP : ∀ j, 1 ≤ j → j ≤ 4 → I.CanonicalProduct R j)
    (hcode : ∀ (k : Fin 4) (i : Fin 2) (d : Fin I.amalgam.card),
      I.amalgam.toCellScheme.grade d ≤ (k : ℕ) + 1 →
        R k i d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hpair : ∀ (k : Fin 4) (i : Fin 2),
      I.amalgam.rows.IsLawfulBelow (coatomC, (k : ℕ) + 1) (fun d ↦ R k i d) ∧
        I.amalgam.rows.IsLawfulBelow (coatomD, (k : ℕ) + 1) (fun d ↦ R k i d)) :
    Nonempty (CompletionBelowFullGrade I) :=
  (canonicalMultiStep_of_product hP hcode hpair).nonempty_completionBelowFullGrade

variable (I) in
/-- A seed on five points **has a step of the canonical multi-layer scheme** when some copy rows
give the canonical multi-layer scheme the multi-layer step. -/
def HasCanonicalMultiStep : Prop :=
  ∃ R : CopyRows I, I.MultiLayerStep canonicalMult (canonicalRows I R)

/-- **A step of the canonical multi-layer scheme gives a completion below the full grade.** -/
theorem HasCanonicalMultiStep.nonempty_completionBelowFullGrade (h : I.HasCanonicalMultiStep) :
    Nonempty (CompletionBelowFullGrade I) :=
  h.choose_spec.nonempty_completionBelowFullGrade

end VaughtConjecture.Seed

namespace VaughtConjecture.OrderedLayer

open Finset Label CellScheme

variable {α : Ordinal.{u}}

/-! ### The top grade for seeds with bottom apexes -/

variable {I : Seed.{u} α 3}

variable (I) in
/-- **The top row of the amalgam**: `ω + 4` at the cells of grade `4`, `⊥` elsewhere. -/
noncomputable def amalgamTopRow (d : Fin I.amalgam.card) : Label.{u} :=
  topRow (I.amalgam.toCellScheme.gradedIndex d)

/-- The top row of the amalgam is `ω + 4` at the cells of grade `4` and `⊥` elsewhere. -/
theorem amalgamTopRow_apply (d : Fin I.amalgam.card) :
    amalgamTopRow I d = if I.amalgam.toCellScheme.grade d = 4 then gridPoint 4 1 else ⊥ := rfl

variable {R : CopyRows I}

/-- With the top row at the grade `4`, the row of every cell of grade `4` of the canonical
multi-layer scheme over a seed with bottom apexes is `⊥` exactly at the cells of grade other
than `4`. -/
theorem row_eq_bot_iff_of_grade_four_canonical (hI : I.HasBottomApexes)
    (hR3 : ∀ i, R 3 i = amalgamTopRow I) {s : Fin (canonicalMultiScheme I R).card}
    (hs : (canonicalMultiScheme I R).toCellScheme.grade s = 4)
    (t : (canonicalMultiScheme I R).toCellScheme.below
      ((canonicalMultiScheme I R).toCellScheme.gradedIndex s)) :
    (canonicalMultiScheme I R).rows.row s t = ⊥ ↔
      (canonicalMultiScheme I R).toCellScheme.grade t.1 ≠ 4 := by
  rcases multiCell_cases (r := canonicalRows I R) s with ⟨a, rfl⟩ | ⟨k, i, rfl⟩
  · rw [grade_multiOldCell] at hs
    exact row_multiOldCell_eq_bot_iff hI hs t
  · rw [grade_multiNewCell] at hs
    obtain rfl : k = 3 := Fin.ext (by omega)
    rw [row_canonical, hR3, amalgamTopRow, topRow]
    -- The top row at the base, by its definition through the graded index.
    change (if I.amalgam.toCellScheme.grade (copyBase I t.1) = 4 then _ else _) = ⊥ ↔ _
    rw [grade_copyBase]
    split_ifs with h
    · exact ⟨fun h' ↦ absurd h' (gridPoint_ne_bot 4 1), fun h' ↦ absurd h h'⟩
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- With the top row at the grade `4`, a labelling lawful below `(univ, 4)` is constant on the
cells of grade `4`: both copies of grade `4` read every cell of grade `4` at `ω + 4`, so each is
at most every cell of grade `4`, and each cell of grade `4` is at most one of them. -/
theorem eq_of_grade_four_canonical (hR3 : ∀ i, R 3 i = amalgamTopRow I)
    {w : Fin (canonicalMultiScheme I R).card → Label.{u}}
    (hw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4)
      fun z ↦ w z)
    {z : Fin (canonicalMultiScheme I R).card}
    (hz : (canonicalMultiScheme I R).toCellScheme.grade z = 4) :
    w z = w (multiNewCell I canonicalMult 3 0) := by
  obtain ⟨-, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  have gκ (i : Fin 2) : (canonicalMultiScheme I R).toCellScheme.grade
      (multiNewCell I canonicalMult 3 i) = 4 :=
    grade_multiNewCell (r := canonicalRows I R) 3 i
  have bel (i : Fin 2) (y : Fin (canonicalMultiScheme I R).card) :
      y ∈ (canonicalMultiScheme I R).toCellScheme.below
        ((canonicalMultiScheme I R).toCellScheme.gradedIndex
          (multiNewCell I canonicalMult 3 i)) := by
    rw [gradedIndex_multiNewCell]; exact ⟨subset_univ _, grade_le_four_multi y⟩
  -- Each copy of grade `4` is at most every cell of grade `4`.
  have low (i : Fin 2) (y : Fin (canonicalMultiScheme I R).card)
      (hy : (canonicalMultiScheme I R).toCellScheme.grade y = 4) :
      w (multiNewCell I canonicalMult 3 i) ≤ w y := by
    have L := hl _ (mem_below_univ_four_multi (multiNewCell I canonicalMult 3 i))
    have hrow : (canonicalMultiScheme I R).rows.row (multiNewCell I canonicalMult 3 i)
          ⟨multiNewCell I canonicalMult 3 i, bel i _⟩ ≤
        (canonicalMultiScheme I R).rows.row (multiNewCell I canonicalMult 3 i) ⟨y, bel i y⟩ := by
      rw [row_canonical, row_canonical, hR3, amalgamTopRow, amalgamTopRow, topRow, topRow]
      -- Both readings are the top row at the bases, by its definition through the graded index.
      change (if I.amalgam.toCellScheme.grade (copyBase I (multiNewCell I canonicalMult 3 i)) = 4
        then _ else _) ≤ (if I.amalgam.toCellScheme.grade (copyBase I y) = 4 then _ else _)
      rw [grade_copyBase, grade_copyBase, gκ, hy]
    have := L.le_of_le hrow (by dsimp only; rw [hy, gκ])
    simp only [min_self] at this
    exact this.trans (min_le_left _ _)
  have h01 : w (multiNewCell I canonicalMult 3 0) = w (multiNewCell I canonicalMult 3 1) :=
    le_antisymm (low 0 _ (gκ 1)) (low 1 _ (gκ 0))
  refine le_antisymm ?_ (low 0 z hz)
  obtain ⟨u, hu, hle⟩ := ha z _ (mem_below_univ_four_multi (multiNewCell I canonicalMult 3 0))
    (by rw [scope_multiNewCell]; exact subset_univ _) (hz.trans (gκ 0).symm)
  obtain ⟨k', i'', hk', rfl⟩ := exists_eq_multiNewCell (hu.trans (gradedIndex_multiNewCell 3 0))
  obtain rfl : k' = 3 := Fin.ext (by omega)
  match i'' with
  | ⟨0, _⟩ => exact hle
  | ⟨1, _⟩ => exact hle.trans h01.ge

/-- With the top row at the grade `4`, a labelling lawful below `(univ, 4)` that is not `⊥` at the
first copy of grade `4` is `⊥` below the grade `4`: the row of that copy is `⊥` there. -/
theorem eq_bot_of_grade_four_canonical (hI : I.HasBottomApexes)
    (hR3 : ∀ i, R 3 i = amalgamTopRow I)
    {w : Fin (canonicalMultiScheme I R).card → Label.{u}}
    (hw : (canonicalMultiScheme I R).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4)
      fun z ↦ w z)
    (hΩ : w (multiNewCell I canonicalMult 3 0) ≠ ⊥) {z : Fin (canonicalMultiScheme I R).card}
    (hz : (canonicalMultiScheme I R).toCellScheme.grade z ≠ 4) : w z = ⊥ := by
  obtain ⟨-, hl, -⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  have hz' : z ∈ (canonicalMultiScheme I R).toCellScheme.below
      ((canonicalMultiScheme I R).toCellScheme.gradedIndex (multiNewCell I canonicalMult 3 0)) := by
    rw [gradedIndex_multiNewCell]; exact ⟨subset_univ _, grade_le_four_multi z⟩
  have := (hl _ (mem_below_univ_four_multi (multiNewCell I canonicalMult 3 0))).eq_bot
    (d := ⟨z, hz'⟩) ((row_eq_bot_iff_of_grade_four_canonical hI hR3
      (grade_multiNewCell 3 0) ⟨z, hz'⟩).mpr hz)
  exact (min_eq_bot.mp this).resolve_right hΩ

end VaughtConjecture.OrderedLayer

namespace VaughtConjecture.Seed

open Finset Label CellScheme OrderedLayer

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} {R : CopyRows I}

/-- **The multi-layer step from the product clause below the top grade**, for a seed with bottom
apexes and the top row at the grade `4`: the product clause at the grades `1, 2, 3`, with copy rows
at those grades coded and lawful below both coatoms, gives the multi-layer step.  At the grade `4`
the row is the labelling of `ω + 4` alone (`OrderedLayer.isLawfulBelow_omega_of_rows`), the lifts
come from those at the grade `3`
(`OrderedLayer.cappedLift_four_of_oldCells`), and the glued labelling is the labelling of `⊤`
alone. -/
theorem canonicalMultiStep_of_productBelowTop (hI : I.HasBottomApexes)
    (hR3 : ∀ i, R 3 i = amalgamTopRow I)
    (hP : ∀ j, 1 ≤ j → j ≤ 3 → I.CanonicalProduct R j)
    (hcode : ∀ (k : Fin 4) (i : Fin 2) (d : Fin I.amalgam.card), (k : ℕ) ≤ 2 →
      I.amalgam.toCellScheme.grade d ≤ (k : ℕ) + 1 →
        R k i d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hpair : ∀ (k : Fin 4) (i : Fin 2), (k : ℕ) ≤ 2 →
      I.amalgam.rows.IsLawfulBelow (coatomC, (k : ℕ) + 1) (fun d ↦ R k i d) ∧
        I.amalgam.rows.IsLawfulBelow (coatomD, (k : ℕ) + 1) (fun d ↦ R k i d)) :
    I.MultiLayerStep canonicalMult (canonicalRows I R) := by
  -- The grade `4` of the canonical multi-layer scheme.
  have hΩ (Ω : Label.{u}) (h : IsSelfVisible 4 Ω) := isLawfulBelow_omega_of_rows
    (S := canonicalMultiScheme I R) grade_le_four_multi
    (fun _ hs ↦ row_eq_bot_iff_of_grade_four_canonical hI hR3 hs) h
  have lift4 {B : Finset (Fin 5)} (hB : B = coatomC ∨ B = coatomD)
      (h3 : (canonicalMultiScheme I R).rows.CappedLift (X := (B, 3))
        (Y := ((univ : Finset (Fin 5)), 3)) ⟨subset_univ _, le_rfl⟩) :=
    cappedLift_four_of_oldCells hI (S := canonicalMultiScheme I R) (multiOldCell I canonicalMult)
      gradedIndex_multiOldCell (fun _ hz ↦ exists_eq_multiOldCell hz)
      (fun _ ha ↦ row_multiOldCell_eq_bot_iff hI ha) grade_le_four_multi
      (multiNewCell I canonicalMult 3 0) (fun _ hw _ hz ↦ eq_of_grade_four_canonical hR3 hw hz)
      (fun _ hw hT _ hz ↦ eq_bot_of_grade_four_canonical hI hR3 hw hT hz) hΩ hB h3
  have liftC (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :=
    cappedLift_of_canonicalProduct R (.inl ⟨rfl, rfl⟩) (hP k hk1 hk3) inter_subset_right
      (I.hasCommonFaceLifts k hk1 (by omega)).2
  have liftD (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :=
    cappedLift_of_canonicalProduct R (.inr ⟨rfl, rfl⟩) (hP k hk1 hk3) inter_subset_left
      (I.hasCommonFaceLifts k hk1 (by omega)).1
  refine ⟨fun _ ↦ two_pos, fun k i z hz ↦ ?_, fun k i ↦ ?_, fun k hk1 hk4 ↦ ?_,
    fun k hk1 hk4 ↦ ?_, ⟨fun z ↦ if (canonicalMultiScheme I R).toCellScheme.grade z = 4 then ⊤
      else ⊥, (hΩ ⊤ (isSelfVisible_top 4)).isLawful mem_below_univ_four_multi, fun d ↦ ?_⟩⟩
  · rw [canonicalRows_apply R k i z]
    rcases (show (k : ℕ) ≤ 2 ∨ k = 3 by omega) with hk | rfl
    · exact hcode k i _ hk ((grade_copyBase R z).trans_le hz.2)
    · rw [hR3, amalgamTopRow, topRow]
      split_ifs
      · exact gridPoint_lt_omega0_sq 4 1
      · exact WithBot.bot_lt_coe _
  · rcases (show (k : ℕ) ≤ 2 ∨ k = 3 by omega) with hk | rfl
    · have := hP ((k : ℕ) + 1) (by omega) (by omega) (R k i) (hpair k i hk).1 (hpair k i hk).2
      simpa only [canonicalRows_apply] using this
    · have h4 := hΩ _ (isSelfVisible_gridPoint 4 1)
      refine (Rows.isLawfulBelow_congr (X := ((univ : Finset (Fin 5)), 4))
        (w := fun z ↦ if (canonicalMultiScheme I R).toCellScheme.grade z = 4 then gridPoint 4 1
          else ⊥) fun z _ ↦ ?_).mp h4
      simp only [canonicalRows_apply, hR3, amalgamTopRow_apply, grade_copyBase]
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact liftC k hk1 hk3
    · exact lift4 (.inl rfl) (liftC 3 (by omega) le_rfl)
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact liftD k hk1 hk3
    · exact lift4 (.inr rfl) (liftD 3 (by omega) le_rfl)
  · dsimp only
    rw [grade_multiOldCell, hI.label_eq]

/-- **The completion from the product clause below the top grade**, for a seed with bottom apexes
and the top row at the grade `4`. -/
theorem nonempty_completionBelowFullGrade_of_canonicalProductBelowTop (hI : I.HasBottomApexes)
    (hR3 : ∀ i, R 3 i = amalgamTopRow I)
    (hP : ∀ j, 1 ≤ j → j ≤ 3 → I.CanonicalProduct R j)
    (hcode : ∀ (k : Fin 4) (i : Fin 2) (d : Fin I.amalgam.card), (k : ℕ) ≤ 2 →
      I.amalgam.toCellScheme.grade d ≤ (k : ℕ) + 1 →
        R k i d < ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u}))
    (hpair : ∀ (k : Fin 4) (i : Fin 2), (k : ℕ) ≤ 2 →
      I.amalgam.rows.IsLawfulBelow (coatomC, (k : ℕ) + 1) (fun d ↦ R k i d) ∧
        I.amalgam.rows.IsLawfulBelow (coatomD, (k : ℕ) + 1) (fun d ↦ R k i d)) :
    Nonempty (CompletionBelowFullGrade I) :=
  (canonicalMultiStep_of_productBelowTop hI hR3 hP hcode hpair).nonempty_completionBelowFullGrade

/-- A multi-layer step lifts capped from each full coatom graded face `(copyCoatom i, k)` into
`(univ, k)`. -/
theorem MultiLayerStep.cappedLift_copyCoatom {M : Fin 4 → ℕ} {r : MultiRows I M}
    (h : I.MultiLayerStep M r) (i : Fin 2) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (multiLayerScheme I M r).rows.CappedLift (X := (copyCoatom i, k))
      (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩ := by
  have key : ∀ B : Finset (Fin 5), B = coatomC ∨ B = coatomD →
      (multiLayerScheme I M r).rows.CappedLift (X := (B, k))
        (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩ := by
    rintro B (rfl | rfl)
    exacts [h.cappedLift_left k hk1 hk4, h.cappedLift_right k hk1 hk4]
  exact key _ (copyCoatom_eq i)

end VaughtConjecture.Seed

end

-- VaughtConjecture.Extension.RankProfileScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.ProfileScheme
-- import VaughtConjecture.Extension.CanonicalMultiScheme

/-!
# The rank-normalized profile scheme on five points, and its lift at the grade three

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`).

Let `I` be any seed on five points.  The **rank-normalized catalogue at the grade `j`**
(`rankCat I j`) is the set of profiles (labellings of all the cells of the amalgam) lawful on the
grade-`j` cut and fixed by the orbit code at the grade `3` (`Label.orbitCode`), which places the
values of a labelling by the ranks of their keys and keeps their finite parts below `3`; such
profiles take their values in `Label.codeGrid 3 (2 N)` for `N` cells.  The **rank-normalized profile
scheme** `rankScheme I J` is the profile scheme of `VaughtConjecture.Extension.ProfileScheme` over
these catalogues, with agreement heights in `Label.grid 3 (2 N + 2)`.

**Extension from the boundary at the grade `3`** (`exists_extension`, `exists_extension_bot`).  For
a top layer `J ≤ 3`, a profile `P` of the catalogue at the grade `3`, a cap `h` self-visible and
short at `3` other than `⊥`, and a labelling `w` lawful below `(C, 3)` and `(D, 3)` agreeing with
`P` capped at `h` at the old cells, the field labelling of the orbit code of `w`, read by the orbit
decoder of `w` at `h`, is lawful below `(univ, 3)`, equal to `w` at the old cells, and agrees with
the field labelling of `P` capped at `h` at every cell below `(univ, 3)`.  The ingredients are the
relative room of the orbit code (`Label.min_orbitCode_eq`), the transfer of capped agreement to
agreement heights at short caps (`Label.min_agreementHeight_eq_of_isShort`), the literal reading and
the cap of the orbit decoder (`Label.orbitDecoder_orbitCode`, `Label.min_orbitDecoder_eq`), and the
positive-cap transport (`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`).  This holds for every seed
on five points.

**Consequences** (every seed on five points; compiled in this repository (theorem named)):

* the rows of the cells at `(univ, 3)` are lawful below `(univ, 3)`, short at `3` and never the
  formal top (`isLawfulBelow_rowBelow_three`, `isShort_ne_top_rowBelow`), and the rows extend from
  the boundary along each of them at every short positive cap (`extendsFromBoundary_row`) and at `⊥`
  (`extendsFromBoundary_bot`);
* **the capped lift at the grade `3` from the lift at the grade `2`** (`cappedLift_three_of_two`):
  in `rankScheme I 3`, if the rows lift capped from `(C, 2)` (resp. `(D, 2)`) into `(univ, 2)`, they
  lift capped from `(C, 3)` (resp. `(D, 3)`) into `(univ, 3)`, by the one-grade lift
  `CellScheme.Rows.cappedLift_of_boundaries_short`; the lift at the grade `2` is a hypothesis;
* **configured lifts** (`exists_lift_fieldLabelling`): at every ambient labelling that is the field
  labelling of a profile of the catalogue at the grade `3`, at every short positive cap, every
  prescription on a coatom agreeing with it capped lifts.  In particular the failure at the top of a
  bounded value set of `ProfileCatalogue.not_cappedLift_three` has no counterpart at these ambient
  labellings.  These are lifts at particular ambient labellings, not the capped lift at every
  ambient labelling.

**Not proved here.**  The lifts at the grades `1` and `2`: the rows of the cells at `(univ, 2)` read
the new cells of grade `1` and `2` at grid points of finite part `3`, so they are not short at `2`,
and the one-grade lift does not apply as stated; the other fields of `Seed.MultiLayerStep`
(positivity at `(univ, 4)`, coding, consistency at the grades `1, 2`, `exists_isLawful`).  So no
completion below the full grade is claimed for any seed.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`, Layer 3,
3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.RankProfile

open Finset Label CellScheme OrderedLayer ProfileScheme
open ProfileCatalogue (Profile IsCutLawful)

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-! ### The rank-normalized catalogues
-/

open Classical in
/-- The **rank-normalized catalogue at the grade `j`**: the profiles lawful on the grade-`j` cut and
fixed by the orbit code at the grade `3` (`Label.orbitCode`), which places the values by the ranks
of their keys; their values lie in the code grid `Label.codeGrid 3 (2 N)` for `N` cells. -/
noncomputable def rankCat (j : ℕ) : Finset (Profile I) :=
  (Fintype.piFinset fun _ ↦ codeGrid 3 (2 * I.amalgam.card)).filter
    fun P ↦ IsCutLawful I j P ∧ orbitCode 3 P = P

/-- The block bound `2 N + 2` of the cut grid, for `N` cells of the amalgam. -/
abbrev gridBound : ℕ := 2 * I.amalgam.card + 2

/-- **The rank-normalized profile scheme with top layer `J`**. -/
noncomputable abbrev rankScheme (J : ℕ) : Scheme.{u} 5 := scheme (rankCat I) (gridBound I) J

variable {I}

/-- Membership in the rank-normalized catalogue. -/
theorem mem_rankCat {j : ℕ} {P : Profile I} :
    P ∈ rankCat I j ↔ IsCutLawful I j P ∧ orbitCode 3 P = P := by
  classical
  simp only [rankCat, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun d ↦ ?_, h⟩⟩
  rw [← congrFun h.2 d]
  exact orbitMap_mem_codeGrid (by simp) _

/-- A profile of the rank-normalized catalogue takes its values in the code grid. -/
theorem mem_codeGrid_of_mem_rankCat {j : ℕ} {P : Profile I} (hP : P ∈ rankCat I j)
    (d : Fin I.amalgam.card) : P d ∈ codeGrid 3 (gridBound I) := by
  rw [← (mem_rankCat.mp hP).2]
  exact orbitMap_mem_codeGrid (by simp) _

/-- A profile of the rank-normalized catalogue lies below the ceiling of the cut grid. -/
theorem le_ceiling_of_mem_rankCat {j : ℕ} {P : Profile I} (hP : P ∈ rankCat I j)
    (d : Fin I.amalgam.card) : P d ≤ gridPoint 3 (gridBound I) :=
  le_gridPoint_of_mem_codeGrid (mem_codeGrid_of_mem_rankCat hP d)

/-- The catalogues decrease with the grade. -/
theorem mem_rankCat_of_le {j j' : ℕ} {P : Profile I} (hP : P ∈ rankCat I j) (hj : j' ≤ j) :
    P ∈ rankCat I j' := by
  obtain ⟨⟨hC, hD⟩, ho⟩ := mem_rankCat.mp hP
  exact mem_rankCat.mpr ⟨⟨hC.mono (X := (coatomC, j')) ⟨subset_rfl, hj⟩,
    hD.mono (X := (coatomD, j')) ⟨subset_rfl, hj⟩⟩, ho⟩

/-- The profile constantly `⊥` is in every catalogue. -/
theorem bot_mem_rankCat (j : ℕ) : (fun _ ↦ ⊥ : Profile I) ∈ rankCat I j :=
  mem_rankCat.mpr ⟨⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩,
    funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl⟩

/-! ### Rows and field labellings
-/

variable {cat : ℕ → Finset (Profile I)} {B J : ℕ}

/-- The row of a new cell is the field labelling of its profile with itself. -/
theorem rows_eq_fieldLabelling (k : Fin 4) (i : ℕ) (z : Fin (multiCard I (mult cat J))) :
    rows cat B J k i z =
      fieldLabelling cat B J (entry cat ((k : ℕ) + 1) i) (entry cat ((k : ℕ) + 1) i) z := rfl

/-- The row of a new cell, read below its graded index, is the field labelling of its profile. -/
theorem rowBelow_multiNewCell (k : Fin 4) (i : Fin (mult cat J k)) {Y : Finset (Fin 5) × ℕ}
    (hu : (scheme cat B J).toCellScheme.gradedIndex (multiNewCell I (mult cat J) k i) = Y)
    (d : (scheme cat B J).toCellScheme.below Y) :
    (scheme cat B J).rows.rowBelow (multiNewCell I (mult cat J) k i) hu d =
      fieldLabelling cat B J (entry cat ((k : ℕ) + 1) i) (entry cat ((k : ℕ) + 1) i) d :=
  row_multiNewCell k i _

/-- A cell below `(univ, k)` of scope other than the ground set is an old cell of grade at most `k`.
-/
theorem exists_old_of_mem_below {K : ℕ} {z : Fin (scheme cat B J).card}
    (hz : z ∈ (scheme cat B J).toCellScheme.below ((univ : Finset (Fin 5)), K))
    (hne : (scheme cat B J).toCellScheme.scope z ≠ univ) :
    ∃ d, z = multiOldCell I (mult cat J) d ∧ I.amalgam.toCellScheme.grade d ≤ K := by
  obtain ⟨d, rfl⟩ := exists_eq_multiOldCell hne
  refine ⟨d, rfl, ?_⟩
  have := hz.2
  rwa [gradedIndex_multiOldCell] at this

/-! ### Extension from the boundary at the grade `3`
-/

/-- **Extension from the boundary along the field labelling of a profile, at a short cap.**  In the
rank-normalized profile scheme with top layer `J ≤ 3`, let `P` be a profile of the catalogues of the
grades `1, …, 3`, `h` a cap self-visible and short at `3` other than `⊥`, and `w` a labelling lawful
below `(C, 3)` and `(D, 3)` that agrees with `P` capped at `h` at the old cells of grade at most
`3`.  Then some labelling lawful below `(univ, 3)` equals `w` at the old cells and agrees with the
field labelling of `P` capped at `h` at every cell below `(univ, 3)`.

The extension is the field labelling of the orbit code `Q` of `w` (completed by `P` at the cells of
grade above `3`), read by the orbit decoder of `w` at `h`: `Q` agrees with `P` capped at `h` by the
relative room of the orbit code (`Label.min_orbitCode_eq`), hence so do the agreement heights
(`Label.min_agreementHeight_eq_of_isShort`); the decoder reads `Q` literally as `w`
(`Label.orbitDecoder_orbitCode`) and keeps the cap at the agreement heights
(`Label.min_orbitDecoder_eq`); lawfulness is the positive-cap transport
`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`, with the field labelling of `P` as companion. -/
theorem exists_extension (hJ : J ≤ 3) {P : Profile I} (hP : P ∈ rankCat I 3) {h : Label.{u}}
    (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : h ≠ ⊥)
    {w : Fin (rankScheme I J).card → Label.{u}}
    (hwC : (rankScheme I J).rows.IsLawfulBelow (coatomC, 3) fun z ↦ w z)
    (hwD : (rankScheme I J).rows.IsLawfulBelow (coatomD, 3) fun z ↦ w z)
    (hwP : ∀ d : Fin I.amalgam.card, I.amalgam.toCellScheme.grade d ≤ 3 →
      min (w (multiOldCell I (mult (rankCat I) J) d)) h = min (P d) h) :
    ∃ r : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (rankScheme I J).rows.IsLawfulBelow (univ, 3) r ∧
      (∀ z, (rankScheme I J).toCellScheme.scope z.1 ≠ univ → r z = w z) ∧
      ∀ z, min (r z) h = min (fieldLabelling (rankCat I) (gridBound I) J P P z) h := by
  classical
  -- The old labels: `w` up to the grade `3`, `P` above.
  set W : Profile I := fun d ↦
    if I.amalgam.toCellScheme.grade d ≤ 3 then w (multiOldCell I (mult (rankCat I) J) d)
    else P d with hW
  have hWw (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      W d = w (multiOldCell I (mult (rankCat I) J) d) := by rw [hW]; exact ite_eq_left hd
  have hWlaw (X : Finset (Fin 5)) (hX : X ≠ univ)
      (hwX : (rankScheme I J).rows.IsLawfulBelow (X, 3) fun z ↦ w z) :
      I.amalgam.rows.IsLawfulBelow (X, 3) fun d ↦ W d := by
    have h1 := (isLawfulBelow_multiOldCell_iff hX).mp hwX
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (X, 3))
      fun d hd ↦ (hWw d hd.2).symm).mp h1
  have hWC := hWlaw coatomC (by decide) hwC
  have hWD := hWlaw coatomD (by decide) hwD
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P d) h := by
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ 3
    · rw [hWw d hd]; exact hwP d hd
    · rw [hW]; simp only [ite_eq_right hd]
  -- Its orbit code `Q`, a profile of the catalogues, agreeing with `P` and `W` capped at `h`.
  set Q : Profile I := orbitCode 3 W with hQ
  have hPo := (mem_rankCat.mp hP).2
  have hQP (d : Fin I.amalgam.card) : min (Q d) h = min (P d) h :=
    min_orbitCode_eq hh hs hPo hWP d
  have hQW (d : Fin I.amalgam.card) : min (Q d) h = min (W d) h := (hQP d).trans (hWP d).symm
  have hQ3 : Q ∈ rankCat I 3 := mem_rankCat.mpr ⟨⟨hWC.orbitCode fun d ↦ d.2.2,
    hWD.orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hcat (R : Profile I) (hR : R ∈ rankCat I 3) (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ J) :
      R ∈ rankCat I j := mem_rankCat_of_le hR (hj.trans hJ)
  -- The two field labellings, lawful below `(univ, 3)`.
  have hfield (R : Profile I) (hR : R ∈ rankCat I 3) :
      (rankScheme I J).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
        fun z ↦ fieldLabelling (rankCat I) (gridBound I) J R R z :=
    isLawfulBelow_fieldLabelling le_rfl (mem_rankCat.mp hR).1.1 (mem_rankCat.mp hR).1.2
      (fun _ _ ↦ rfl) (le_ceiling_of_mem_rankCat hR) (hcat R hR)
  have hval (d : Fin I.amalgam.card) :
      Q d ∈ codeGrid 3 (gridBound I) ∧ P d ∈ codeGrid 3 (gridBound I) :=
    ⟨mem_codeGrid_of_mem_rankCat hQ3 d, mem_codeGrid_of_mem_rankCat hP d⟩
  -- The capped agreement of the decoded field labelling of `Q` with that of `P`.
  have hag (z : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
      min (orbitDecoder 3 W h (fieldLabelling (rankCat I) (gridBound I) J Q Q z)) h =
        min (fieldLabelling (rankCat I) (gridBound I) J P P z) h := by
    rcases multiCell_cases (r := rows (rankCat I) (gridBound I) J) z.1 with ⟨d, hd⟩ | ⟨k, i, hk⟩
    · rw [hd, fieldLabelling_multiOldCell, fieldLabelling_multiOldCell,
        orbitDecoder_orbitCode hQW d]
      exact hWP d
    · rw [hk, fieldLabelling_multiNewCell, fieldLabelling_multiNewCell,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid 3 _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs hval hQP _
  refine ⟨fun z ↦ orbitDecoder 3 W h (fieldLabelling (rankCat I) (gridBound I) J Q Q z),
    (hfield Q hQ3).map_of_min_eq (hfield P hP) (fun z ↦ z.2.2) (isWitness_orbitDecoder hh hb) hb
      hag, fun z hz ↦ ?_, hag⟩
  obtain ⟨d, hd, hd3⟩ := exists_old_of_mem_below z.2 hz
  -- The decoded field labelling at the old cell `z`.
  change orbitDecoder 3 W h (fieldLabelling (rankCat I) (gridBound I) J Q Q z.1) = w z.1
  rw [hd, fieldLabelling_multiOldCell, orbitDecoder_orbitCode hQW d, hWw d hd3]

/-- **Extension from the boundary at the cap `⊥`.**  In the rank-normalized profile scheme with top
layer `J ≤ 3`, every labelling lawful below `(C, 3)` and `(D, 3)` extends, unchanged at the old
cells, to a labelling lawful below `(univ, 3)`: the field labelling of its orbit code, read by its
orbit decoder at the least grid point `3`. -/
theorem exists_extension_bot (hJ : J ≤ 3) {w : Fin (rankScheme I J).card → Label.{u}}
    (hwC : (rankScheme I J).rows.IsLawfulBelow (coatomC, 3) fun z ↦ w z)
    (hwD : (rankScheme I J).rows.IsLawfulBelow (coatomD, 3) fun z ↦ w z) :
    ∃ r : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (rankScheme I J).rows.IsLawfulBelow (univ, 3) r ∧
      ∀ z, (rankScheme I J).toCellScheme.scope z.1 ≠ univ → r z = w z := by
  classical
  set W : Profile I := fun d ↦
    if I.amalgam.toCellScheme.grade d ≤ 3 then w (multiOldCell I (mult (rankCat I) J) d)
    else ⊥ with hW
  have hWw (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      W d = w (multiOldCell I (mult (rankCat I) J) d) := by rw [hW]; exact ite_eq_left hd
  have hWlaw (X : Finset (Fin 5)) (hX : X ≠ univ)
      (hwX : (rankScheme I J).rows.IsLawfulBelow (X, 3) fun z ↦ w z) :
      I.amalgam.rows.IsLawfulBelow (X, 3) fun d ↦ W d := by
    have h1 := (isLawfulBelow_multiOldCell_iff hX).mp hwX
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (X, 3))
      fun d hd ↦ (hWw d hd.2).symm).mp h1
  set Q : Profile I := orbitCode 3 W with hQ
  have hQ3 : Q ∈ rankCat I 3 := mem_rankCat.mpr ⟨⟨(hWlaw coatomC (by decide) hwC).orbitCode
    fun d ↦ d.2.2, (hWlaw coatomD (by decide) hwD).orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hQW (d : Fin I.amalgam.card) : min (Q d) (gridPoint 3 0) = min (W d) (gridPoint 3 0) :=
    min_orbitCode_gridPoint_zero d
  have hfield := isLawfulBelow_fieldLabelling (cat := rankCat I) (B := gridBound I) (J := J)
    le_rfl (mem_rankCat.mp hQ3).1.1 (mem_rankCat.mp hQ3).1.2 (fun _ _ ↦ rfl)
    (le_ceiling_of_mem_rankCat hQ3) fun j _ hj ↦ mem_rankCat_of_le hQ3 (hj.trans hJ)
  have hag (z : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
      min (orbitDecoder 3 W (gridPoint 3 0)
        (fieldLabelling (rankCat I) (gridBound I) J Q Q z)) (gridPoint 3 0) =
        min (fieldLabelling (rankCat I) (gridBound I) J Q Q z) (gridPoint 3 0) := by
    rcases multiCell_cases (r := rows (rankCat I) (gridBound I) J) z.1 with ⟨d, hd⟩ | ⟨k, i, hk⟩
    · rw [hd, fieldLabelling_multiOldCell, orbitDecoder_orbitCode hQW d]
      exact (hQW d).symm
    · rw [hk, fieldLabelling_multiNewCell]
      exact min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
        (bot_mem_grid 3 _) _ _).1)
  refine ⟨fun z ↦ orbitDecoder 3 W (gridPoint 3 0)
    (fieldLabelling (rankCat I) (gridBound I) J Q Q z),
    hfield.map_of_min_eq hfield (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint 3 0) (gridPoint_ne_bot 3 0))
      (gridPoint_ne_bot 3 0) hag, fun z hz ↦ ?_⟩
  obtain ⟨d, hd, hd3⟩ := exists_old_of_mem_below z.2 hz
  -- The decoded field labelling at the old cell `z`.
  change orbitDecoder 3 W (gridPoint 3 0) (fieldLabelling (rankCat I) (gridBound I) J Q Q z.1) =
    w z.1
  rw [hd, fieldLabelling_multiOldCell, orbitDecoder_orbitCode hQW d, hWw d hd3]

/-! ### The serving rows at `(univ, 3)` and the lift at the grade `3`
-/

/-- The cells at `(univ, 3)`: new cells of grade `3`, whose profile is in the catalogue at the grade
`3`. -/
theorem exists_profile_of_gradedIndex {u : Fin (rankScheme I J).card}
    (hu : (rankScheme I J).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), 3)) :
    ∃ (i : Fin (mult (rankCat I) J 2)), u = multiNewCell I (mult (rankCat I) J) 2 i := by
  obtain ⟨k, i, hk, rfl⟩ := exists_eq_multiNewCell hu
  obtain rfl : k = 2 := Fin.ext (by omega)
  exact ⟨i, rfl⟩

/-- A row lawful below a pair equal to the graded index of its cell is consistent there. -/
theorem isLawfulBelow_row_of_rowBelow {n : ℕ} {S : Scheme.{u} n} {u : Fin S.card}
    {Y : Finset (Fin n) × ℕ} (hu : S.toCellScheme.gradedIndex u = Y)
    (h : S.rows.IsLawfulBelow Y (S.rows.rowBelow u hu)) :
    S.rows.IsLawfulBelow (S.toCellScheme.gradedIndex u) (S.rows.row u) := by
  subst hu
  exact h

/-- **The row of a cell at `(univ, 3)` is lawful below `(univ, 3)`** (consistency), for a top layer
`J ≤ 3`. -/
theorem isLawfulBelow_rowBelow_three (hJ : J ≤ 3) (i : Fin (mult (rankCat I) J 2))
    (hu : (rankScheme I J).toCellScheme.gradedIndex (multiNewCell I (mult (rankCat I) J) 2 i) =
      ((univ : Finset (Fin 5)), 3)) :
    (rankScheme I J).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
      ((rankScheme I J).rows.rowBelow _ hu) := by
  have hP : entry (rankCat I) 3 i ∈ rankCat I 3 := entry_mem_of_lt_mult i
  have h := isLawfulBelow_fieldLabelling (cat := rankCat I) (B := gridBound I) (J := J) le_rfl
    (mem_rankCat.mp hP).1.1 (mem_rankCat.mp hP).1.2 (fun _ _ ↦ rfl)
    (le_ceiling_of_mem_rankCat hP) fun j _ hj ↦ mem_rankCat_of_le hP (hj.trans hJ)
  convert h using 1
  funext d
  exact rowBelow_multiNewCell 2 i hu d

/-- The row of a cell at `(univ, 3)` is short at `3` and never the formal top. -/
theorem isShort_ne_top_rowBelow (i : Fin (mult (rankCat I) J 2))
    (hu : (rankScheme I J).toCellScheme.gradedIndex (multiNewCell I (mult (rankCat I) J) 2 i) =
      ((univ : Finset (Fin 5)), 3))
    (d : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
    IsShort 3 ((rankScheme I J).rows.rowBelow _ hu d) ∧
      (rankScheme I J).rows.rowBelow _ hu d ≠ ⊤ := by
  have hP : entry (rankCat I) 3 i ∈ rankCat I 3 := entry_mem_of_lt_mult i
  rw [rowBelow_multiNewCell]
  rcases multiCell_cases (r := rows (rankCat I) (gridBound I) J) d.1 with ⟨e, he⟩ | ⟨k, j, hk⟩
  · rw [he, fieldLabelling_multiOldCell]
    exact ⟨isShort_of_mem_codeGrid (mem_codeGrid_of_mem_rankCat hP e),
      ne_top_of_mem_codeGrid (mem_codeGrid_of_mem_rankCat hP e)⟩
  · rw [hk, fieldLabelling_multiNewCell]
    have hm := (agreementHeight_spec (bot_mem_grid 3 (gridBound I)) (entry (rankCat I) 3 i)
      (entry (rankCat I) ((k : ℕ) + 1) j)).1
    exact ⟨isShort_of_mem_grid hm, ne_top_of_mem_grid hm⟩

/-- The two orders of the coatoms at the grade `3`. -/
def IsCoatomPair (U V : Finset (Fin 5) × ℕ) : Prop :=
  (U = (coatomC, 3) ∧ V = (coatomD, 3)) ∨ (U = (coatomD, 3) ∧ V = (coatomC, 3))

/-- The two coatoms, in either order, as `C` and `D`. -/
theorem IsCoatomPair.lawful {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    {w : Fin (rankScheme I J).card → Label.{u}}
    (hwU : (rankScheme I J).rows.IsLawfulBelow U fun z ↦ w z)
    (hwV : (rankScheme I J).rows.IsLawfulBelow V fun z ↦ w z) :
    (rankScheme I J).rows.IsLawfulBelow (coatomC, 3) (fun z ↦ w z) ∧
      (rankScheme I J).rows.IsLawfulBelow (coatomD, 3) fun z ↦ w z := by
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hwU, hwV⟩, ⟨hwV, hwU⟩]

/-- An old cell of grade at most `3` lies below one of the coatoms of a pair. -/
theorem IsCoatomPair.mem {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
    multiOldCell I (mult (rankCat I) J) d ∈ (rankScheme I J).toCellScheme.below U ∨
      multiOldCell I (mult (rankCat I) J) d ∈ (rankScheme I J).toCellScheme.below V := by
  have h := mem_below_coatom_of_ne_multi (r := rows (rankCat I) (gridBound I) J)
    (multiOldCell_mem_below (X := ((univ : Finset (Fin 5)), 3)) ⟨subset_univ _, hd⟩)
    (scope_multiOldCell_ne d)
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h.symm]

/-- The cells on the boundary of a pair have scope other than the ground set. -/
theorem IsCoatomPair.scope_ne {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    {z : Fin (rankScheme I J).card}
    (hz : z ∈ (rankScheme I J).toCellScheme.below U ∨ z ∈ (rankScheme I J).toCellScheme.below V) :
    (rankScheme I J).toCellScheme.scope z ≠ univ := by
  intro h
  have hsub : ∀ X : Finset (Fin 5) × ℕ, z ∈ (rankScheme I J).toCellScheme.below X →
      (univ : Finset (Fin 5)) ⊆ X.1 := fun X hX ↦ h ▸ hX.1
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with hz | hz <;>
    exact absurd (hsub _ hz) (by decide)

/-- **Extension from the boundary along a serving row at `(univ, 3)`**, at every cap self-visible
and short at `3` other than `⊥` (`exists_extension`), for either order of the coatoms. -/
theorem extendsFromBoundary_row (hJ : J ≤ 3) {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    (i : Fin (mult (rankCat I) J 2))
    (hu : (rankScheme I J).toCellScheme.gradedIndex (multiNewCell I (mult (rankCat I) J) 2 i) =
      ((univ : Finset (Fin 5)), 3))
    {h : Label.{u}} (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : ⊥ < h) :
    (rankScheme I J).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) h
      ((rankScheme I J).rows.rowBelow _ hu) := by
  intro w hwU hwV hwS
  have hP : entry (rankCat I) 3 i ∈ rankCat I 3 := entry_mem_of_lt_mult i
  obtain ⟨hwC, hwD⟩ := hUV.lawful hwU hwV
  have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      min (w (multiOldCell I (mult (rankCat I) J) d)) h = min (entry (rankCat I) 3 i d) h := by
    have h1 := hwS ⟨_, multiOldCell_mem_below (X := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, hd⟩⟩ (hUV.mem d hd)
    rw [rowBelow_multiNewCell] at h1
    -- The field labelling of the profile at the old cell `d`.
    change _ = min (fieldLabelling (rankCat I) (gridBound I) J (entry (rankCat I) 3 i)
      (entry (rankCat I) 3 i) (multiOldCell I (mult (rankCat I) J) d)) h at h1
    rwa [fieldLabelling_multiOldCell] at h1
  obtain ⟨r, hr, hrw, hrc⟩ := exists_extension hJ hP hh hs hb.ne' hwC hwD hwP
  refine ⟨r, hr, fun d hd ↦ hrw d (hUV.scope_ne hd), fun d ↦ ?_⟩
  rw [rowBelow_multiNewCell]
  exact hrc d

/-- **Extension from the boundary at the cap `⊥`**, for either order of the coatoms. -/
theorem extendsFromBoundary_bot (hJ : J ≤ 3) {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V) :
    (rankScheme I J).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) ⊥ fun _ ↦ ⊥ := by
  intro w hwU hwV _
  obtain ⟨hwC, hwD⟩ := hUV.lawful hwU hwV
  obtain ⟨r, hr, hrw⟩ := exists_extension_bot hJ hwC hwD
  exact ⟨r, hr, fun d hd ↦ hrw d (hUV.scope_ne hd), fun _ ↦ by simp⟩

/-- **The capped lift at the grade `3` from the lift at the grade `2`**, from either coatom, in the
rank-normalized profile scheme with top layer `3`, for every seed on five points.  It is the
one-grade lift `CellScheme.Rows.cappedLift_of_boundaries_short`: the boundary lifts are those of the
amalgam (`OrderedLayer.cappedLift_multiOld`), the extension from the boundary at `⊥` is
`extendsFromBoundary_bot`, and every cell at `(univ, 3)` serves the positive caps
(`isLawfulBelow_rowBelow_three`, `isShort_ne_top_rowBelow`, `extendsFromBoundary_row`).  The lift at
the grade `2` is a hypothesis. -/
theorem cappedLift_three_of_two {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    (hlift : (rankScheme I 3).rows.CappedLift (X := (U.1, 2)) (Y := ((univ : Finset (Fin 5)), 2))
      ⟨subset_univ _, le_rfl⟩) :
    (rankScheme I 3).rows.CappedLift (X := U) (Y := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, by rcases hUV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact le_rfl⟩ := by
  classical
  have hfaces (X : Finset (Fin 5)) (hX : X ∈ I.amalgam.toCellScheme.faces) (hX3 : 3 ≤ #X) :
      (X, 3) ∈ (rankScheme I 3).toCellScheme.gradedFaces := ⟨hX, by omega, hX3⟩
  have hO : ((coatomC ∩ coatomD : Finset (Fin 5)), 3) ∈
      (rankScheme I 3).toCellScheme.gradedFaces :=
    hfaces _ I.inter_coatoms_mem_faces (by decide)
  have hCf : ((coatomC : Finset (Fin 5)), 3) ∈ (rankScheme I 3).toCellScheme.gradedFaces :=
    hfaces _ (coatomC_mem_faces I) (by decide)
  have hDf : ((coatomD : Finset (Fin 5)), 3) ∈ (rankScheme I 3).toCellScheme.gradedFaces :=
    hfaces _ (coatomD_mem_faces I) (by decide)
  -- A cell at `(univ, 3)`: the profile constantly `⊥`.
  obtain ⟨i₀, hi₀, -⟩ := exists_entry_eq (bot_mem_rankCat (I := I) 3)
  have hi₀m : i₀ < mult (rankCat I) 3 2 := by rwa [mult_of_lt (by decide)]
  have hY : ∃ t, (rankScheme I 3).toCellScheme.gradedIndex t = ((univ : Finset (Fin 5)), 3) :=
    ⟨multiNewCell I (mult (rankCat I) 3) 2 ⟨i₀, hi₀m⟩, gradedIndex_multiNewCell _ _⟩
  have hrow : ∀ u (hu : (rankScheme I 3).toCellScheme.gradedIndex u =
      ((univ : Finset (Fin 5)), 3)),
      (rankScheme I 3).rows.IsLawfulBelow ((rankScheme I 3).toCellScheme.gradedIndex u)
        ((rankScheme I 3).rows.row u) ∧
      (∀ d, IsShort 3 ((rankScheme I 3).rows.rowBelow u hu d)) ∧
      (∀ d, (rankScheme I 3).rows.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible 3 h → IsShort 3 h → ⊥ < h →
        (rankScheme I 3).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) h
          ((rankScheme I 3).rows.rowBelow u hu) := by
    intro u hu
    obtain ⟨i, rfl⟩ := exists_profile_of_gradedIndex hu
    exact ⟨isLawfulBelow_row_of_rowBelow hu (isLawfulBelow_rowBelow_three le_rfl i hu),
      fun d ↦ (isShort_ne_top_rowBelow i hu d).1,
      fun d ↦ (isShort_ne_top_rowBelow i hu d).2,
      fun h hh hs hb ↦ extendsFromBoundary_row le_rfl hUV i hu hh hs hb⟩
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq _ hCf (by decide)
    exact Rows.cappedLift_of_boundaries_short (j := 2) (U₀ := (coatomC, 3)) (V₀ := (coatomD, 3))
      (O₀ := (coatomC ∩ coatomD, 3)) (U := (coatomC, 3)) (V := (coatomD, 3))
      (O := (coatomC ∩ coatomD, 3)) (subset_univ _)
      ⟨multiOldCell I _ c, (gradedIndex_multiOldCell c).trans hc⟩ hlift le_rfl
      ⟨inter_subset_left, le_rfl⟩ ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hDf (by decide) _)
      (extendsFromBoundary_bot le_rfl (.inl ⟨rfl, rfl⟩)) le_rfl
      ⟨inter_subset_left, le_rfl⟩ ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hDf (by decide) _) hY hrow
  · obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq _ hDf (by decide)
    exact Rows.cappedLift_of_boundaries_short (j := 2) (U₀ := (coatomD, 3)) (V₀ := (coatomC, 3))
      (O₀ := (coatomC ∩ coatomD, 3)) (U := (coatomD, 3)) (V := (coatomC, 3))
      (O := (coatomC ∩ coatomD, 3)) (subset_univ _)
      ⟨multiOldCell I _ c, (gradedIndex_multiOldCell c).trans hc⟩ hlift le_rfl
      ⟨inter_subset_right, le_rfl⟩ ⟨inter_subset_left, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h2.1 h1.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hCf (by decide) _)
      (extendsFromBoundary_bot le_rfl (.inr ⟨rfl, rfl⟩)) le_rfl
      ⟨inter_subset_right, le_rfl⟩ ⟨inter_subset_left, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h2.1 h1.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hCf (by decide) _) hY hrow

/-! ### Configured lifts at every field labelling
-/

/-- **Extension from the boundary along the field labelling of any profile of the catalogue at the
grade `3`**, at every cap self-visible and short at `3` other than `⊥`, for either order of the
coatoms (`exists_extension`). -/
theorem extendsFromBoundary_fieldLabelling (hJ : J ≤ 3) {U V : Finset (Fin 5) × ℕ}
    (hUV : IsCoatomPair U V) {P : Profile I} (hP : P ∈ rankCat I 3) {h : Label.{u}}
    (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : h ≠ ⊥) :
    (rankScheme I J).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) h
      fun z ↦ fieldLabelling (rankCat I) (gridBound I) J P P z := by
  intro w hwU hwV hwS
  obtain ⟨hwC, hwD⟩ := hUV.lawful hwU hwV
  have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      min (w (multiOldCell I (mult (rankCat I) J) d)) h = min (P d) h := by
    have h1 := hwS ⟨_, multiOldCell_mem_below (X := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, hd⟩⟩ (hUV.mem d hd)
    -- The field labelling of `P` at the old cell `d`.
    change _ = min (fieldLabelling (rankCat I) (gridBound I) J P P
      (multiOldCell I (mult (rankCat I) J) d)) h at h1
    rwa [fieldLabelling_multiOldCell] at h1
  obtain ⟨r, hr, hrw, hrc⟩ := exists_extension hJ hP hh hs hb hwC hwD hwP
  exact ⟨r, hr, fun d hd ↦ hrw d (hUV.scope_ne hd), hrc⟩

/-- **The configured lift at every field labelling** (top layer `J ≤ 3`, every seed on five points).
For every profile `P` of the catalogue at the grade `3`, every cap `h` self-visible and short at `3`
other than `⊥`, and every prescription `f` lawful below `(C, 3)` (or `(D, 3)`) that agrees with the
field labelling of `P` capped at `h`, some labelling lawful below `(univ, 3)` restricts to `f` and
agrees with the field labelling of `P` capped at `h`: the lift through the coatom and the common
face (`CellScheme.Rows.exists_lift_of_boundary`) followed by the extension from the boundary
(`extendsFromBoundary_fieldLabelling`).  It is a lift at the ambient labellings that are field
labellings of profiles of the catalogue, at the short caps, not the capped lift at every ambient
labelling. -/
theorem exists_lift_fieldLabelling (hJ : J ≤ 3) {U V : Finset (Fin 5) × ℕ}
    (hUV : IsCoatomPair U V) {P : Profile I} (hP : P ∈ rankCat I 3) {h : Label.{u}}
    (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : h ≠ ⊥)
    {f : (rankScheme I J).toCellScheme.below U → Label.{u}}
    (hf : (rankScheme I J).rows.IsLawfulBelow U f)
    (hfS : ∀ e, min (f e) h = min (fieldLabelling (rankCat I) (gridBound I) J P P e) h) :
    ∃ r : (rankScheme I J).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (rankScheme I J).rows.IsLawfulBelow (univ, 3) r ∧
      (∀ e : (rankScheme I J).toCellScheme.below U, r ⟨e.1, (rankScheme I J).toCellScheme.below_mono
        (show U ≤ ((univ : Finset (Fin 5)), 3) by
          rcases hUV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨subset_univ _, le_rfl⟩) e.2⟩ = f e) ∧
      ∀ d, min (r d) h = min (fieldLabelling (rankCat I) (gridBound I) J P P d) h := by
  have hcat (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ J) : P ∈ rankCat I j := mem_rankCat_of_le hP (hj.trans hJ)
  have hS := isLawfulBelow_fieldLabelling (cat := rankCat I) (B := gridBound I) (J := J) le_rfl
    (mem_rankCat.mp hP).1.1 (mem_rankCat.mp hP).1.2 (fun _ _ ↦ rfl)
    (le_ceiling_of_mem_rankCat hP) hcat
  have hO : ((coatomC ∩ coatomD : Finset (Fin 5)), 3) ∈
      (rankScheme I J).toCellScheme.gradedFaces := ⟨I.inter_coatoms_mem_faces, by omega, by decide⟩
  have hCf : ((coatomC : Finset (Fin 5)), 3) ∈ (rankScheme I J).toCellScheme.gradedFaces :=
    ⟨coatomC_mem_faces I, by omega, by decide⟩
  have hDf : ((coatomD : Finset (Fin 5)), 3) ∈ (rankScheme I J).toCellScheme.gradedFaces :=
    ⟨coatomD_mem_faces I, by omega, by decide⟩
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Rows.exists_lift_of_boundary (O := (coatomC ∩ coatomD, 3)) (U := (coatomC, 3))
      (V := (coatomD, 3)) (Y := ((univ : Finset (Fin 5)), 3)) le_rfl ⟨inter_subset_left, le_rfl⟩
      ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hDf (by decide) _) hh hS
      (extendsFromBoundary_fieldLabelling hJ (.inl ⟨rfl, rfl⟩) hP hh hs hb) hf hfS
  · exact Rows.exists_lift_of_boundary (O := (coatomC ∩ coatomD, 3)) (U := (coatomD, 3))
      (V := (coatomC, 3)) (Y := ((univ : Finset (Fin 5)), 3)) le_rfl ⟨inter_subset_right, le_rfl⟩
      ⟨inter_subset_left, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h2.1 h1.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_multiOld hO hCf (by decide) _) hh hS
      (extendsFromBoundary_fieldLabelling hJ (.inr ⟨rfl, rfl⟩) hP hh hs hb) hf hfS

end VaughtConjecture.RankProfile

end

-- VaughtConjecture.Extension.SectionInterface
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.RankProfileScheme
-- import VaughtConjecture.Extension.TowerSection

/-!
# Selected sections through the tower at the grade two, read by a layer of profiles

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`; here
the interface between the lower layers of the tower and a grade-`3` layer of rank-normalized
profiles).

Let `I` be a seed on five points and `T 2 = I.tower 2` the tower of field layers up to the grade `2`
(module `VaughtConjecture.Extension.Tower`).  A grade-`3` layer of profiles over `T 2` gives the
cell of a profile `P` of `RankProfile.rankCat I 3` a row reading the old cells by `P` and the new
cells of `T 2` by a labelling chosen for `P`.  A **section operator** (`SectionOp`) is one function
`σ` from profiles to labellings of the cells of `T 2`, fixed before any prescription, cap or ambient
labelling.  The clauses asked of it, for the profiles of the catalogue:

* (i) **lawful** (`SectionOp.IsLawful`): `σ P` is lawful below `(univ, 2)` in `T 2`;
* (ii) **short** (`SectionOp.IsShort`): every value of `σ P` is short at `3` and not the formal top,
  as the rows of the cells at `(univ, 3)` must be for the one-grade lift;
* (iii) **literal** (`SectionOp.IsLiteral`): `σ P` reads every old cell by `P`;
* (iv) **capped agreement at a cap `h`** (`SectionOp.IsCapAgreeingAt`): profiles `P`, `Q` of the
  catalogue that agree capped at `h` at every old cell have sections that agree capped at `h` at
  every cell of `T 2`.

**The cap class.**  The one-grade lift `CellScheme.Rows.cappedLift_of_boundaries_short` uses the
extension from the boundary at the caps self-visible and short at `3`, and the consistency of the
rows of a grade-`3` layer of profiles uses (iv) at agreement heights in `Label.grid 3`, which are
self-visible and short at `3`.  So (iv) is needed at the caps self-visible and short at `3`.

**The interface theorem** (`exists_sectionOp`; compiled in this repository, for every seed on five
points).  The tower section operator `towerSectionOp`, the tower section at the grade `2`
(`Seed.towerSection`, module `VaughtConjecture.Extension.TowerSection`) read by the upper decoder
(`Label.upperDecoderAt` at the cap grade `3`, module `VaughtConjecture.Extension.UpperDecoderAt`),
satisfies (i) (`towerSectionOp_isLawful`), (ii) (`towerSectionOp_isShort`: its values lie in
`Label.codeGrid 3 (2 N + 2)`), (iii) (`towerSectionOp_isLiteral`), and (iv) at every cap
self-visible and short at `3` (`towerSectionOp_isCapAgreeingAt`).  It is one function of the
profile; its only hypothesis is the seed.  The orbit decoder of the tower's own extension at `⊥`
reads an agreement height between the codes of two keys as the lower key, which breaks (iv) at a cap
`ω * γ + 3` that is not short at the grade of the layer; the upper decoder reads it as the largest
label of the code grid self-visible at `3` and at most the next value.

**(iv) at every cap short at `3` fails** (`not_isCapAgreeingAt_of_collision`,
`not_isCapAgreeingAt_one`, `not_isCapAgreeingAt_one_seedL`, `not_forall_isCapAgreeingAt_of_isShort`;
refuted, negative special case named).  For every seed whose coatom types are `TL` and `T5` (`seedL`
among them), and every section operator that is lawful and literal at the profiles of the catalogue,
(iv) fails at the cap `1`, which is short at `3` (`isShort_three_one`) and not self-visible at `3`
(`not_isSelfVisible_three_one`).  The two profiles are the profiles of five parameters
(`ProfileCatalogue.tripleProfile`) `P₁ = (1, 2, 1, 2, ⊥)` and `Q₁ = (1, 2, 2, 2, ⊥)`; they lie in
the catalogue (`tripleProfile_mem_rankCat`, all their values lie in the natural strip below `3`,
which the orbit code keeps) and agree capped at `1`.  The argument: availability for `σ Q₁` from the
cell at `({0, 1, 2, 3}, 2)`, labelled `2`, gives a cell `u` at `(univ, 2)` with `σ Q₁ u ≥ 2`;
locality at `u` with `Q₁ ({3}, 1) = 1 < 2 = Q₁ ({4}, 1)` makes the row of `u` read `({3}, 1)`
strictly below `({4}, 1)`; capped agreement at `1` gives `σ P₁ u ≥ 1`, hence `σ P₁ u > 1`, the label
`1` not being self-visible at the grade `2` of `u`; and then `σ P₁` has a collision at `u`
(`Label.eq_of_transformsTo_collision`): the label `1`, not self-visible at `2`, at both cells, below
the label at `u`, which forces the row of `u` to read them alike.  The general form
(`not_isCapAgreeingAt_of_collision`) holds for every seed on five points and every pair of profiles
with such a collision.

So the cap class of (iv) cannot be widened to the caps short at `3`; this refutes that widened
statement, not (iv) at the caps self-visible and short at `3`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`, Layer 3,
3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.SectionInterface

open Finset Label CellScheme
open ProfileCatalogue (Profile IsCutLawful)
open RankProfile (rankCat mem_rankCat)

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-- A **section operator**: one labelling of the cells of `T 2` for each profile. -/
abbrev SectionOp := Profile I → Fin (I.tower 2).card → Label.{u}

namespace SectionOp

variable {I}

/-- (i) **Lawful**: the section of every profile of the catalogue at the grade `3` is lawful below
`(univ, 2)` in `T 2`. -/
def IsLawful (σ : SectionOp I) : Prop :=
  ∀ P ∈ rankCat I 3, (I.tower 2).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 2) fun t ↦ σ P t

/-- (ii) **Short**: every value of the section of a profile of the catalogue is short at `3` and not
the formal top. -/
def IsShort (σ : SectionOp I) : Prop :=
  ∀ P ∈ rankCat I 3, ∀ t, Label.IsShort 3 (σ P t) ∧ σ P t ≠ ⊤

/-- (iii) **Literal**: the section of a profile reads every old cell by the profile. -/
def IsLiteral (σ : SectionOp I) : Prop := ∀ P d, σ P (I.towerEmbed 2 d) = P d

/-- (iv) **Capped agreement at the cap `h`**: profiles of the catalogue agreeing capped at `h` at
every old cell have sections agreeing capped at `h` at every cell of `T 2`. -/
def IsCapAgreeingAt (σ : SectionOp I) (h : Label.{u}) : Prop :=
  ∀ P ∈ rankCat I 3, ∀ Q ∈ rankCat I 3, (∀ d, min (P d) h = min (Q d) h) →
    ∀ t, min (σ P t) h = min (σ Q t) h

end SectionOp

/-! ### The interface at the caps self-visible and short at `3`
-/

variable {I}

variable (I) in
/-- **The tower section operator**: the tower section at the grade `2` (`Seed.towerSection`), with
the block bound `2 N + 2` of the catalogue (`RankProfile.gridBound`), read by the upper decoder
(`Label.upperDecoderAt` at the cap grade `3`).  One function of the profile. -/
noncomputable def towerSectionOp : SectionOp I :=
  fun P ↦ I.towerSection (RankProfile.gridBound I) 2 P

/-- (i) The tower section operator is lawful. -/
theorem towerSectionOp_isLawful : (towerSectionOp I).IsLawful := fun P hP ↦ by
  obtain ⟨⟨hC, hD⟩, -⟩ := mem_rankCat.mp hP
  exact Seed.isLawfulBelow_towerSection
    (I.scope_subset_or (x := Fin.last 4) (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp)
      (by decide)) 2 (by omega)
    (hC.mono (X := (OrderedLayer.coatomC, 2)) ⟨subset_rfl, by omega⟩)
    (hD.mono (X := (OrderedLayer.coatomD, 2)) ⟨subset_rfl, by omega⟩)

/-- (ii) The tower section operator is short at `3` and never the formal top: its values lie in the
code grid `codeGrid 3 (2 N + 2)`. -/
theorem towerSectionOp_isShort : (towerSectionOp I).IsShort := fun P hP t ↦ by
  have hm := Seed.towerSection_mem_codeGrid 2 (by omega)
    (fun d ↦ RankProfile.mem_codeGrid_of_mem_rankCat hP d) t
  exact ⟨isShort_of_mem_codeGrid hm, ne_top_of_mem_codeGrid hm⟩

/-- (iii) The tower section operator is literal. -/
theorem towerSectionOp_isLiteral : (towerSectionOp I).IsLiteral := fun P d ↦
  Seed.towerSection_towerEmbed 2 P d

/-- (iv) **The tower section operator agrees capped at every cap self-visible and short at `3`**
(`Seed.min_towerSection_eq`). -/
theorem towerSectionOp_isCapAgreeingAt {h : Label.{u}} (hh : IsSelfVisible 3 h)
    (hs : Label.IsShort 3 h) : (towerSectionOp I).IsCapAgreeingAt h := fun _ hP _ _ hPQ t ↦
  Seed.min_towerSection_eq hh hs 2 le_rfl
    (fun d ↦ RankProfile.mem_codeGrid_of_mem_rankCat hP d) hPQ t

/-- **The interface theorem at the caps self-visible and short at `3`**, for every seed on five
points: one section operator through `T 2` is lawful, short at `3` and never the formal top,
literal, and agrees capped at every cap self-visible and short at `3` (`towerSectionOp`). -/
theorem exists_sectionOp : ∃ σ : SectionOp I, σ.IsLawful ∧ σ.IsShort ∧ σ.IsLiteral ∧
    ∀ h, IsSelfVisible 3 h → Label.IsShort 3 h → σ.IsCapAgreeingAt h :=
  ⟨towerSectionOp I, towerSectionOp_isLawful, towerSectionOp_isShort, towerSectionOp_isLiteral,
    fun _ hh hs ↦ towerSectionOp_isCapAgreeingAt hh hs⟩

/-! ### The collision
-/

/-- **Capped agreement fails at a collision.**  Let `σ` be lawful and literal, and let `P`, `Q` be
profiles of the catalogue that agree capped at a label `e` not self-visible at `2`.  Let `d₁`, `d₂`
be cells of grade `1` and `s` a cell of grade `2` of the amalgam, with `P = e` at `d₁` and `d₂`,
`Q d₁ = e < Q d₂ ≤ Q s`.  Then `σ` is not cap-agreeing at `e`: availability for `σ Q` from `s` gives
a cell `u` at `(univ, 2)` with `σ Q u ≥ Q s`, locality there makes its row read `d₁` strictly below
`d₂`, and capped agreement would put `σ P u` above `e`, a collision at `u` that forces the row to
read `d₁` and `d₂` alike (`Label.eq_of_transformsTo_collision`). -/
theorem not_isCapAgreeingAt_of_collision {σ : SectionOp I} (hlaw : σ.IsLawful)
    (hlit : σ.IsLiteral) {P Q : Profile I} (hP : P ∈ rankCat I 3) (hQ : Q ∈ rankCat I 3)
    {e : Label.{u}} (hev : ¬ IsSelfVisible 2 e) (hPQ : ∀ d, min (P d) e = min (Q d) e)
    {d₁ d₂ s : Fin I.amalgam.card} (hg₁ : I.amalgam.toCellScheme.grade d₁ = 1)
    (hg₂ : I.amalgam.toCellScheme.grade d₂ = 1) (hgs : I.amalgam.toCellScheme.grade s = 2)
    (hP₁ : P d₁ = e) (hP₂ : P d₂ = e) (hQ₁ : Q d₁ = e) (hQ₂ : e < Q d₂) (hQs : Q d₂ ≤ Q s) :
    ¬ σ.IsCapAgreeingAt e := by
  intro hcap
  obtain ⟨hvisQ, hlocQ, havQ⟩ := Rows.isLawfulBelow_iff_forall.mp (hlaw Q hQ)
  obtain ⟨hvisP, hlocP, -⟩ := Rows.isLawfulBelow_iff_forall.mp (hlaw P hP)
  -- A cell at `(univ, 2)`, and availability for `σ Q` from the old cell `s`.
  obtain ⟨t₀, ht₀⟩ : ∃ t, (I.tower 2).toCellScheme.gradedIndex t = ((univ : Finset (Fin 5)), 2) :=
    I.exists_gradedIndex_eq_univ_tower 1
  have ht₀m : t₀ ∈ (I.tower 2).toCellScheme.below ((univ : Finset (Fin 5)), 2) := by
    rw [CellScheme.mem_below, ht₀]
  obtain ⟨u, hu, hle⟩ := havQ (I.towerEmbed 2 s) t₀ ht₀m
    (by rw [show (I.tower 2).toCellScheme.scope t₀ = univ from congrArg Prod.fst ht₀]
        exact subset_univ _)
    (by rw [I.grade_towerEmbed, hgs]; exact (congrArg Prod.snd ht₀).symm)
  rw [ht₀] at hu
  have huY : u ∈ (I.tower 2).toCellScheme.below ((univ : Finset (Fin 5)), 2) := by
    rw [CellScheme.mem_below, hu]
  have hQu : Q d₂ ≤ σ Q u := by rw [hlit] at hle; exact hQs.trans hle
  -- The old cells `d₁`, `d₂` lie below `u`.
  have hmem (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d = 1) :
      I.towerEmbed 2 d ∈ (I.tower 2).toCellScheme.below
        ((I.tower 2).toCellScheme.gradedIndex u) := by
    rw [hu]; exact I.towerEmbed_mem_below (by omega)
  have hG (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d = 1) :
      (I.tower 2).toCellScheme.grade (I.towerEmbed 2 d) = 1 := by
    rw [I.grade_towerEmbed, hd]
  have hgu : (I.tower 2).toCellScheme.grade u = 2 := congrArg Prod.snd hu
  -- Locality for `σ Q` at `u`: the row of `u` reads `d₁` strictly below `d₂`.
  have hsep :
      (I.tower 2).rows.row u ⟨_, hmem d₁ hg₁⟩ < (I.tower 2).rows.row u ⟨_, hmem d₂ hg₂⟩ := by
    by_contra hns
    have h := (hlocQ u huY).le_of_le (d := ⟨_, hmem d₂ hg₂⟩) (d' := ⟨_, hmem d₁ hg₁⟩)
      (not_lt.mp hns) (by simp only [hG d₁ hg₁, hG d₂ hg₂, le_rfl])
    -- The targets at the old cells `d₂` and `d₁`.
    change min (σ Q (I.towerEmbed 2 d₂)) (σ Q u) ≤ min (σ Q (I.towerEmbed 2 d₁)) (σ Q u) at h
    rw [hlit, hlit, hQ₁, min_eq_left (hQ₂.le.trans hQu), min_eq_left hQu] at h
    exact absurd (h.trans_lt hQ₂) (lt_irrefl _)
  -- Capped agreement at `e` puts `σ P u` strictly above `e`.
  have hPu : e < σ P u := by
    have h := hcap P hP Q hQ hPQ u
    rw [min_eq_right (hQ₂.le.trans hQu)] at h
    have hle' : e ≤ σ P u := min_eq_right_iff.mp h
    refine lt_of_le_of_ne hle' fun heq ↦ hev ?_
    have hv := hvisP u huY
    rw [hgu] at hv
    rwa [← heq] at hv
  -- The collision at `u`.
  have hor (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d = 1) :
      IsSelfVisible 1 ((I.tower 2).rows.row u ⟨_, hmem d hd⟩) := by
    have h := (I.isConsistent_tower 2).isOrderly u ⟨_, hmem d hd⟩
    rwa [hG d hd] at h
  have htg (d : Fin I.amalgam.card) (hd : P d = e) : min (σ P (I.towerEmbed 2 d)) (σ P u) = e := by
    rw [hlit, hd]; exact min_eq_left hPu.le
  have heq := eq_of_transformsTo_collision (hlocP u huY) (d₁ := ⟨_, hmem d₁ hg₁⟩)
    (d₂ := ⟨_, hmem d₂ hg₂⟩) (z := ⟨u, (I.tower 2).toCellScheme.mem_below_gradedIndex u⟩)
    (hG d₁ hg₁) (hG d₂ hg₂) hgu (hor d₁ hg₁) (hor d₂ hg₂) (htg d₁ hP₁) (htg d₂ hP₂) hev
    (show e < min (σ P u) (σ P u) by rw [min_self]; exact hPu)
  exact absurd heq hsep.ne

/-! ### The seeds of `TL` and `T5`
-/

section Seeds

open TwoFaceLiftExistsCounterexample (TL)
open CaseSplitCounterexample (T5 tripleLabelling tripleKind)
open ProfileCatalogue (tripleProfile tripleProfile_apply exists_test_cells)

/-- The label `1`, at the grade `1`. -/
private noncomputable abbrev one : Label.{u} := gridPoint 1 0

/-- The label `2`, at the grade `2`. -/
private noncomputable abbrev two : Label.{u} := gridPoint 2 0

private theorem one_lt_two : one.{u} < two := gridPoint_lt_gridPoint_iff_lex.mpr (by omega)

private theorem lt_three {x : Label.{u}} (hx : x = ⊥ ∨ x = one ∨ x = two) : x < gridPoint 3 0 := by
  rcases hx with rfl | rfl | rfl
  · exact bot_lt_iff_ne_bot.mpr (gridPoint_ne_bot 3 0)
  · exact gridPoint_lt_gridPoint_iff_lex.mpr (by omega)
  · exact gridPoint_lt_gridPoint_iff_lex.mpr (by omega)

/-- The label `1` is not self-visible at `2`. -/
private theorem not_isSelfVisible_two_one : ¬ IsSelfVisible 2 one.{u} := fun h ↦
  absurd (gridPoint_zero_le h (gridPoint_ne_bot 1 0))
    (not_le.mpr (gridPoint_lt_gridPoint_iff_lex.mpr (by omega)))

/-- The value of a profile of five parameters through the kind of its graded index. -/
private theorem tripleLabelling_eq (AC FC AD FD G : Label.{u}) (X : Finset (Fin 5) × ℕ) :
    tripleLabelling AC FC AD FD G X = ![⊥, AC, FC, AD, FD, G] (tripleKind X) := rfl

/-- A profile of five parameters with values among `⊥`, `1`, `2` takes its values there. -/
private theorem tripleProfile_cases {AC FC AD FD : Label.{u}}
    (hAC : AC = one ∨ AC = two) (hFC : FC = one ∨ FC = two) (hAD : AD = one ∨ AD = two)
    (hFD : FD = one ∨ FD = two) (d : Fin I.amalgam.card) :
    tripleProfile I AC FC AD FD ⊥ d = ⊥ ∨ tripleProfile I AC FC AD FD ⊥ d = one ∨
      tripleProfile I AC FC AD FD ⊥ d = two := by
  rw [tripleProfile_apply, tripleLabelling_eq]
  generalize tripleKind (I.amalgam.toCellScheme.gradedIndex d) = c
  fin_cases c <;> simp_all

variable (hIL : I.left = TL α) (hIR : I.right = T5 α)
include hIL hIR

/-- **The profiles `(A_C, F_C, A_D, F_D, ⊥)` with values `1` or `2` are in the catalogue at the
grade `3`**: they are lawful below both coatoms (`TwoFaceLiftExistsCounterexample`,
`isLawfulBelow_tripleLabelling`), and all their values lie below `3`, where the orbit code agrees
with them (`Label.min_orbitCode_gridPoint_zero`). -/
theorem tripleProfile_mem_rankCat {AC FC AD FD : Label.{u}}
    (hAC : AC = gridPoint 1 0 ∨ AC = gridPoint 2 0) (hFC : FC = gridPoint 2 0)
    (hAD : AD = gridPoint 1 0 ∨ AD = gridPoint 2 0) (hFD : FD = gridPoint 2 0) :
    tripleProfile I AC FC AD FD ⊥ ∈ rankCat I 3 := by
  subst hFC hFD
  have hv1 {A : Label.{u}} (hA : A = one ∨ A = two) : IsSelfVisible 1 A := by
    rcases hA with rfl | rfl
    exacts [isSelfVisible_gridPoint 1 0, (isSelfVisible_gridPoint 2 0).mono (by omega)]
  obtain ⟨hC, hD⟩ := TwoFaceLiftExistsCounterexample.isLawfulBelow_tripleLabelling hIL hIR
    (hv1 hAC) (isSelfVisible_gridPoint 2 0) (hv1 hAD) (isSelfVisible_gridPoint 2 0)
    (isSelfVisible_bot 3) bot_le (fun h ↦ absurd h (not_lt.mpr bot_le)) bot_le bot_le
  refine mem_rankCat.mpr ⟨⟨hC, hD⟩, funext fun d ↦ ?_⟩
  have hlt := lt_three (tripleProfile_cases (I := I) hAC (.inr rfl) hAD (.inr rfl) d)
  exact eq_of_min_eq_of_lt (min_orbitCode_gridPoint_zero d).symm hlt

/-- **(iv) fails at the cap `1`**, for every seed of the coatom types `TL` and `T5` and every
section operator lawful and literal at the profiles of the catalogue: the profiles
`P₁ = (1, 2, 1, 2, ⊥)` and `Q₁ = (1, 2, 2, 2, ⊥)` agree capped at `1`, and they collide at the cell
at `(univ, 2)` that serves `Q₁` from `({0, 1, 2, 3}, 2)` (`not_isCapAgreeingAt_of_collision`).  The
cap `1` is short at `3` and not self-visible at `3`; the caps the one-grade lift uses are
self-visible at `3`. -/
theorem not_isCapAgreeingAt_one {σ : SectionOp I} (hlaw : σ.IsLawful) (hlit : σ.IsLiteral) :
    ¬ σ.IsCapAgreeingAt (gridPoint 1 0) := by
  obtain ⟨d₁, sC, -, d₂, hd₁, hsC, -, hd₂⟩ := exists_test_cells hIL hIR
  have hk₁ : tripleKind (I.amalgam.toCellScheme.gradedIndex d₁) = 1 := by rw [hd₁]; decide
  have hk₂ : tripleKind (I.amalgam.toCellScheme.gradedIndex d₂) = 3 := by rw [hd₂]; decide
  have hks : tripleKind (I.amalgam.toCellScheme.gradedIndex sC) = 2 := by rw [hsC]; decide
  refine not_isCapAgreeingAt_of_collision hlaw hlit
    (tripleProfile_mem_rankCat hIL hIR (.inl rfl) rfl (.inl rfl) rfl)
    (tripleProfile_mem_rankCat hIL hIR (.inl rfl) rfl (.inr rfl) rfl)
    not_isSelfVisible_two_one (fun d ↦ ?_) (congrArg Prod.snd hd₁) (congrArg Prod.snd hd₂)
    (congrArg Prod.snd hsC) (s := sC) ?_ ?_ ?_ ?_ ?_
  · rw [tripleProfile_apply, tripleProfile_apply, tripleLabelling_eq, tripleLabelling_eq]
    generalize tripleKind (I.amalgam.toCellScheme.gradedIndex d) = c
    fin_cases c <;> simp [min_eq_right one_lt_two.le]
  · rw [tripleProfile_apply, tripleLabelling_eq, hk₁]; rfl
  · rw [tripleProfile_apply, tripleLabelling_eq, hk₂]; rfl
  · rw [tripleProfile_apply, tripleLabelling_eq, hk₁]; rfl
  · rw [tripleProfile_apply, tripleLabelling_eq, hk₂]; exact one_lt_two
  · rw [tripleProfile_apply, tripleProfile_apply, tripleLabelling_eq, tripleLabelling_eq, hk₂,
      hks]
    exact le_rfl

omit hIL hIR in
/-- The cap `1` is short at `3`. -/
theorem isShort_three_one : Label.IsShort 3 (gridPoint.{u} 1 0) := by
  have h1 := isShort_gridPoint.{u} 1 0
  rw [gridPoint, isShort_coe] at h1 ⊢
  exact h1.trans (by exact_mod_cast (by omega : 1 ≤ 3))

/-- **(iv) at every cap short at `3` fails**, for every seed of the coatom types `TL` and `T5` and
every section operator lawful and literal at the profiles of the catalogue: the cap `1` is short at
`3` (`not_isCapAgreeingAt_one`). -/
theorem not_forall_isCapAgreeingAt_of_isShort {σ : SectionOp I} (hlaw : σ.IsLawful)
    (hlit : σ.IsLiteral) : ¬ ∀ h, Label.IsShort 3 h → σ.IsCapAgreeingAt h := fun hall ↦
  not_isCapAgreeingAt_one hIL hIR hlaw hlit (hall _ isShort_three_one)

end Seeds

/-- The cap `1` is not self-visible at `3`. -/
theorem not_isSelfVisible_three_one : ¬ IsSelfVisible 3 (gridPoint.{u} 1 0) := fun h ↦
  absurd (gridPoint_zero_le h (gridPoint_ne_bot 1 0))
    (not_le.mpr (gridPoint_lt_gridPoint_iff_lex.mpr (by omega)))

/-- **(iv) fails at the cap `1` for `seedL`** (`not_isCapAgreeingAt_one`). -/
theorem not_isCapAgreeingAt_one_seedL {σ : SectionOp (TwoFaceLiftExistsCounterexample.seedL α)}
    (hlaw : σ.IsLawful) (hlit : σ.IsLiteral) : ¬ σ.IsCapAgreeingAt (gridPoint 1 0) :=
  not_isCapAgreeingAt_one rfl rfl hlaw hlit

end VaughtConjecture.SectionInterface

end

-- VaughtConjecture.Extension.TowerProfileScheme
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.SectionInterface

/-!
# A layer of rank-normalized profiles over the tower at the grade two

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`; here
the tower `T 2` with a layer of profiles at the grade `3`, and its capped lifts at the grade `3`;
the first instance of the levels of `VaughtConjecture.Extension.ProfileTower`, kept as a test).

Let `I` be a seed on five points.  The **profile layer over the tower** (`TowerProfile.scheme I`)
is `T 2 = I.tower 2` followed by one cell of full scope and grade `3` for each profile of the
rank-normalized catalogue `RankProfile.rankCat I 3` (`Scheme.appendFullCells`).  The row of the
cell of a profile `P` is its **field labelling** (`TowerProfile.fieldLab`): the tower section
`SectionInterface.towerSectionOp I P` at the cells of `T 2` (so `P` at the old cells), and at the
cell of a profile `P'` the agreement height of `P` and `P'` in `Label.grid 3 (2 N + 2)`.

* **The field labelling of a profile of the catalogue is lawful below `(univ, 3)`**
  (`TowerProfile.isLawfulBelow_fieldLab`): below `(univ, 2)` by the lawfulness of the section,
  below the coatoms at the grade `3` by the lawfulness of the profile, and at a cell of the layer
  by the capped agreement of the sections at the agreement heights in `Label.grid 3`
  (`SectionInterface.towerSectionOp_isCapAgreeingAt`) and the ultrametric inequality.  The
  scheme is consistent, coded and well formed (`TowerProfile.isConsistent_scheme`,
  `TowerProfile.isCoded_scheme`, `TowerProfile.isWellFormed_scheme`); the rows of the cells at
  `(univ, 3)` are short at `3` and never the formal top (`TowerProfile.row_natAdd_props`).
* **Extension from the boundary** (`TowerProfile.exists_extension`,
  `TowerProfile.exists_extension_bot`).  At a cap `h` self-visible and short at `3`, a labelling
  `w` lawful below both coatoms at the grade `3` and agreeing with a profile `P` capped at `h` at
  the old cells extends by the field labelling of the orbit code `Q` of its old labels, read by
  their orbit decoder at `h`.  The decoder reads the values of the section of `Q` literally below
  `h` because they are readable for `Q` (`Label.min_orbitDecoder_eq_of_isReadableAt`,
  `Seed.isReadable_towerSection`); the capped agreement with `P` is that of the sections.  The
  extension depends on the prescription and the cap, as the extension from the boundary allows;
  the rows depend on the profiles only.
* **The lifts** (every seed on five points; compiled in this repository (theorem named)): at the
  grades `j' ≤ 2` from either coatom (`TowerProfile.cappedLift_le_two`), the invariant of the
  tower at the grade `2` from `2FL(1)`, through the source prefix `T 2`
  (`TowerProfile.cappedLift_scheme_iff`); and **at the grade `3` from either coatom**
  (`TowerProfile.cappedLift_three`), by the one-grade lift
  `CellScheme.Rows.cappedLift_of_boundaries_short` with the lift at the grade `2` above, the
  boundary lifts of the amalgam (`TowerProfile.cappedLift_old`) and the serving cells at
  `(univ, 3)`.  The grade-`2` lift is a lift below `(univ, 2)`, where the scheme is `T 2`; the
  compatibility of the profiles with the lower layers enters only through the section operator.
* **`seedL`** (`TowerProfile.cappedLift_three_seedL`): the scheme lifts at the grade `3` from both
  coatoms, while the tower's own layer at the grade `3` does not.

The scheme has no cell at `(univ, 4)`; the canonical field layer at the grade `4` over it, and
the completion below the full grade, are in the module
`VaughtConjecture.Extension.TowerProfileCompletion`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.TowerProfile

open Finset Label CellScheme
open ProfileCatalogue (Profile)
open RankProfile (rankCat mem_rankCat gridBound mem_codeGrid_of_mem_rankCat)
open SectionInterface (towerSectionOp towerSectionOp_isLawful towerSectionOp_isCapAgreeingAt
  towerSectionOp_isLiteral)

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-- The number of cells of the layer: the size of the catalogue. -/
noncomputable abbrev mult : ℕ := (rankCat I 3).card

/-- The profile of the cell `i` of the layer. -/
noncomputable def entry (i : Fin (mult I)) : Profile I := ((rankCat I 3).equivFin.symm i).1

/-- The grid of the agreement heights of the layer. -/
noncomputable abbrev cutGrid : Finset Label.{u} := grid 3 (gridBound I)

/-- The **field labelling** of a profile `R`: its tower section at the cells of `T 2`, and at the
cell of a profile `P'` of the layer the agreement height of `R` and `P'`. -/
noncomputable def fieldLab (R : Profile I) : Fin ((I.tower 2).card + mult I) → Label.{u} :=
  Fin.append (towerSectionOp I R) fun j ↦ agreementHeight (cutGrid I) R (entry I j)

/-- **The profile layer over `T 2`**: `T 2` followed by one cell at `(univ, 3)` per profile of the
catalogue, whose row is the field labelling of its profile. -/
noncomputable abbrev scheme : Scheme.{u} 5 :=
  (I.tower 2).appendFullCells 3 (mult I) (fun i ↦ fieldLab I (entry I i))
    (I.not_univ_succ_le_tower 2)

variable {I}

/-- The profile of a cell of the layer is in the catalogue. -/
theorem entry_mem (i : Fin (mult I)) : entry I i ∈ rankCat I 3 :=
  ((rankCat I 3).equivFin.symm i).2

/-- Every profile of the catalogue is the profile of a cell of the layer. -/
theorem exists_entry_eq {R : Profile I} (hR : R ∈ rankCat I 3) : ∃ i, entry I i = R :=
  ⟨(rankCat I 3).equivFin ⟨R, hR⟩, by simp [entry]⟩

/-- The field labelling at a cell of `T 2`. -/
@[simp] theorem fieldLab_castAdd (R : Profile I) (e : Fin (I.tower 2).card) :
    fieldLab I R (Fin.castAdd _ e) = towerSectionOp I R e :=
  Fin.append_left _ _ e

/-- The field labelling at a cell of the layer. -/
@[simp] theorem fieldLab_natAdd (R : Profile I) (j : Fin (mult I)) :
    fieldLab I R (Fin.natAdd _ j) = agreementHeight (cutGrid I) R (entry I j) :=
  Fin.append_right _ _ j

/-- The values of the field labelling of a profile of the catalogue lie in the code grid
`codeGrid 3 (2 N + 2)`. -/
theorem fieldLab_mem_codeGrid {R : Profile I} (hR : R ∈ rankCat I 3)
    (z : Fin ((I.tower 2).card + mult I)) : fieldLab I R z ∈ codeGrid 3 (gridBound I) := by
  induction z using Fin.addCases with
  | left e =>
    rw [fieldLab_castAdd]
    exact Seed.towerSection_mem_codeGrid 2 (by omega) (fun d ↦ mem_codeGrid_of_mem_rankCat hR d) e
  | right j =>
    rw [fieldLab_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid 3 _) _ _).1

/-- The values of the field labelling lie at most at the ceiling `ω * (2 N + 2) + 3`. -/
theorem fieldLab_le_ceiling {R : Profile I} (hR : R ∈ rankCat I 3)
    (z : Fin ((I.tower 2).card + mult I)) : fieldLab I R z ≤ gridPoint 3 (gridBound I) :=
  le_gridPoint_of_mem_codeGrid (fieldLab_mem_codeGrid hR z)

/-- A profile has the ceiling as agreement height with itself. -/
theorem agreementHeight_self_ceiling (R : Profile I) :
    agreementHeight (cutGrid I) R R = gridPoint 3 (gridBound I) :=
  agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) R

/-- The cells of `T 2` lie above no pair `(univ, 3)`. -/
private theorem not_univ_three_le (e : Fin (I.tower 2).card) :
    ¬ ((univ : Finset (Fin 5)), 3) ≤ (I.tower 2).toCellScheme.gradedIndex e :=
  I.not_univ_succ_le_tower 2 e

/-- **Lawfulness below a pair not above `(univ, 3)`** is lawfulness in `T 2`. -/
theorem isLawfulBelow_scheme_iff {X : Finset (Fin 5) × ℕ} (hX : ¬ ((univ : Finset (Fin 5)), 3) ≤ X)
    {v : Fin ((I.tower 2).card + mult I) → Label.{u}} :
    (scheme I).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      (I.tower 2).rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  Scheme.isLawfulBelow_appendFullCells_iff hX

/-- A cell of `T 2` below `(univ, 3)` lies below `(univ, 2)`, or is an old cell below a coatom at
the grade `3`. -/
private theorem mem_below_cases {e : Fin (I.tower 2).card}
    (he : (I.tower 2).toCellScheme.grade e ≤ 3) :
    e ∈ (I.tower 2).toCellScheme.below ((univ : Finset (Fin 5)), 2) ∨
      e ∈ (I.tower 2).toCellScheme.below (OrderedLayer.coatomC, 3) ∨
      e ∈ (I.tower 2).toCellScheme.below (OrderedLayer.coatomD, 3) := by
  by_cases he2 : (I.tower 2).toCellScheme.grade e ≤ 2
  · exact .inl ⟨subset_univ _, he2⟩
  obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 2 e ((I.tower_grade_le_or 2 e).resolve_left he2)
  have hd : I.amalgam.toCellScheme.grade d ≤ 3 := (I.grade_towerEmbed 2 d).symm.trans_le he
  rcases I.scope_subset_or (x := Fin.last 4) (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp)
    (by decide) d with h | h
  · exact .inr (.inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))
  · exact .inr (.inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))

/-- **The field labelling of a profile of the catalogue is lawful below `(univ, 3)`.** -/
theorem isLawfulBelow_fieldLab {R : Profile I} (hR : R ∈ rankCat I 3) :
    (scheme I).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) fun z ↦ fieldLab I R z := by
  classical
  obtain ⟨⟨hC, hD⟩, -⟩ := mem_rankCat.mp hR
  -- The three pairs below which the cells of `T 2` lie.
  have h2 : (scheme I).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 2) fun z ↦ fieldLab I R z := by
    refine (isLawfulBelow_scheme_iff (by rintro ⟨-, h⟩; omega)).mpr ?_
    simpa only [fieldLab_castAdd] using towerSectionOp_isLawful R hR
  have hcoat (X : Finset (Fin 5)) (hX : X ≠ univ)
      (hRX : I.amalgam.rows.IsLawfulBelow (X, 3) fun d ↦ R d) :
      (scheme I).rows.IsLawfulBelow (X, 3) fun z ↦ fieldLab I R z := by
    refine (isLawfulBelow_scheme_iff fun h ↦ hX (univ_subset_iff.mp h.1)).mpr ?_
    simp only [fieldLab_castAdd]
    rw [I.isLawfulBelow_tower_iff hX]
    exact (Rows.isLawfulBelow_congr (w' := fun d ↦ towerSectionOp I R (I.towerEmbed 2 d))
      fun d _ ↦ (towerSectionOp_isLiteral R d).symm).mp hRX
  have h3C := hcoat _ (by decide) hC
  have h3D := hcoat _ (by decide) hD
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp h2
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp h3C
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp h3D
  -- An old cell below `(univ, 3)` lies below one of the three pairs.
  have hcases {e : Fin (I.tower 2).card}
      (he : Fin.castAdd (mult I) e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
      Fin.castAdd (mult I) e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 2) ∨
        Fin.castAdd (mult I) e ∈ (scheme I).toCellScheme.below (OrderedLayer.coatomC, 3) ∨
        Fin.castAdd (mult I) e ∈ (scheme I).toCellScheme.below (OrderedLayer.coatomD, 3) := by
    have hg : (I.tower 2).toCellScheme.grade e ≤ 3 :=
      (Scheme.appendFullCellsScheme_grade_castAdd (I.tower 2) 3 _ e).symm.trans_le he.2
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact mem_below_cases hg
  obtain ⟨i₀, hi₀⟩ := exists_entry_eq hR
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [ho2 _ h, hoC _ h, hoD _ h]
    | right j =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, fieldLab_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 3 _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      rcases hcases hs with h | h | h
      exacts [hl2 _ h, hlC _ h, hlD _ h]
    | right j =>
      -- At a cell of the layer: the identity capped at the agreement height.
      set κ := agreementHeight (cutGrid I) R (entry I j) with hκ
      have hκm : κ ∈ cutGrid I := (agreementHeight_spec (bot_mem_grid 3 _) _ _).1
      have hκv : IsSelfVisible 3 κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor 3 κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (scheme I).toCellScheme.grade t ≤ 3 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd (I.tower 2) 3 _ j))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id,
        fieldLab_natAdd]
      obtain ⟨t, -⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [fieldLab_castAdd, fieldLab_castAdd]
        exact towerSectionOp_isCapAgreeingAt hκv (isShort_of_mem_grid hκm) R hR (entry I j)
          (entry_mem j) (agreementHeight_spec (bot_mem_grid 3 _) R (entry I j)).2 e
      | right j' =>
        rw [fieldLab_natAdd, fieldLab_natAdd]
        exact agreementHeight_tri (bot_mem_grid 3 _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [ha2 s _ h hst hg, haC s _ h hst hg, haD s _ h hst hg]
    | right j =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [fieldLab_natAdd, hi₀, agreementHeight_self_ceiling]
      exact fieldLab_le_ceiling hR s

/-! ### The cells at `(univ, 3)` and their rows -/

/-- A cell of the scheme of graded index `(univ, 3)` is a cell of the layer. -/
theorem exists_natAdd_eq {u : Fin (scheme I).card}
    (hu : (scheme I).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), 3)) :
    ∃ i, Fin.natAdd _ i = u := by
  by_cases hlt : (u : ℕ) < (I.tower 2).card
  · refine absurd ?_ (not_univ_three_le ⟨u, hlt⟩)
    rw [← Scheme.appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < (I.tower 2).card + mult I := u.2
    exact ⟨⟨u - (I.tower 2).card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The row of the cell `i` of the layer, read below `(univ, 3)`, is the field labelling of its
profile. -/
theorem rowBelow_natAdd (i : Fin (mult I))
    (hu : (scheme I).toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 5)), 3))
    (d : (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
    (scheme I).rows.rowBelow _ hu d = fieldLab I (entry I i) d :=
  Scheme.appendFullCells_row_natAdd i _

/-- **The rows of the cells at `(univ, 3)` are consistent, short at `3`, and never the formal
top.** -/
theorem row_natAdd_props (i : Fin (mult I))
    (hu : (scheme I).toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 5)), 3)) :
    (scheme I).rows.IsLawfulBelow ((scheme I).toCellScheme.gradedIndex (Fin.natAdd _ i))
        ((scheme I).rows.row (Fin.natAdd _ i)) ∧
      (∀ d, IsShort 3 ((scheme I).rows.rowBelow _ hu d)) ∧
      ∀ d, (scheme I).rows.rowBelow _ hu d ≠ ⊤ := by
  refine ⟨?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · have h : (scheme I).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3)
        ((scheme I).rows.rowBelow _ hu) := by
      convert isLawfulBelow_fieldLab (entry_mem (I := I) i) using 1
      funext d
      exact rowBelow_natAdd i hu d
    exact RankProfile.isLawfulBelow_row_of_rowBelow hu h
  · rw [rowBelow_natAdd]; exact isShort_of_mem_codeGrid (fieldLab_mem_codeGrid (entry_mem i) _)
  · rw [rowBelow_natAdd]; exact ne_top_of_mem_codeGrid (fieldLab_mem_codeGrid (entry_mem i) _)

/-! ### Extension from the boundary -/

/-- The old labels of a labelling of the scheme: its values at the old cells up to the grade `3`,
and those of a profile above. -/
private noncomputable def oldLabels (w : Fin (scheme I).card → Label.{u}) (P : Profile I) :
    Profile I := fun d ↦
  if I.amalgam.toCellScheme.grade d ≤ 3 then w (Fin.castAdd _ (I.towerEmbed 2 d)) else P d

private theorem oldLabels_of_le {w : Fin (scheme I).card → Label.{u}} {P : Profile I}
    {d : Fin I.amalgam.card} (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
    oldLabels w P d = w (Fin.castAdd _ (I.towerEmbed 2 d)) := by
  unfold oldLabels; exact ite_eq_left hd

/-- A labelling lawful below a coatom at the grade `3` in the scheme has old labels lawful below
it in the amalgam. -/
private theorem isLawfulBelow_oldLabels {X : Finset (Fin 5)} (hX : X ≠ univ)
    {w : Fin (scheme I).card → Label.{u}} (P : Profile I)
    (hw : (scheme I).rows.IsLawfulBelow (X, 3) fun z ↦ w z) :
    I.amalgam.rows.IsLawfulBelow (X, 3) fun d ↦ oldLabels w P d := by
  have h1 := (isLawfulBelow_scheme_iff fun h ↦ hX (univ_subset_iff.mp h.1)).mp hw
  have h2 := (I.isLawfulBelow_tower_iff (X := (X, 3)) hX
    (g := fun e ↦ w (Fin.castAdd (mult I) e))).mp h1
  exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (X, 3))
    fun d hd ↦ (oldLabels_of_le hd.2).symm).mp h2

/-- A cell of scope other than the ground set below `(univ, 3)` is an old cell of the amalgam of
grade at most `3`. -/
private theorem exists_old {z : Fin (scheme I).card}
    (hz : z ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3))
    (hne : (scheme I).toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ 3 ∧ z = Fin.castAdd _ (I.towerEmbed 2 d) := by
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hne
  | left e =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hne
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 2 e hne
    refine ⟨d, ?_, rfl⟩
    have := hz.2
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, I.gradedIndex_towerEmbed] at this
    exact this

/-- The field labelling of a profile at an old cell is the profile. -/
theorem fieldLab_old (R : Profile I) (d : Fin I.amalgam.card) :
    fieldLab I R (Fin.castAdd _ (I.towerEmbed 2 d)) = R d := by
  rw [fieldLab_castAdd]; exact towerSectionOp_isLiteral R d

/-- **Extension from the boundary along the field labelling of a profile, at a positive cap.**
Let `P` be a profile of the catalogue, `h` a cap self-visible and short at `3` other than `⊥`, and
`w` a labelling of the scheme lawful below the two coatoms at the grade `3` that agrees with `P`
capped at `h` at the old cells of grade at most `3`.  Then some labelling lawful below `(univ, 3)`
equals `w` at the cells of scope other than the ground set and agrees with the field labelling of
`P` capped at `h` at every cell below `(univ, 3)`.  It is the field labelling of the orbit code
`Q` of the old labels of `w`, read by their orbit decoder at `h`: lawful by transport, literal at
the old cells (`Label.orbitDecoder_orbitCode`), and capped at `h` at the other cells because their
values are readable for `Q` (`Label.min_orbitDecoder_eq_of_isReadableAt`,
`Seed.isReadable_towerSection`) and agree with those of `P` capped at `h` (capped agreement of the
sections, relative room of the orbit code). -/
theorem exists_extension {P : Profile I} (hP : P ∈ rankCat I 3) {h : Label.{u}}
    (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : h ≠ ⊥)
    {w : Fin (scheme I).card → Label.{u}}
    (hwC : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomC, 3) fun z ↦ w z)
    (hwD : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomD, 3) fun z ↦ w z)
    (hwP : ∀ d : Fin I.amalgam.card, I.amalgam.toCellScheme.grade d ≤ 3 →
      min (w (Fin.castAdd _ (I.towerEmbed 2 d))) h = min (P d) h) :
    ∃ r : (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (scheme I).rows.IsLawfulBelow (univ, 3) r ∧
      (∀ z, (scheme I).toCellScheme.scope z.1 ≠ univ → r z = w z) ∧
      ∀ z, min (r z) h = min (fieldLab I P z) h := by
  classical
  set W := oldLabels w P with hW
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P d) h := by
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ 3
    · rw [hW, oldLabels_of_le hd]; exact hwP d hd
    · rw [hW, oldLabels, ite_eq_right hd]
  set Q : Profile I := orbitCode 3 W with hQ
  have hPo := (mem_rankCat.mp hP).2
  have hQP (d : Fin I.amalgam.card) : min (Q d) h = min (P d) h :=
    min_orbitCode_eq hh hs hPo hWP d
  have hQW (d : Fin I.amalgam.card) : min (Q d) h = min (W d) h := (hQP d).trans (hWP d).symm
  have hQ3 : Q ∈ rankCat I 3 := mem_rankCat.mpr
    ⟨⟨(isLawfulBelow_oldLabels (by decide) P hwC).orbitCode fun d ↦ d.2.2,
      (isLawfulBelow_oldLabels (by decide) P hwD).orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hQB (d : Fin I.amalgam.card) : Q d ∈ codeGrid 3 (gridBound I) :=
    mem_codeGrid_of_mem_rankCat hQ3 d
  -- The capped agreement of the decoded field labelling of `Q` with that of `P`.
  have hag (z : (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3)) :
      min (orbitDecoder 3 W h (fieldLab I Q z)) h = min (fieldLab I P z) h := by
    obtain ⟨z, -⟩ := z
    induction z using Fin.addCases with
    | left e =>
      rw [min_orbitDecoder_eq_of_isReadableAt hh hQW (by
          rw [fieldLab_castAdd]
          exact Seed.isReadable_towerSection (B := gridBound I) orbitCode_orbitCode hQB 2 le_rfl e),
        fieldLab_castAdd, fieldLab_castAdd]
      exact towerSectionOp_isCapAgreeingAt hh hs Q hQ3 P hP hQP e
    | right j =>
      rw [fieldLab_natAdd, fieldLab_natAdd,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid 3 _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs
        (fun d ↦ ⟨hQB d, mem_codeGrid_of_mem_rankCat hP d⟩) hQP _
  refine ⟨fun z ↦ orbitDecoder 3 W h (fieldLab I Q z),
    (isLawfulBelow_fieldLab hQ3).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder hh hb) (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun z hz ↦ ?_,
    hag⟩
  obtain ⟨d, hd, hdz⟩ := exists_old z.2 hz
  -- The decoded field labelling at the old cell `z`.
  change orbitDecoder 3 W h (fieldLab I Q z.1) = w z.1
  rw [hdz, fieldLab_old, orbitDecoder_orbitCode hQW d, hW, oldLabels_of_le hd]

/-- **Extension from the boundary at the cap `⊥`**: every labelling lawful below the two coatoms
at the grade `3` extends, unchanged at the cells of scope other than the ground set, to a labelling
lawful below `(univ, 3)`: the field labelling of the orbit code of its old labels (bottom above
the grade `3`), read by their orbit decoder at the least grid point `3`. -/
theorem exists_extension_bot {w : Fin (scheme I).card → Label.{u}}
    (hwC : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomC, 3) fun z ↦ w z)
    (hwD : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomD, 3) fun z ↦ w z) :
    ∃ r : (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3) → Label.{u},
      (scheme I).rows.IsLawfulBelow (univ, 3) r ∧
      ∀ z, (scheme I).toCellScheme.scope z.1 ≠ univ → r z = w z := by
  set W := oldLabels w (fun _ ↦ ⊥) with hW
  set Q : Profile I := orbitCode 3 W with hQ
  have hQ3 : Q ∈ rankCat I 3 := mem_rankCat.mpr ⟨⟨(isLawfulBelow_oldLabels (by decide) _
    hwC).orbitCode fun d ↦ d.2.2, (isLawfulBelow_oldLabels (by decide) _ hwD).orbitCode
    fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hQW (d : Fin I.amalgam.card) : min (Q d) (gridPoint 3 0) = min (W d) (gridPoint 3 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder 3 W (gridPoint 3 0) (fieldLab I Q z),
    (isLawfulBelow_fieldLab hQ3).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint 3 0) (gridPoint_ne_bot 3 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot 3 0)), fun z hz ↦ ?_⟩
  obtain ⟨d, hd, hdz⟩ := exists_old z.2 hz
  -- The decoded field labelling at the old cell `z`.
  change orbitDecoder 3 W (gridPoint 3 0) (fieldLab I Q z.1) = w z.1
  rw [hdz, fieldLab_old, orbitDecoder_orbitCode hQW d, hW, oldLabels_of_le hd]

/-! ### The serving rows extend from the boundary -/

open RankProfile (IsCoatomPair)

/-- The two coatoms, in either order, as `C` and `D`. -/
theorem lawful_of_isCoatomPair {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    {w : Fin (scheme I).card → Label.{u}}
    (hwU : (scheme I).rows.IsLawfulBelow U fun z ↦ w z)
    (hwV : (scheme I).rows.IsLawfulBelow V fun z ↦ w z) :
    (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomC, 3) (fun z ↦ w z) ∧
      (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomD, 3) fun z ↦ w z := by
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hwU, hwV⟩, ⟨hwV, hwU⟩]

/-- An old cell of grade at most `3` lies below one of the coatoms of a pair. -/
theorem mem_of_isCoatomPair {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
    Fin.castAdd (mult I) (I.towerEmbed 2 d) ∈ (scheme I).toCellScheme.below U ∨
      Fin.castAdd (mult I) (I.towerEmbed 2 d) ∈ (scheme I).toCellScheme.below V := by
  have h : Fin.castAdd (mult I) (I.towerEmbed 2 d) ∈
        (scheme I).toCellScheme.below (OrderedLayer.coatomC, 3) ∨
      Fin.castAdd (mult I) (I.towerEmbed 2 d) ∈
        (scheme I).toCellScheme.below (OrderedLayer.coatomD, 3) := by
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    rcases I.scope_subset_or (x := Fin.last 4) (y := Fin.castSucc (Fin.last 3)) (by simp)
      (by simp) (by decide) d with h | h
    · exact .inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
    · exact .inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h.symm]

/-- The cells on the boundary of a pair have scope other than the ground set. -/
theorem scope_ne_of_isCoatomPair {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    {z : Fin (scheme I).card}
    (hz : z ∈ (scheme I).toCellScheme.below U ∨ z ∈ (scheme I).toCellScheme.below V) :
    (scheme I).toCellScheme.scope z ≠ univ := by
  intro h
  have hsub : ∀ X : Finset (Fin 5) × ℕ, z ∈ (scheme I).toCellScheme.below X →
      (univ : Finset (Fin 5)) ⊆ X.1 := fun X hX ↦ h ▸ hX.1
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with hz | hz <;>
    exact absurd (hsub _ hz) (by decide)

/-- **Extension from the boundary along a serving row at `(univ, 3)`**, at every cap self-visible
and short at `3` other than `⊥` (`exists_extension`), for either order of the coatoms. -/
theorem extendsFromBoundary_row {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V)
    (i : Fin (mult I))
    (hu : (scheme I).toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 5)), 3))
    {h : Label.{u}} (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) (hb : ⊥ < h) :
    (scheme I).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) h
      ((scheme I).rows.rowBelow _ hu) := by
  intro w hwU hwV hwS
  obtain ⟨hwC, hwD⟩ := lawful_of_isCoatomPair hUV hwU hwV
  have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 3) :
      min (w (Fin.castAdd _ (I.towerEmbed 2 d))) h = min (entry I i d) h := by
    have hm : Fin.castAdd (mult I) (I.towerEmbed 2 d) ∈
        (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3) := by
      rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
        I.gradedIndex_towerEmbed]
      exact ⟨subset_univ _, hd⟩
    have h1 := hwS ⟨_, hm⟩ (mem_of_isCoatomPair hUV d hd)
    rwa [rowBelow_natAdd, fieldLab_old] at h1
  obtain ⟨r, hr, hrw, hrc⟩ := exists_extension (entry_mem i) hh hs hb.ne' hwC hwD hwP
  refine ⟨r, hr, fun d hd ↦ hrw d (scope_ne_of_isCoatomPair hUV hd), fun d ↦ ?_⟩
  rw [rowBelow_natAdd]
  exact hrc d

/-- **Extension from the boundary at the cap `⊥`**, for either order of the coatoms. -/
theorem extendsFromBoundary_bot {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V) :
    (scheme I).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) ⊥ fun _ ↦ ⊥ := by
  intro w hwU hwV _
  obtain ⟨hwC, hwD⟩ := lawful_of_isCoatomPair hUV hwU hwV
  obtain ⟨r, hr, hrw⟩ := exists_extension_bot hwC hwD
  exact ⟨r, hr, fun d hd ↦ hrw d (scope_ne_of_isCoatomPair hUV hd), fun _ ↦ by simp⟩

/-! ### The lifts -/

/-- **`T 2` is a source prefix of the scheme** at every pair not above `(univ, 3)`. -/
theorem isSourcePrefix_scheme {Y : Finset (Fin 5) × ℕ}
    (hY : ¬ ((univ : Finset (Fin 5)), 3) ≤ Y) :
    (I.tower 2).toCellScheme.IsSourcePrefix (scheme I).toCellScheme (Fin.castAdd _) Y :=
  ⟨Scheme.isLowerEmbedding_castAdd (S := I.tower 2) 3 (mult I) _ _,
    Scheme.appendFullCellsScheme_scope_castAdd (I.tower 2) 3 (mult I),
    fun d hd ↦ ⟨⟨d, Scheme.lt_card_of_mem_below hY hd⟩, rfl⟩⟩

/-- **Lifts below a pair not above `(univ, 3)`** are those of `T 2`. -/
theorem cappedLift_scheme_iff {X Y : Finset (Fin 5) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin 5)), 3) ≤ Y) :
    (scheme I).rows.CappedLift hXY ↔ (I.tower 2).rows.CappedLift hXY := by
  have h := isSourcePrefix_scheme (I := I) hY
  rw [← h.cappedLift_iff hXY le_rfl]
  exact Iff.of_eq (congrArg (fun R : (I.tower 2).toCellScheme.Rows ↦ R.CappedLift hXY)
    Scheme.comap_rows_castAdd)

/-- **The lifts at the grades `j' ≤ 2`**, from either coatom into `(univ, j')`: the invariant of
the tower at the grade `2`, from `2FL(1)` (`Seed.twoFaceLift_one`, `Seed.towerInvariant_succ`),
for every seed on five points.  No profile enters: no cell of the layer lies below `(univ, 2)`. -/
theorem cappedLift_le_two {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) {j' : ℕ}
    (hj' : j' ≤ 2) :
    (scheme I).rows.CappedLift (X := (univ.erase x, j')) (Y := ((univ : Finset (Fin 5)), j'))
      ⟨erase_subset _ _, le_rfl⟩ :=
  (cappedLift_scheme_iff _ (by rintro ⟨-, h⟩; omega)).mpr
    (I.towerInvariant_succ (j := 1) (by omega) I.towerInvariant_one I.twoFaceLift_one x hx j'
      hj')

/-- **The lift at the grade `2`**, from either coatom into `(univ, 2)`: the invariant of the tower
at the grade `2`, from `2FL(1)` (`Seed.twoFaceLift_one`, `Seed.towerInvariant_succ`), for every
seed on five points.  No profile enters: no cell of the layer lies below `(univ, 2)`. -/
theorem cappedLift_two {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
    (scheme I).rows.CappedLift (X := (univ.erase x, 2)) (Y := ((univ : Finset (Fin 5)), 2))
      ⟨erase_subset _ _, le_rfl⟩ :=
  (cappedLift_scheme_iff _ (by rintro ⟨-, h⟩; omega)).mpr
    (I.towerInvariant_succ (j := 1) (by omega) I.towerInvariant_one I.twoFaceLift_one x hx 2
      le_rfl)

/-- The lifts of the amalgam between graded faces off the ground set are lifts of the scheme. -/
theorem cappedLift_old {X Y : Finset (Fin 5) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (hY1 : Y.1 ≠ univ) (hXY : X ≤ Y) : (scheme I).rows.CappedLift hXY :=
  (cappedLift_scheme_iff hXY fun h ↦ hY1 (univ_subset_iff.mp h.1)).mpr
    ((I.cappedLift_tower_iff hXY hY1).mpr (I.isBountiful hX hY hXY))

/-- **The capped lift at the grade `3`, from either coatom, for every seed on five points**: the
one-grade lift `CellScheme.Rows.cappedLift_of_boundaries_short`, with the lift at the grade `2`
from `2FL(1)` (`cappedLift_two`), the boundary lifts of the amalgam (`cappedLift_old`), the
extension from the boundary at `⊥` (`extendsFromBoundary_bot`), and the serving cells at
`(univ, 3)` (`row_natAdd_props`, `extendsFromBoundary_row`). -/
theorem cappedLift_three {U V : Finset (Fin 5) × ℕ} (hUV : IsCoatomPair U V) :
    (scheme I).rows.CappedLift (X := U) (Y := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, by rcases hUV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact le_rfl⟩ := by
  classical
  have hO : ((OrderedLayer.coatomC ∩ OrderedLayer.coatomD : Finset (Fin 5)), 3) ∈
      I.amalgam.toCellScheme.gradedFaces := ⟨I.inter_coatoms_mem_faces, by omega, by decide⟩
  have hCf : ((OrderedLayer.coatomC : Finset (Fin 5)), 3) ∈ I.amalgam.toCellScheme.gradedFaces :=
    ⟨OrderedLayer.coatomC_mem_faces I, by omega, by decide⟩
  have hDf : ((OrderedLayer.coatomD : Finset (Fin 5)), 3) ∈ I.amalgam.toCellScheme.gradedFaces :=
    ⟨OrderedLayer.coatomD_mem_faces I, by omega, by decide⟩
  -- A cell at `(univ, 3)`: the profile constantly `⊥`.
  obtain ⟨i₀, -⟩ := exists_entry_eq (RankProfile.bot_mem_rankCat (I := I) 3)
  have hY : ∃ t, (scheme I).toCellScheme.gradedIndex t = ((univ : Finset (Fin 5)), 3) :=
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
  have hrow : ∀ u (hu : (scheme I).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), 3)),
      (scheme I).rows.IsLawfulBelow ((scheme I).toCellScheme.gradedIndex u)
        ((scheme I).rows.row u) ∧
      (∀ d, IsShort 3 ((scheme I).rows.rowBelow u hu d)) ∧
      (∀ d, (scheme I).rows.rowBelow u hu d ≠ ⊤) ∧
      ∀ h, IsSelfVisible 3 h → IsShort 3 h → ⊥ < h →
        (scheme I).rows.ExtendsFromBoundary U V ((univ : Finset (Fin 5)), 3) h
          ((scheme I).rows.rowBelow u hu) := by
    intro u hu
    obtain ⟨i, rfl⟩ := exists_natAdd_eq hu
    obtain ⟨h1, h2, h3⟩ := row_natAdd_props i hu
    exact ⟨h1, h2, h3, fun h hh hs hb ↦ extendsFromBoundary_row hUV i hu hh hs hb⟩
  rcases hUV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq_tower 2 hCf (by decide)
    exact Rows.cappedLift_of_boundaries_short (j := 2) (U₀ := (OrderedLayer.coatomC, 3))
      (V₀ := (OrderedLayer.coatomD, 3)) (O₀ := (OrderedLayer.coatomC ∩ OrderedLayer.coatomD, 3))
      (U := (OrderedLayer.coatomC, 3)) (V := (OrderedLayer.coatomD, 3))
      (O := (OrderedLayer.coatomC ∩ OrderedLayer.coatomD, 3)) (subset_univ _)
      ⟨Fin.castAdd _ c, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ c).trans hc⟩
      (cappedLift_two (by simp)) le_rfl ⟨inter_subset_left, le_rfl⟩
      ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩) (Rows.cappedLift_refl _)
      (cappedLift_old hO hDf (by decide) _) (extendsFromBoundary_bot (.inl ⟨rfl, rfl⟩)) le_rfl
      ⟨inter_subset_left, le_rfl⟩ ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_old hO hDf (by decide) _) hY hrow
  · obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq_tower 2 hDf (by decide)
    exact Rows.cappedLift_of_boundaries_short (j := 2) (U₀ := (OrderedLayer.coatomD, 3))
      (V₀ := (OrderedLayer.coatomC, 3)) (O₀ := (OrderedLayer.coatomC ∩ OrderedLayer.coatomD, 3))
      (U := (OrderedLayer.coatomD, 3)) (V := (OrderedLayer.coatomC, 3))
      (O := (OrderedLayer.coatomC ∩ OrderedLayer.coatomD, 3)) (subset_univ _)
      ⟨Fin.castAdd _ c, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ c).trans hc⟩
      (cappedLift_two (by simp)) le_rfl ⟨inter_subset_right, le_rfl⟩
      ⟨inter_subset_left, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      (fun d h1 h2 ↦ ⟨subset_inter h2.1 h1.1, h1.2⟩) (Rows.cappedLift_refl _)
      (cappedLift_old hO hCf (by decide) _) (extendsFromBoundary_bot (.inr ⟨rfl, rfl⟩)) le_rfl
      ⟨inter_subset_right, le_rfl⟩ ⟨inter_subset_left, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
      ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h2.1 h1.1, h1.2⟩)
      (Rows.cappedLift_refl _) (cappedLift_old hO hCf (by decide) _) hY hrow

/-! ### Consistency and coding -/

/-- **The scheme is consistent**: the old rows are those of `T 2`, consistent, and the rows of
the layer are lawful below `(univ, 3)` (`row_natAdd_props`). -/
theorem isConsistent_scheme : (scheme I).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    exact (row_natAdd_props i (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)).1
  | left s =>
    have hφ := Scheme.isLowerEmbedding_castAdd (S := I.tower 2) 3 (mult I)
      (fun i ↦ fieldLab I (entry I i)) (I.not_univ_succ_le_tower 2)
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [Scheme.comap_rows_castAdd]
    convert (I.isConsistent_tower 2) s using 1
    funext t
    exact congrArg (fun R : (I.tower 2).toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd

/-- **The scheme is coded**: `T 2` is, and the rows of the layer take values in the code grid. -/
theorem isCoded_scheme : (scheme I).IsCoded :=
  Scheme.isCoded_appendFullCells (I.isCoded_tower 2) fun i d ↦
    lt_omega0_sq_of_mem_codeGrid (fieldLab_mem_codeGrid (entry_mem i) d)

/-- **The scheme is well formed**: `T 2` is, and `(univ, 3)` is a graded face. -/
theorem isWellFormed_scheme : (scheme I).IsWellFormed :=
  Scheme.isWellFormed_appendFullCells (I.isWellFormed_tower 2 (by omega)) (by omega) (by omega)

/-! ### `seedL` -/

/-- **The test at `seedL`**: the profile layer over `T 2` lifts capped at the grade `3` from both
coatoms (`cappedLift_three`), while the tower's own layer at the grade `3` does not
(`TwoFaceLiftExistsCounterexample.not_towerInvariant_three_seedL`): the lift is not that of the
refuted step of the tower. -/
theorem cappedLift_three_seedL (α : Ordinal.{u}) :
    (∀ U V (hUV : IsCoatomPair U V),
      (scheme (TwoFaceLiftExistsCounterexample.seedL α)).rows.CappedLift (X := U)
        (Y := ((univ : Finset (Fin 5)), 3))
        ⟨subset_univ _, by rcases hUV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact le_rfl⟩) ∧
      ¬ (TwoFaceLiftExistsCounterexample.seedL α).TowerInvariant 3 :=
  ⟨fun _ _ hUV ↦ cappedLift_three hUV,
    TwoFaceLiftExistsCounterexample.not_towerInvariant_three_seedL α⟩

end VaughtConjecture.TowerProfile

/-! ### The `⊥` profile -/

namespace VaughtConjecture.TowerProfile

open Finset Label CellScheme
open ProfileCatalogue (Profile)
open RankProfile (rankCat mem_rankCat)

variable {α : Ordinal.{u}} {I : Seed.{u} α 3}

/-- **The constant `⊥` profile is in the rank-normalized catalogue**: lawful below both coatoms,
in the code grid, and fixed by the orbit code. -/
theorem bot_mem_rankCat : (fun _ ↦ ⊥ : Profile I) ∈ rankCat I 3 := by
  simp only [rankCat, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun _ ↦ Finset.mem_insert_self _ _, ⟨Rows.isLawfulBelow_const_bot _,
    Rows.isLawfulBelow_const_bot _⟩, funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl⟩

end VaughtConjecture.TowerProfile

end

-- VaughtConjecture.Extension.TowerProfileCompletion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TowerProfileScheme
-- import VaughtConjecture.Extension.TwoFaceLift

/-!
# The completion below the full grade at `m = 3`, for every seed

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`; the
first instance of the construction of `VaughtConjecture.Extension.ProfileTower`, kept as a test).

Let `I` be any seed on five points.  **The completion** (`TowerProfile.completion I`) is the scheme
`TowerProfile.top I`: the tower `T 2` (grades `1`, `2`), the layer of rank-normalized profiles at
the grade `3` whose rows read `T 2` through the tower section (`TowerProfile.scheme`,
`SectionInterface.towerSectionOp`), and the canonical field layer at the grade `4` over it
(`Scheme.fieldLayer`), with the glued labelling extended (`TowerProfile.exists_isLawful_top`).
Every field of `CompletionBelowFullGrade` is proved; compiled in this repository (theorem named):

* the old cells (`TowerProfile.embed4`): a lower embedding keeping scopes and rows, every cell of
  proper scope old, the faces those of the amalgam (`TowerProfile.isLowerEmbedding_embed4`,
  `TowerProfile.comap_rows_embed4`, `TowerProfile.mem_range_embed4`, `TowerProfile.faces_top`);
* **legality below the full grade** (`TowerProfile.isLegalBelowFullGrade_top`): well formed, coded
  and consistent (from `T 2` and the profile layer), complete below the grade `5`
  (`TowerProfile.exists_gradedIndex_eq_top`), and bountiful (`TowerProfile.isBountiful_top`,
  `CellScheme.Rows.isBountiful_of_coatoms`): off the full face the lifts are those of the
  amalgam; from either coatom into the full face, at the grades `j ≤ 2` the invariant of the tower
  from `2FL(1)`, at the grade `3` the lift of the profile layer through the section interface
  (`TowerProfile.cappedLift_three`), and at the grade `4` the one-grade lift with the boundary
  triples of the top step of the tower (`TowerProfile.cappedLift_top_four`): the extension at `⊥`
  (`TowerProfile.extendsFromBoundary_bot_top`) and, at the caps short at `4`, the extension that
  lifts within the other coatom from the grade `3`, the common face carrying no cell of the grade
  `4` (`TowerProfile.extendsFromBoundary_top`, `TowerProfile.exists_isLawfulBelow_four`,
  `Seed.exists_lift_union_of_le`, `Scheme.extendsFromBoundary_fieldLayer_of_fill`).  No bottom apex
  is assumed: the top layer is the canonical field layer, as in the step of the tower to the top
  grade;
* the lawful labelling extending the glued one (`TowerProfile.exists_isLawful_top`): the
  extension at `⊥` from the two coatoms at the grade `4`, every cell lying below `(univ, 4)`.

So **every seed on five points has a completion below the full grade**
(`TowerProfile.nonempty_completionBelowFullGrade`), with no hypothesis on the seed or the stage;
`seedL` among them (`TowerProfile.nonempty_completionBelowFullGrade_seedL`).  With the completion of
the tower at the arities `m ≤ 2`, **the coatom extension property with apex holds at the arities
`m ≤ 3`** at every stage that is zero or a limit (`StageType.hasApexCoatomExtensions_of_le_three`,
via `CompletionBelowFullGrade.exists_coatomExtension`: legal, literal faces along both coatoms, an
apex).  This module is the first instance of the construction, at `m = 3`, kept as a test: the
completion at every arity, `m = 3` included, is
`ProfileTower.nonempty_completionBelowFullGrade_of_three_le`
(`VaughtConjecture.Extension.ProfileTowerCompletion`), and `StageType.hasApexCoatomExtensions` does
not import this module; both use the generic `Scheme.extendsFromBoundary_fieldLayer_of_fill`
(`VaughtConjecture.Extension.FieldLayer`).

The construction is not presented as an `OrderedLayer.multiLayerScheme` with a
`Seed.MultiLayerStep`: the scheme is built as a sequence of `Scheme.appendFullCells` layers and
given directly the structure `CompletionBelowFullGrade`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace TowerProfile

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-! ### The old cells of the profile layer -/

/-- The old cells of the profile layer over `T 2`: the cells of the amalgam, along the tower and
`Fin.castAdd`. -/
noncomputable def embed3 : Fin I.amalgam.card ↪o Fin (scheme I).card :=
  (I.towerEmbed 2).trans (Fin.castAddOrderEmb (mult I))

variable {I}

@[simp] theorem embed3_apply (d : Fin I.amalgam.card) :
    embed3 I d = Fin.castAdd (mult I) (I.towerEmbed 2 d) := rfl

/-- The old cells form a lower embedding of the amalgam. -/
theorem isLowerEmbedding_embed3 :
    I.amalgam.toCellScheme.IsLowerEmbedding (scheme I).toCellScheme (embed3 I) :=
  (Scheme.isLowerEmbedding_castAdd (S := I.tower 2) 3 (mult I) _ _).comp
    (I.isLowerEmbedding_tower 2)

/-- The rows pull back to those of the amalgam. -/
theorem comap_rows_embed3 :
    (scheme I).rows.comap isLowerEmbedding_embed3 = I.amalgam.rows := by
  have h := Rows.comap_comap (scheme I).rows
    (Scheme.isLowerEmbedding_castAdd (S := I.tower 2) 3 (mult I) _ _)
    (I.isLowerEmbedding_tower 2)
  rw [Scheme.comap_rows_castAdd, I.comap_rows_tower 2] at h
  exact h.symm

/-- The old cells keep their scopes. -/
@[simp] theorem scope_embed3 (d : Fin I.amalgam.card) :
    (scheme I).toCellScheme.scope (embed3 I d) = I.amalgam.toCellScheme.scope d :=
  (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans (I.scope_towerEmbed 2 d)

/-- The old cells keep their graded indices. -/
@[simp] theorem gradedIndex_embed3 (d : Fin I.amalgam.card) :
    (scheme I).toCellScheme.gradedIndex (embed3 I d) = I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (I.gradedIndex_towerEmbed 2 d)

/-- Every cell of scope other than the ground set is old. -/
theorem mem_range_embed3 (z : Fin (scheme I).card)
    (hz : (scheme I).toCellScheme.scope z ≠ univ) : z ∈ Set.range (embed3 I) := by
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hz
  | left e =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hz
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 2 e hz
    exact ⟨d, rfl⟩

/-- The faces of the profile layer are those of the amalgam. -/
theorem faces_scheme : (scheme I).toCellScheme.faces = I.amalgam.toCellScheme.faces :=
  I.faces_tower 2

/-- **The amalgam is a source prefix of the profile layer** at the pairs off the ground set. -/
theorem isSourcePrefix_embed3 {Y : Finset (Fin 5) × ℕ} (hY : Y.1 ≠ univ) :
    I.amalgam.toCellScheme.IsSourcePrefix (scheme I).toCellScheme (embed3 I) Y :=
  ⟨isLowerEmbedding_embed3, scope_embed3, fun z hz ↦ mem_range_embed3 z fun he ↦
    hY (univ_subset_iff.mp (he ▸ (hz.1 : (scheme I).toCellScheme.scope z ⊆ Y.1)))⟩

/-- **Lawfulness below a pair off the ground set** is lawfulness in the amalgam. -/
theorem isLawfulBelow_scheme_old_iff {X : Finset (Fin 5) × ℕ} (hX : X.1 ≠ univ)
    {g : Fin (scheme I).card → Label.{u}} :
    (scheme I).rows.IsLawfulBelow X (fun z ↦ g z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ g (embed3 I d)) := by
  have h := isSourcePrefix_embed3 (I := I) hX
  rw [← h.isLawfulBelow_iff le_rfl, comap_rows_embed3]
  rfl

/-- **Lifts below a pair off the ground set** are lifts of the amalgam. -/
theorem cappedLift_scheme_old_iff {X Y : Finset (Fin 5) × ℕ} (hXY : X ≤ Y) (hY : Y.1 ≠ univ) :
    (scheme I).rows.CappedLift hXY ↔ I.amalgam.rows.CappedLift hXY := by
  have h := isSourcePrefix_embed3 (I := I) hY
  rw [← h.cappedLift_iff hXY le_rfl, comap_rows_embed3]

/-- A cell of the profile layer of grade above `3` is old. -/
theorem mem_range_embed3_of_lt {z : Fin (scheme I).card}
    (hz : 3 < (scheme I).toCellScheme.grade z) : z ∈ Set.range (embed3 I) := by
  induction z using Fin.addCases with
  | right j =>
    rw [Scheme.appendFullCellsScheme_grade_natAdd] at hz
    omega
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd] at hz
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 2 e ((I.tower_grade_le_or 2 e).resolve_left
      (by omega))
    exact ⟨d, rfl⟩

/-- The cells of the profile layer lie above no pair `(univ, 4)`. -/
theorem not_univ_four_le (z : Fin (scheme I).card) :
    ¬ ((univ : Finset (Fin 5)), 4) ≤ (scheme I).toCellScheme.gradedIndex z := by
  rintro ⟨hs, hg⟩
  have hg' : 4 ≤ (scheme I).toCellScheme.grade z := hg
  obtain ⟨d, rfl⟩ := mem_range_embed3_of_lt (I := I) (z := z) (by omega)
  rw [gradedIndex_embed3] at hs
  exact I.scope_ne_univ d (univ_subset_iff.mp hs)

/-- **The cover of `(univ, 4)`**: a cell of the profile layer below `(univ, 4)` lies below one of
the coatoms at the grade `4` or below `(univ, 3)`. -/
theorem mem_below_cover {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y)
    (z : Fin (scheme I).card) (hz : z ∈ (scheme I).toCellScheme.below (univ, 4)) :
    z ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
      z ∈ (scheme I).toCellScheme.below (univ, 3) ∨
        z ∈ (scheme I).toCellScheme.below (univ.erase y, 4) := by
  by_cases hz3 : (scheme I).toCellScheme.grade z ≤ 3
  · exact .inr (.inl ⟨subset_univ _, hz3⟩)
  obtain ⟨d, rfl⟩ := mem_range_embed3_of_lt (I := I) (not_le.mp hz3)
  have hd : I.amalgam.toCellScheme.grade d ≤ 4 := by
    have := hz.2
    rwa [gradedIndex_embed3] at this
  rcases I.scope_subset_or hx hy hxy d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, gradedIndex_embed3]; exact ⟨h, hd⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, gradedIndex_embed3]; exact ⟨h, hd⟩

/-! ### The top layer -/

variable (I) in
/-- **The top layer**: the canonical field layer at the grade `4` over the profile layer. -/
noncomputable abbrev top : Scheme.{u} 5 := (scheme I).fieldLayer 4 not_univ_four_le

/-- **The boundary labelling at the grade `4`, completed on the profile layer.**  Let
`C = univ.erase x`, `D = univ.erase y` be the two coatoms, `w` a labelling of the profile layer
lawful below `(C, 4)` and `(univ, 3)`, and `a` a lawful section of it agreeing with `w` capped at
`h` (self-visible at `4`) on the cells below `(C, 4)` or `(univ, 3)`.  Some labelling lawful below
`(univ, 4)` is `w` on those cells and agrees with `a` capped at `h` below `(univ, 4)`: below
`(D, 4)` there are only old cells, where the boundary labelling is lifted within `D` from the grade
`3` (`Seed.exists_lift_union_of_le`: the common face carries no cell of the grade `4`), and the
three pieces are glued (`CellScheme.Rows.IsLawfulBelow.glue₃`, `mem_below_cover`). -/
theorem exists_isLawfulBelow_four {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y)
    {w : Fin (scheme I).card → Label.{u}}
    (hwU : (scheme I).rows.IsLawfulBelow (univ.erase x, 4) fun d ↦ w d)
    (hwV : (scheme I).rows.IsLawfulBelow (univ, 3) fun d ↦ w d)
    {a : Fin (scheme I).card → Label.{u}} (ha : (scheme I).rows.IsLawful a) {h : Label.{u}}
    (hh : IsSelfVisible 4 h)
    (hag : ∀ e, e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
      e ∈ (scheme I).toCellScheme.below (univ, 3) → min (w e) h = min (a e) h) :
    ∃ g : Fin (scheme I).card → Label.{u},
      (scheme I).rows.IsLawfulBelow (univ, 4) (fun d ↦ g d) ∧
      (∀ e, e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
        e ∈ (scheme I).toCellScheme.below (univ, 3) → g e = w e) ∧
      ∀ e ∈ (scheme I).toCellScheme.below (univ, 4), min (g e) h = min (a e) h := by
  classical
  have hDne := Seed.ne_univ_erase y
  have hmemD {d : Fin I.amalgam.card} {X : Finset (Fin 5) × ℕ} :
      embed3 I d ∈ (scheme I).toCellScheme.below X ↔ d ∈ I.amalgam.toCellScheme.below X := by
    rw [CellScheme.mem_below, CellScheme.mem_below, gradedIndex_embed3]
  -- The lift within the other coatom, read on the amalgam.
  obtain ⟨v, hv, hvw, hva⟩ := I.exists_lift_union_of_le hx hy hxy (j := 3) le_rfl hh
    (a := fun d ↦ a (embed3 I d))
    ((isLawfulBelow_scheme_old_iff (g := a) hDne).mp (ha.isLawfulBelow _))
    (w := fun d ↦ w (embed3 I d))
    ((isLawfulBelow_scheme_old_iff (g := w) hDne).mp
      (hwV.mono (X := (univ.erase y, 3)) ⟨subset_univ _, le_rfl⟩))
    fun d hd ↦ hag _ (.inr (hmemD.mpr ⟨hd.1.trans (subset_univ _), hd.2⟩))
  -- The lift, carried to the profile layer.
  have P := isSourcePrefix_embed3 (I := I) (Y := (univ.erase y, 4)) hDne
  obtain ⟨v', hv', hv'v⟩ := P.exists_isLawfulBelow le_rfl (s := v)
    (by rw [comap_rows_embed3]; exact hv)
  have hv't (t : I.amalgam.toCellScheme.below (univ.erase y, 4)) :
      v' ⟨embed3 I t, hmemD.mpr t.2⟩ = v t := hv'v t
  have hold (e : Fin (scheme I).card)
      (he : e ∈ (scheme I).toCellScheme.below (univ.erase y, 4)) :
      ∃ t : I.amalgam.toCellScheme.below (univ.erase y, 4), embed3 I t = e := by
    obtain ⟨t, rfl⟩ := mem_range_embed3 e fun hsc ↦ hDne (univ_subset_iff.mp (hsc.ge.trans he.1))
    exact ⟨⟨t, hmemD.mp he⟩, rfl⟩
  obtain ⟨g, hgb, hgo⟩ : ∃ g : Fin (scheme I).card → Label.{u},
      (∀ e, e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
        e ∈ (scheme I).toCellScheme.below (univ, 3) → g e = w e) ∧
      ∀ e (he : e ∈ (scheme I).toCellScheme.below (univ.erase y, 4)),
        ¬ (e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
          e ∈ (scheme I).toCellScheme.below (univ, 3)) → g e = v' ⟨e, he⟩ :=
    ⟨fun e ↦ if e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
        e ∈ (scheme I).toCellScheme.below (univ, 3) then w e
      else Rows.extendBot (univ.erase y, 4) v' e,
      fun e hb ↦ ite_eq_left hb, fun e he hb ↦ (ite_eq_right hb).trans
        (Rows.extendBot_of_mem v' he)⟩
  have hgD (e : Fin (scheme I).card)
      (he : e ∈ (scheme I).toCellScheme.below (univ.erase y, 4)) : g e = v' ⟨e, he⟩ := by
    by_cases hb : e ∈ (scheme I).toCellScheme.below (univ.erase x, 4) ∨
        e ∈ (scheme I).toCellScheme.below (univ, 3)
    · rw [hgb e hb]
      obtain ⟨t, rfl⟩ := hold e he
      rw [hv't t]
      refine (hvw t ?_).symm
      rcases hb with hb | hb
      · exact .inl ⟨subset_inter (hmemD.mp hb).1 t.2.1, t.2.2⟩
      · exact .inr ⟨t.2.1, (hmemD.mp hb).2⟩
    · exact hgo e he hb
  refine ⟨g, Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, 4)) (V := (univ, 3))
    (W := (univ.erase y, 4)) ?_ ?_ ?_ (mem_below_cover hx hy hxy), hgb, fun e he ↦ ?_⟩
  · convert hwU using 1
    exact funext fun e ↦ hgb e (.inl e.2)
  · convert hwV using 1
    exact funext fun e ↦ hgb e (.inr e.2)
  · convert hv' using 1
    exact funext fun e ↦ hgD e e.2
  · rcases mem_below_cover hx hy hxy e he with hb | hb | hb
    · rw [hgb e (.inl hb)]
      exact hag e (.inl hb)
    · rw [hgb e (.inr hb)]
      exact hag e (.inr hb)
    · rw [hgD e hb]
      obtain ⟨t, rfl⟩ := hold e hb
      rw [hv't t]
      exact hva t

/-- **Extension from the boundary at the grade `4`, at a short positive cap**, along the row of
every cell of the top layer: the boundary labelling is completed on the profile layer
(`exists_isLawfulBelow_four`) and extended through the new cells
(`Scheme.extendsFromBoundary_fieldLayer_of_fill`). -/
theorem extendsFromBoundary_top {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y)
    {u : Fin (top I).card} (hu : (top I).toCellScheme.gradedIndex u = (univ, 4)) {h : Label.{u}}
    (hh : IsSelfVisible 4 h) (hs : IsShort 4 h) (hbot : ⊥ < h) :
    (top I).rows.ExtendsFromBoundary (univ.erase x, 4) (univ, 3) (univ, 4) h
      ((top I).rows.rowBelow u hu) :=
  Scheme.extendsFromBoundary_fieldLayer_of_fill (scheme I) 4
    (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1)) (fun h ↦ absurd h.2 (by simp))
    le_rfl (by simp) hh hs hbot
    (fun _ ha _ hwU hwV hag ↦ exists_isLawfulBelow_four hx hy hxy hwU hwV
      (Scheme.mem_catalogue.mp ha).1 hh hag) hu

/-- **Extension at the cap `⊥` through the top layer** from the two coatoms at the grade `4`: the
restriction to the profile layer is extended below `(univ, 3)` (`exists_extension_bot`), glued
with the old cells of the grade `4`, and extended through the top layer
(`Scheme.exists_isLawfulBelow_fieldLayer`). -/
theorem extendsFromBoundary_bot_top {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y) :
    (top I).rows.ExtendsFromBoundary (univ.erase x, 4) (univ.erase y, 4) (univ, 4) ⊥
      fun _ ↦ ⊥ := by
  classical
  intro w hwx hwy _
  have hU (z : Fin 5) : ¬ ((univ : Finset (Fin 5)), 4) ≤ (univ.erase z, 4) :=
    fun h ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h.1)
  have hw₁ (z : Fin 5)
      (hwz : (top I).rows.IsLawfulBelow (univ.erase z, 4) fun d ↦ w d) :
      (scheme I).rows.IsLawfulBelow (univ.erase z, 4) fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := scheme I) (k := 4)
      (r := fun i ↦ (scheme I).fieldRow 4 ((scheme I).catalogueEntry 4 i))
      (h := not_univ_four_le) (v := w) (hU z)).mp hwz
  have hwC := hw₁ _ hwx
  have hwD := hw₁ _ hwy
  -- The coatoms at `3` in the two orders of `x` and `y`.
  have hcoat3 : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomC, 3)
        (fun e ↦ w (Fin.castAdd _ e)) ∧
      (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomD, 3) fun e ↦ w (Fin.castAdd _ e) := by
    rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwC.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩,
        hwD.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩⟩
    · exact ⟨hwD.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩,
        hwC.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩⟩
  obtain ⟨r₃, hr₃, hr₃w⟩ := exists_extension_bot (w := fun e ↦ w (Fin.castAdd _ e)) hcoat3.1
    hcoat3.2
  obtain ⟨g, hg_def⟩ : ∃ g : Fin (scheme I).card → Label.{u}, g = fun e ↦
      if he : e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3) then r₃ ⟨e, he⟩
      else w (Fin.castAdd _ e) := ⟨_, rfl⟩
  have hgw (e : Fin (scheme I).card) (he : (scheme I).toCellScheme.scope e ≠ univ) :
      g e = w (Fin.castAdd _ e) := by
    rw [hg_def]
    beta_reduce
    by_cases h3 : e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3)
    · rw [dite_eq_left h3]; exact hr₃w ⟨e, h3⟩ he
    · exact dite_eq_right h3
  have hgz (z : Fin 5) (hwz : (scheme I).rows.IsLawfulBelow (univ.erase z, 4)
      fun e ↦ w (Fin.castAdd _ e)) :
      (scheme I).rows.IsLawfulBelow (univ.erase z, 4) fun e ↦ g e :=
    (Rows.isLawfulBelow_congr (R := (scheme I).rows) (X := (univ.erase z, 4)) (w := g)
      (w' := fun e ↦ w (Fin.castAdd ((scheme I).catalogue 4).card e)) fun e he ↦ hgw e fun hs ↦
      Seed.ne_univ_erase z (univ_subset_iff.mp (hs.ge.trans he.1))).mpr hwz
  have hg3 : (scheme I).rows.IsLawfulBelow (univ, 3) fun e ↦ g e := by
    convert hr₃ using 1
    exact funext fun e ↦ by rw [hg_def]; exact dite_eq_left e.2
  have hg : (scheme I).rows.IsLawfulBelow (univ, 4) fun e ↦ g e :=
    Rows.IsLawfulBelow.glue₃ (hgz x hwC) hg3 (hgz y hwD) (mem_below_cover hx hy hxy)
  obtain ⟨r, hr, hrg⟩ := Scheme.exists_isLawfulBelow_fieldLayer (S := scheme I) (k := 4)
    (hS := not_univ_four_le) (p := g) hg
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_castAdd_eq_of_boundary (S := scheme I) (k := 4)
    (hS := not_univ_four_le) (hU x) (hU y) hd
  rw [hrg e he]
  refine hgw e fun hs ↦ hd.elim (fun h ↦ ?_) fun h ↦ ?_
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme (scheme I) 4 _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase x (univ_subset_iff.mp this)
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme (scheme I) 4 _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase y (univ_subset_iff.mp this)

/-! ### The lifts of the top layer -/

/-- The faces of the top layer are those of the amalgam. -/
theorem faces_top : (top I).toCellScheme.faces = I.amalgam.toCellScheme.faces := I.faces_tower 2

/-- The graded faces of the top layer are those of the amalgam. -/
theorem gradedFaces_top :
    (top I).toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
  unfold CellScheme.gradedFaces
  rw [faces_top]

/-- **Lifts below a pair not above `(univ, 4)`** are those of the profile layer. -/
theorem cappedLift_top_iff {X Y : Finset (Fin 5) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin 5)), 4) ≤ Y) :
    (top I).rows.CappedLift hXY ↔ (scheme I).rows.CappedLift hXY := by
  have h := Scheme.isSourcePrefix_fieldLayer (scheme I) 4 not_univ_four_le hY
  rw [← h.cappedLift_iff hXY le_rfl, Scheme.comap_rows_fieldLayer]

/-- **Lifts between graded faces off the ground set** are lifts of the amalgam. -/
theorem cappedLift_top_old {X Y : Finset (Fin 5) × ℕ} (hX : X ∈ (top I).toCellScheme.gradedFaces)
    (hY : Y ∈ (top I).toCellScheme.gradedFaces) (h : X ≤ Y) (hY1 : Y.1 ≠ univ) :
    (top I).rows.CappedLift h :=
  (cappedLift_top_iff h fun h' ↦ hY1 (univ_subset_iff.mp h'.1)).mpr
    ((cappedLift_scheme_old_iff h hY1).mpr
      (I.isBountiful (gradedFaces_top (I := I) ▸ hX) (gradedFaces_top (I := I) ▸ hY) h))

/-- The two points omitted by the coatoms. -/
private theorem mem_pair_cases {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
    x = Fin.last 4 ∨ x = Fin.castSucc (Fin.last 3) := by
  simpa only [mem_insert, mem_singleton] using hx

/-- **The lifts at the grades `j ≤ 3`**, from either coatom into `(univ, j)`
(`cappedLift_le_two`, `cappedLift_three`). -/
theorem cappedLift_top_le_three {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) {j : ℕ} (hj : j ≤ 3) :
    (top I).rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin 5)), j))
      ⟨erase_subset _ _, le_rfl⟩ := by
  refine (cappedLift_top_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr ?_
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · exact cappedLift_le_two hx (by omega)
  rcases mem_pair_cases hx with rfl | rfl
  · exact cappedLift_three (.inl ⟨rfl, rfl⟩)
  · exact cappedLift_three (.inr ⟨rfl, rfl⟩)

/-- The common face of the two coatoms is a face of the amalgam, with three points. -/
private theorem commonFace_props {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y) :
    univ.erase x ∩ univ.erase y ∈ I.amalgam.toCellScheme.faces ∧
      #(univ.erase x ∩ univ.erase y) = 3 := by
  have h := I.commonFace_mem_faces
  rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, by decide⟩
    convert h using 1
    ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]
    exact and_comm
  · refine ⟨?_, by decide⟩
    convert h using 1
    ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]

/-- **The lift at the grade `4`**, from either coatom into `(univ, 4)`, by the one-grade lift
with the boundary triples of the top step of the tower: at `⊥`, the two coatoms and their common
face (`extendsFromBoundary_bot_top`); at the positive caps, `U = (C, 4)`, `V = (univ, 3)`,
`O = (C, 3)`, with the lift at the grade `3` (`cappedLift_top_le_three`) and the extension that
lifts within the other coatom (`extendsFromBoundary_top`). -/
theorem cappedLift_top_four {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
    (top I).rows.CappedLift (X := (univ.erase x, 4)) (Y := ((univ : Finset (Fin 5)), 4))
      ⟨erase_subset _ _, le_rfl⟩ := by
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := commonFace_props (I := I) hx hy hxy
  have hcard (z : Fin 5) : #(univ.erase z) = 4 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  have hlift := cappedLift_top_le_three (I := I) hx le_rfl
  have hwf := (Scheme.isWellFormed_fieldLayer (S := scheme I) (k := 4) (hS := not_univ_four_le)
    isWellFormed_scheme (by omega) (by omega)).isWellFormed
  -- A cell at `(univ, 4)`.
  obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
    (S := scheme I) (k := 4) (p := fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _))
  -- A cell at `(univ.erase x, 4)`.
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq_tower 2 (X := (univ.erase x, 4))
    ⟨I.erase_mem_faces hx, by omega, by rw [hcard]⟩ (Seed.ne_univ_erase x)
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := 3)
    (U₀ := (univ.erase x, 4)) (V₀ := (univ.erase y, 4)) (O₀ := (univ.erase x ∩ univ.erase y, 3))
    (U := (univ.erase x, 4)) (V := (univ, 3)) (O := (univ.erase x, 3))
    (erase_subset _ _) ⟨Fin.castAdd _ (Fin.castAdd _ c), ?_⟩ hlift le_rfl
    ⟨inter_subset_left, by omega⟩ ⟨inter_subset_right, by omega⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨erase_subset _ _, le_rfl⟩ (fun d hdU hdV ↦ ⟨subset_inter hdU.1 hdV.1, ?_⟩)
    (Rows.cappedLift_refl _) ?_ (extendsFromBoundary_bot_top hx hy hxy)
    le_rfl ⟨subset_rfl, by omega⟩ ⟨subset_univ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨subset_rfl, by omega⟩ (fun d hdU hdV ↦ ⟨hdU.1, hdV.2⟩) (Rows.cappedLift_refl _) hlift
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd, hc]
  · -- A cell below both coatoms has grade at most the size of the common face.
    have h1 : (top I).toCellScheme.grade d ≤ #((top I).toCellScheme.scope d) :=
      hwf.grade_le_card d
    have h2 : #((top I).toCellScheme.scope d) ≤ 3 :=
      (card_le_card (subset_inter hdU.1 hdV.1)).trans hOcard.le
    change (top I).toCellScheme.grade d ≤ 3
    omega
  · exact cappedLift_top_old ⟨faces_top (I := I) ▸ hOf, by omega, by rw [hOcard]⟩
      ⟨faces_top (I := I) ▸ I.erase_mem_faces hy, by omega, by rw [hcard]⟩ _
      (Seed.ne_univ_erase y)
  · obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := scheme I) (k := 4)
      (hS := not_univ_four_le) hu
    exact ⟨Scheme.isConsistent_fieldLayer (hS := not_univ_four_le) isConsistent_scheme _,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := not_univ_four_le) i _).1,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := not_univ_four_le) i _).2,
      fun h hh hs hbot ↦ extendsFromBoundary_top hx hy hxy hu hh hs hbot⟩

/-! ### Legality below the full grade -/

/-- **The top layer is bountiful** (`CellScheme.Rows.isBountiful_of_coatoms`): off the full face
the lifts are those of the amalgam (`cappedLift_top_old`), and from each coatom into the full
face at every grade `j ≤ 4` they are `cappedLift_top_le_three` and `cappedLift_top_four`. -/
theorem isBountiful_top : (top I).rows.IsBountiful := by
  have hcard (z : Fin 5) : #(univ.erase z) = 4 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  have hfull {x : Fin 5} (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
      (j : ℕ) (hj : j ≤ #(univ.erase x)) :
      (top I).rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin 5)), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rw [hcard] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact cappedLift_top_le_three hx (by omega)
    · exact cappedLift_top_four hx
  exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 4)
    (b := Fin.castSucc (Fin.last 3)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (faces_top (I := I) ▸ hB) hne)
    (faces_top (I := I) ▸ I.erase_last_mem_faces)
    (faces_top (I := I) ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ cappedLift_top_old hX hY h hYne)
    (hfull (by simp)) (hfull (by simp))

/-- Every cell of the top layer has grade below `5`. -/
theorem grade_top_lt (z : Fin (top I).card) : (top I).toCellScheme.grade z < 5 := by
  induction z using Fin.addCases with
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  | left z =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    induction z using Fin.addCases with
    | right j => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
    | left e =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact I.grade_tower_lt (by omega) e

/-- **Completeness below the full grade**: every graded face of grade below `5` carries a cell —
an old cell off the ground set, and at `(univ, j)` a cell of the tower (`j ≤ 2`), of the profile
layer (`j = 3`) or of the top layer (`j = 4`). -/
theorem exists_gradedIndex_eq_top (X : Finset (Fin 5) × ℕ)
    (hX : X ∈ (top I).toCellScheme.gradedFaces) (hX2 : X.2 < 5) :
    ∃ d, (top I).toCellScheme.gradedIndex d = X := by
  obtain ⟨B, j⟩ := X
  have hgi (e : Fin (I.tower 2).card) :
      (top I).toCellScheme.gradedIndex (Fin.castAdd _ (Fin.castAdd _ e)) =
        (I.tower 2).toCellScheme.gradedIndex e := by
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  by_cases hB : B = univ
  · subst hB
    have hj0 : 0 < j := hX.2.1
    simp only at hX2
    rcases (show j ≤ 2 ∨ j = 3 ∨ j = 4 by omega) with hj | rfl | rfl
    · obtain ⟨t, ht⟩ := I.exists_gradedIndex_eq_univ_tower_of_le hj0 2 hj
      exact ⟨_, (hgi t).trans ht⟩
    · obtain ⟨i₀, -⟩ := exists_entry_eq (RankProfile.bot_mem_rankCat (I := I) 3)
      exact ⟨Fin.castAdd _ (Fin.natAdd _ i₀), by
        rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd]⟩
    · obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq
        (Scheme.orbitCode_splice_bot_mem_catalogue (S := scheme I) (k := 4) (p := fun _ ↦ ⊥)
          (Rows.isLawfulBelow_const_bot _))
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
  · obtain ⟨e, he⟩ := I.exists_gradedIndex_eq_tower 2 (gradedFaces_top (I := I) ▸ hX) hB
    exact ⟨_, (hgi e).trans he⟩

/-- **The top layer is legal below the full grade.** -/
theorem isLegalBelowFullGrade_top : (top I).IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_fieldLayer isWellFormed_scheme (by omega) (by omega)
  isCoded := Scheme.isCoded_fieldLayer isCoded_scheme
  isConsistent := Scheme.isConsistent_fieldLayer isConsistent_scheme
  isBountiful := isBountiful_top
  grade_lt := grade_top_lt
  exists_gradedIndex_eq := exists_gradedIndex_eq_top

/-! ### The completion -/

variable (I) in
/-- The old cells of the top layer. -/
noncomputable def embed4 : Fin I.amalgam.card ↪o Fin (top I).card :=
  (embed3 I).trans (Fin.castAddOrderEmb _)

@[simp] theorem embed4_apply (d : Fin I.amalgam.card) :
    embed4 I d = Fin.castAdd _ (embed3 I d) := rfl

/-- The old cells of the top layer form a lower embedding of the amalgam. -/
theorem isLowerEmbedding_embed4 :
    I.amalgam.toCellScheme.IsLowerEmbedding (top I).toCellScheme (embed4 I) :=
  (Scheme.isLowerEmbedding_fieldLayer (scheme I) 4 not_univ_four_le).comp isLowerEmbedding_embed3

/-- The rows of the top layer pull back to those of the amalgam. -/
theorem comap_rows_embed4 : (top I).rows.comap isLowerEmbedding_embed4 = I.amalgam.rows := by
  have h := Rows.comap_comap (top I).rows
    (Scheme.isLowerEmbedding_fieldLayer (scheme I) 4 not_univ_four_le) isLowerEmbedding_embed3
  rw [Scheme.comap_rows_fieldLayer, comap_rows_embed3] at h
  exact h.symm

/-- The old cells of the top layer keep their graded indices. -/
theorem gradedIndex_embed4 (d : Fin I.amalgam.card) :
    (top I).toCellScheme.gradedIndex (embed4 I d) = I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (gradedIndex_embed3 d)

/-- Every cell of the top layer of scope other than the ground set is old. -/
theorem mem_range_embed4 (z : Fin (top I).card) (hz : (top I).toCellScheme.scope z ≠ univ) :
    z ∈ Set.range (embed4 I) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  | left z =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hz
    obtain ⟨d, rfl⟩ := mem_range_embed3 z hz
    exact ⟨d, rfl⟩

/-- **The glued labelling extends to a lawful section of the top layer**, unchanged at the old
cells: the extension at `⊥` from the two coatoms at the grade `4` (`extendsFromBoundary_bot_top`)
of the glued labelling, every cell lying below `(univ, 4)`. -/
theorem exists_isLawful_top :
    ∃ q : Fin (top I).card → Label.{u}, (top I).rows.IsLawful q ∧
      ∀ d, q (embed4 I d) = I.amalgam.label d := by
  classical
  set w : Fin (top I).card → Label.{u} :=
    Function.extend (embed4 I) I.amalgam.label fun _ ↦ ⊥ with hw
  have hwe (d : Fin I.amalgam.card) : w (embed4 I d) = I.amalgam.label d :=
    (embed4 I).injective.extend_apply _ _ d
  have hlaw (z : Fin 5) (hz : z ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
      (top I).rows.IsLawfulBelow (univ.erase z, 4) fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (S := scheme I) (k := 4)
      (r := fun i ↦ (scheme I).fieldRow 4 ((scheme I).catalogueEntry 4 i))
      (h := not_univ_four_le) (v := w)
      (fun h' ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h'.1))).mpr ?_
    refine (isLawfulBelow_scheme_old_iff (g := fun e ↦ w (Fin.castAdd _ e))
      (Seed.ne_univ_erase z)).mpr ?_
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase z, 4))
      (w := I.amalgam.label) (w' := fun d ↦ w (Fin.castAdd _ (embed3 I d)))
      fun d _ ↦ (hwe d).symm).mp (I.amalgam.isLawful.isLawfulBelow _)
  obtain ⟨r, hr, hrw, -⟩ := extendsFromBoundary_bot_top (I := I) (x := Fin.last 4)
    (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp) (by decide) w
    (hlaw _ (by simp)) (hlaw _ (by simp)) fun _ _ ↦ by simp
  have hall (z : Fin (top I).card) : z ∈ (top I).toCellScheme.below (univ, 4) :=
    ⟨subset_univ _, by have := grade_top_lt z; change (top I).toCellScheme.grade z ≤ 4; omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_⟩
  rw [← hwe d]
  refine hrw ⟨embed4 I d, hall _⟩ ?_
  rcases I.scope_subset_or (x := Fin.last 4) (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp)
    (by decide) d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, gradedIndex_embed4]
    exact ⟨h, by have := (hall (embed4 I d)).2; rwa [gradedIndex_embed4] at this⟩
  · refine .inr ?_
    rw [CellScheme.mem_below, gradedIndex_embed4]
    exact ⟨h, by have := (hall (embed4 I d)).2; rwa [gradedIndex_embed4] at this⟩

variable (I) in
/-- **The completion below the full grade of every seed on five points**: the tower `T 2`, the
layer of rank-normalized profiles at the grade `3` read through the tower section
(`SectionInterface.towerSectionOp`), and the canonical field layer at the grade `4`, with the
glued labelling extended (`exists_isLawful_top`). -/
noncomputable def completion : CompletionBelowFullGrade I where
  scheme := top I
  embed := embed4 I
  isLowerEmbedding := isLowerEmbedding_embed4
  scope_embed d := congrArg Prod.fst (gradedIndex_embed4 d)
  comap_rows := comap_rows_embed4
  mem_range_embed := mem_range_embed4
  faces_eq := faces_top
  isLegalBelowFullGrade := isLegalBelowFullGrade_top
  label := exists_isLawful_top.choose
  isLawful := exists_isLawful_top.choose_spec.1
  label_embed := exists_isLawful_top.choose_spec.2

/-- **Every seed on five points has a completion below the full grade.** -/
theorem nonempty_completionBelowFullGrade : Nonempty (CompletionBelowFullGrade I) :=
  ⟨completion I⟩

/-- **The test at `seedL`**: the asymmetric seed, where the step of the tower fails
(`TwoFaceLiftExistsCounterexample.not_towerInvariant_three_seedL`), has this completion. -/
theorem nonempty_completionBelowFullGrade_seedL (α : Ordinal.{u}) :
    Nonempty (CompletionBelowFullGrade (TwoFaceLiftExistsCounterexample.seedL α)) ∧
      ¬ (TwoFaceLiftExistsCounterexample.seedL α).TowerInvariant 3 :=
  ⟨nonempty_completionBelowFullGrade,
    TwoFaceLiftExistsCounterexample.not_towerInvariant_three_seedL α⟩

end TowerProfile

/-! ### The coatom extension property with apex up to `m = 3` -/

namespace StageType

/-- **The coatom extension property with apex at the arities `m ≤ 3`**, at every stage that is
zero or a limit: any two legal stage types `ta`, `tb` on `m + 1 ≤ 4` points with the same face
along `Fin.castSuccEmb` are the faces, along `Fin.castSuccEmb` and `extendByLast Fin.castSuccEmb`,
of one legal stage type with a cell of full scope and full grade carrying the largest label.  It
is the statement `StageType.HasApexCoatomExtensions α` restricted to `m ≤ 3`: at `m ≤ 2` through
the completion of the tower (`Seed.nonempty_completionBelowFullGrade_of_le_two`), at `m = 3`
through `TowerProfile.completion`, and in both cases
`CompletionBelowFullGrade.exists_coatomExtension`. -/
theorem hasApexCoatomExtensions_of_le_three {α : Ordinal.{u}} (hα : Order.IsSuccPrelimit α)
    (m : ℕ) (hm : m ≤ 3) (ta tb : StageType.{u} α (m + 1)) (p : StageType.{u} α m)
    (hla : ta.IsLegal) (hlb : tb.IsLegal) (hpa : restrictFace Fin.castSuccEmb ta = some p)
    (hpb : restrictFace Fin.castSuccEmb tb = some p) :
    ∃ t : StageType.{u} α (m + 2), t.IsLegal ∧ restrictFace Fin.castSuccEmb t = some ta ∧
      restrictFace (extendByLast Fin.castSuccEmb) t = some tb ∧
      ∃ d, t.toCellScheme.gradedIndex d = (Finset.univ, m + 2) ∧ ∀ e, t.label e ≤ t.label d := by
  rcases Nat.lt_or_eq_of_le hm with hlt | rfl
  · exact ((Seed.ofCoatoms hla hlb hpa hpb).nonempty_completionBelowFullGrade_of_le_two
      (by omega)).some.exists_coatomExtension hα
  · exact (TowerProfile.completion (Seed.ofCoatoms hla hlb hpa hpb)).exists_coatomExtension hα

end StageType

/-! ### The cells of the `⊥` entries -/

namespace TowerProfile

open ProfileCatalogue (Profile)
open RankProfile (rankCat mem_rankCat)

variable {α : Ordinal.{u}} {I : Seed.{u} α 3}

/-- **The profile layer has a cell reading `⊥`**: the cell of the `⊥` profile has graded index
`(univ, 3)` and its row is `⊥` at every cell of the amalgam. -/
theorem exists_scheme_row_eq_bot :
    ∃ u : Fin (scheme I).card,
      (scheme I).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), 3) ∧
      ∀ (d : Fin I.amalgam.card)
        (hd : embed3 I d ∈ (scheme I).toCellScheme.below ((scheme I).toCellScheme.gradedIndex u)),
        (scheme I).rows.row u ⟨_, hd⟩ = ⊥ := by
  obtain ⟨i, hi⟩ := exists_entry_eq (bot_mem_rankCat (I := I))
  refine ⟨Fin.natAdd _ i, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ 3 _ i,
    fun d hd ↦ ?_⟩
  rw [Scheme.appendFullCells_row_natAdd]
  -- the row of the cell of a profile is its field labelling
  change fieldLab I (entry I i) (embed3 I d) = ⊥
  rw [embed3_apply, fieldLab_old, hi]

/-- **The top layer has a cell reading `⊥` at the grade `3` and at the grade `4`**: for `N = 3` or
`N = 4`, some cell of `TowerProfile.top I` at `(univ, N)` reads every old cell of the amalgam as
`⊥` (the cell of the `⊥` entry of the profile layer, kept by the field layer, and the cell of the
`⊥` entry of the field layer). -/
theorem exists_top_row_eq_bot {N : ℕ} (hN : N = 3 ∨ N = 4) :
    ∃ u : Fin (top I).card,
      (top I).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), N) ∧
      ∀ (d : Fin I.amalgam.card)
        (hd : embed4 I d ∈ (top I).toCellScheme.below ((top I).toCellScheme.gradedIndex u)),
        (top I).rows.row u ⟨_, hd⟩ = ⊥ := by
  rcases hN with rfl | rfl
  · obtain ⟨u, hu, hrow⟩ := exists_scheme_row_eq_bot (I := I)
    refine ⟨Fin.castAdd _ u, ?_, fun d hd ↦ ?_⟩
    · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hu]
    · have hd' : embed3 I d ∈ (scheme I).toCellScheme.below
          ((scheme I).toCellScheme.gradedIndex u) := by
        have := hd
        rw [CellScheme.mem_below, embed4_apply, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
        exact this
      rw [← hrow d hd']
      have key := congrArg (fun R : (scheme I).toCellScheme.Rows ↦ R.row u ⟨embed3 I d, hd'⟩)
        (Scheme.comap_rows_fieldLayer (S := scheme I) (k := 4) (hS := not_univ_four_le))
      exact key
  · obtain ⟨u, hu, hrow⟩ := Scheme.exists_fieldLayer_row_eq_bot (scheme I) 4 not_univ_four_le
    exact ⟨u, hu, fun d hd ↦ hrow (embed3 I d) hd⟩

end TowerProfile

end VaughtConjecture

/-! ### An isolated cell carried from the left coatom -/

namespace VaughtConjecture.TowerProfile

open Finset Label

variable {α : Ordinal.{u}} {I : Seed.{u} α 3}

/-- The rows of the profile layer at old cells are those of the amalgam. -/
theorem rowAt_embed3 (a b : Fin I.amalgam.card) :
    (scheme I).rowAt (embed3 I a) (embed3 I b) = I.amalgam.toScheme.rowAt a b := by
  have hmem : embed3 I b ∈ (scheme I).toCellScheme.below
      ((scheme I).toCellScheme.gradedIndex (embed3 I a)) ↔
      b ∈ I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex a) := by
    rw [CellScheme.mem_below, CellScheme.mem_below, gradedIndex_embed3, gradedIndex_embed3]
  by_cases hb : b ∈ I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex a)
  · rw [Scheme.rowAt_of_mem (hmem.mpr hb), Scheme.rowAt_of_mem hb]
    have h := congrArg (fun R : I.amalgam.toCellScheme.Rows ↦ R.row a ⟨b, hb⟩)
      (comap_rows_embed3 (I := I))
    exact h
  · rw [Scheme.rowAt_of_notMem (fun h' ↦ hb (hmem.mp h')), Scheme.rowAt_of_notMem hb]

/-- The first coatom of `Fin 5` is the ground set without the last point. -/
theorem univ_map_left_eq :
    (univ : Finset (Fin 4)).map (Coatom.left 3) = univ.erase (Fin.last 4) := by
  decide

variable (I) in
/-- The cell of the profile layer at a cell of the left coatom type. -/
noncomputable def leftCell (a : Fin I.left.card) : Fin (scheme I).card :=
  embed3 I (StageType.faceCell I.restrictFace_left a)

/-- A cell of the profile layer avoiding the last point is the cell of a cell of the left type. -/
theorem exists_leftCell_eq {y : Fin (scheme I).card}
    (hy : Fin.last 4 ∉ (scheme I).toCellScheme.scope y) : ∃ z, leftCell I z = y := by
  obtain ⟨d, rfl⟩ := mem_range_embed3 y fun h ↦ hy (h ▸ mem_univ _)
  have hd : Fin.last 4 ∉ I.amalgam.toCellScheme.scope d := by
    rwa [scope_embed3] at hy
  obtain ⟨z, rfl⟩ := StageType.exists_faceCell_eq_of_last_notMem I.restrictFace_left hd
  exact ⟨z, rfl⟩

/-- The graded index of the cell of a cell of the left type. -/
theorem gradedIndex_leftCell (z : Fin I.left.card) :
    (scheme I).toCellScheme.gradedIndex (leftCell I z) =
      ((I.left.toCellScheme.scope z).map (Coatom.left 3), I.left.toCellScheme.grade z) := by
  rw [leftCell, gradedIndex_embed3]
  exact Prod.ext (StageType.scope_faceCell _ z) (StageType.grade_faceCell _ z)

/-- The rows of the profile layer at the cells of the left type are those of the left type. -/
theorem rowAt_leftCell (a z : Fin I.left.card) :
    (scheme I).rowAt (leftCell I a) (leftCell I z) = I.left.toScheme.rowAt a z := by
  rw [leftCell, leftCell, rowAt_embed3, StageType.rowAt_faceCell]

/-- The cells of the left type map injectively. -/
theorem leftCell_injective : Function.Injective (leftCell I) := fun _ _ h ↦
  Scheme.faceCell_injective _ ((embed3 I).injective h)

/-- **An isolated cell of the left type is isolated in the profile layer** below the coatom
`(univ.erase (Fin.last 4), 4)`: a cell `a` of the left type of graded index `(univ, 4)`, the only
one there, whose row reads every other cell as `⊥` and itself not as `⊥`. -/
theorem isolated_of_left {a : Fin I.left.card}
    (ha : I.left.toCellScheme.gradedIndex a = (univ, 4))
    (hu : ∀ z, I.left.toCellScheme.gradedIndex z = (univ, 4) → z = a)
    (hrow : ∀ z, z ≠ a → I.left.toScheme.rowAt a z = ⊥) (hrr : I.left.toScheme.rowAt a a ≠ ⊥) :
    (scheme I).toCellScheme.grade (leftCell I a) = 4 ∧
      leftCell I a ∈ (scheme I).toCellScheme.below (univ.erase (Fin.last 4), 4) ∧
      (∀ y ∈ (scheme I).toCellScheme.below (univ.erase (Fin.last 4), 4),
        (scheme I).toCellScheme.gradedIndex (leftCell I a) ≤
          (scheme I).toCellScheme.gradedIndex y → y = leftCell I a) ∧
      (∀ y (hy : y ∈ (scheme I).toCellScheme.below
          ((scheme I).toCellScheme.gradedIndex (leftCell I a))),
        y ≠ leftCell I a → (scheme I).rows.row (leftCell I a) ⟨y, hy⟩ = ⊥) ∧
      (scheme I).rows.row (leftCell I a)
        ⟨leftCell I a, (scheme I).toCellScheme.mem_below_gradedIndex _⟩ ≠ ⊥ := by
  have hsa : I.left.toCellScheme.scope a = univ := congrArg Prod.fst ha
  have hga : I.left.toCellScheme.grade a = 4 := congrArg Prod.snd ha
  have hgi : (scheme I).toCellScheme.gradedIndex (leftCell I a) = (univ.erase (Fin.last 4), 4) := by
    rw [gradedIndex_leftCell, hsa, hga, univ_map_left_eq]
  -- a cell below the coatom avoids the last point, so it is a cell of the left type
  have hleft {y : Fin (scheme I).card}
      (hy : y ∈ (scheme I).toCellScheme.below (univ.erase (Fin.last 4), 4)) :
      ∃ z, leftCell I z = y :=
    exists_leftCell_eq fun h ↦ by simpa using hy.1 h
  refine ⟨congrArg Prod.snd hgi, by rw [CellScheme.mem_below, hgi], fun y hy hle ↦ ?_,
    fun y hy hne ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hleft hy
    have heq : (scheme I).toCellScheme.gradedIndex (leftCell I z) = (univ.erase (Fin.last 4), 4) :=
      le_antisymm hy (hgi ▸ hle)
    rw [gradedIndex_leftCell, ← univ_map_left_eq] at heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    rw [map_inj] at h1
    exact congrArg (leftCell I) (hu z (Prod.ext h1 h2))
  · rw [hgi] at hy
    obtain ⟨z, rfl⟩ := hleft hy
    rw [← Scheme.rowAt_of_mem, rowAt_leftCell]
    exact hrow z fun h ↦ hne (h ▸ rfl)
  · rw [← Scheme.rowAt_of_mem, rowAt_leftCell]
    exact hrr

end VaughtConjecture.TowerProfile

end

-- VaughtConjecture.Extension.MarkedCatalogueCompletion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.MarkedCatalogue
-- import VaughtConjecture.Extension.TowerProfileCompletion

/-!
# The leaf-and-marked completion below the full grade at `m = 3`

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`), with
the top layer replaced by a leaf-and-marked layer (`VaughtConjecture.Extension.MarkedCatalogue`).

Let `I` be any seed on five points.  A **marked specification** (`TowerProfile.MarkedSpec I`) is a
subset `marks` of the canonical catalogue of the profile layer at the grade `4`, a cap `cap` with
values in the field grid that respects capped agreement (`Scheme.CapRespects`), and the marked
closure (`Scheme.MarkedClosed`).  **The marked top** (`TowerProfile.markedTop I D`) is the tower
`T 2`, the profile layer at the grade `3`, and the leaf-and-marked layer at the grade `4`: one leaf
for every catalogue entry and one marked cell for every member of `marks`.  Compiled in this
repository (theorem named):

* **legality below the full grade** (`TowerProfile.isLegalBelowFullGrade_markedTop`): well formed,
  coded and consistent (`Scheme.isConsistent_sheetLayer`), complete below the grade `5` (a leaf at
  `(univ, 4)`), and bountiful (`TowerProfile.isBountiful_markedTop`): the lifts at the grades
  `j ≤ 3` are those of `TowerProfile.top`, and at the grade `4` the one-grade lift with the
  extension at `⊥` through the leaves (`TowerProfile.extendsFromBoundary_bot_markedTop`) and, at the
  short caps, the extension along every leaf and every marked cell
  (`TowerProfile.extendsFromBoundary_markedTop`): the template is a leaf along a leaf or at a cap
  at most the cap, and a marked cell by marked closure above the cap
  (`Scheme.exists_template_markedLayer`);
* **the completion** (`TowerProfile.markedCompletion I D`, a `CompletionBelowFullGrade I`), with
  the glued labelling extended through the leaves (`TowerProfile.exists_isLawful_markedTop`);
* **the reading of the marked cells** (`TowerProfile.markedTop_mark_reads`): every marked cell
  reads the old cells of grade at most `4` by its member of `marks`, so a predicate on that reading
  holds at every marked cell when it holds on `marks`.

The empty specification (no marked cell, cap `⊥`) exists (`TowerProfile.MarkedSpec.empty`).  What
the marked cells must read, which members they need, and which cap, is the business of the
instance: the marked closure is the only condition the lifts add.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace TowerProfile

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-- A **marked specification** over the profile layer of `I` at the grade `4`: the members of the
catalogue that get a marked cell, and the cap of the cross readings of leaves and marked cells. -/
structure MarkedSpec where
  /-- The members of the catalogue that get a marked cell. -/
  marks : Finset (Fin (scheme I).card → Label.{u})
  /-- The cap of the cross readings. -/
  cap : (Fin (scheme I).card → Label.{u}) → Label.{u}
  /-- The marked members lie in the catalogue. -/
  marks_subset : marks ⊆ (scheme I).catalogue 4
  /-- The caps lie in the field grid. -/
  cap_mem : ∀ e, cap e ∈ (scheme I).fieldGrid 4
  /-- The cap respects capped agreement. -/
  capRespects : Scheme.CapRespects (scheme I) 4 cap
  /-- Marked closure. -/
  closed : Scheme.MarkedClosed (scheme I) 4 marks cap

/-- **The empty specification**: no marked cell, cap `⊥`. -/
noncomputable def MarkedSpec.empty : MarkedSpec I where
  marks := ∅
  cap _ := ⊥
  marks_subset := empty_subset _
  cap_mem _ := bot_mem_grid _ _
  capRespects := Scheme.capRespects_const ⊥
  closed _ he := absurd he (notMem_empty _)

variable {I} (D : MarkedSpec I)

variable (I) in
/-- **The marked top**: the leaf-and-marked layer at the grade `4` over the profile layer. -/
noncomputable abbrev markedTop (D : MarkedSpec I) : Scheme.{u} 5 :=
  (scheme I).markedLayer 4 D.marks D.cap not_univ_four_le

/-- The entries of the marked top lie in the catalogue. -/
theorem markedEntry_mem_spec (i : Fin (((scheme I).catalogue 4).card + D.marks.card)) :
    (scheme I).markedEntry 4 D.marks i ∈ (scheme I).catalogue 4 :=
  Scheme.markedEntry_mem D.marks_subset i

/-! ### Extension from the boundary through the marked top -/

/-- **Extension from the boundary at the grade `4`, at a short positive cap**, along the row of
every new cell of the marked top: the boundary labelling is completed on the profile layer
(`exists_isLawfulBelow_four`) and extended through the new cells by a template
(`Scheme.exists_template_markedLayer`). -/
theorem extendsFromBoundary_markedTop {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y)
    {u : Fin (markedTop I D).card} (hu : (markedTop I D).toCellScheme.gradedIndex u = (univ, 4))
    {h : Label.{u}} (hh : IsSelfVisible 4 h) (hs : IsShort 4 h) (hbot : ⊥ < h) :
    (markedTop I D).rows.ExtendsFromBoundary (univ.erase x, 4) (univ, 3) (univ, 4) h
      ((markedTop I D).rows.rowBelow u hu) :=
  Scheme.extendsFromBoundary_sheetLayer_of_fill (hS := not_univ_four_le) (markedEntry_mem_spec D)
    D.cap_mem D.capRespects
    (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1)) (fun h ↦ absurd h.2 (by simp))
    le_rfl (by simp) hh hs hbot hu
    (fun _ ha _ hwU hwV hag ↦ exists_isLawfulBelow_four hx hy hxy hwU hwV
      (Scheme.mem_catalogue.mp ha).1 hh hag)
    fun j _ _ hg hga ↦ Scheme.exists_template_markedLayer D.marks_subset D.closed hh hs hbot j hg
      hga

/-- **Extension at the cap `⊥` through the marked top** from the two coatoms at the grade `4`, as
`extendsFromBoundary_bot_top`, with a leaf as template. -/
theorem extendsFromBoundary_bot_markedTop {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y) :
    (markedTop I D).rows.ExtendsFromBoundary (univ.erase x, 4) (univ.erase y, 4) (univ, 4) ⊥
      fun _ ↦ ⊥ := by
  classical
  intro w hwx hwy _
  have hU (z : Fin 5) : ¬ ((univ : Finset (Fin 5)), 4) ≤ (univ.erase z, 4) :=
    fun h ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h.1)
  have hw₁ (z : Fin 5)
      (hwz : (markedTop I D).rows.IsLawfulBelow (univ.erase z, 4) fun d ↦ w d) :
      (scheme I).rows.IsLawfulBelow (univ.erase z, 4) fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := scheme I) (k := 4)
      (h := not_univ_four_le) (v := w) (hU z)).mp hwz
  have hwC := hw₁ _ hwx
  have hwD := hw₁ _ hwy
  -- The coatoms at `3` in the two orders of `x` and `y`.
  have hcoat3 : (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomC, 3)
        (fun e ↦ w (Fin.castAdd _ e)) ∧
      (scheme I).rows.IsLawfulBelow (OrderedLayer.coatomD, 3) fun e ↦ w (Fin.castAdd _ e) := by
    rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwC.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩,
        hwD.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩⟩
    · exact ⟨hwD.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩,
        hwC.mono (X := (_, 3)) ⟨subset_rfl, by omega⟩⟩
  obtain ⟨r₃, hr₃, hr₃w⟩ := exists_extension_bot (w := fun e ↦ w (Fin.castAdd _ e)) hcoat3.1
    hcoat3.2
  obtain ⟨g, hg_def⟩ : ∃ g : Fin (scheme I).card → Label.{u}, g = fun e ↦
      if he : e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3) then r₃ ⟨e, he⟩
      else w (Fin.castAdd _ e) := ⟨_, rfl⟩
  have hgw (e : Fin (scheme I).card) (he : (scheme I).toCellScheme.scope e ≠ univ) :
      g e = w (Fin.castAdd _ e) := by
    rw [hg_def]
    beta_reduce
    by_cases h3 : e ∈ (scheme I).toCellScheme.below ((univ : Finset (Fin 5)), 3)
    · rw [dite_eq_left h3]; exact hr₃w ⟨e, h3⟩ he
    · exact dite_eq_right h3
  have hgz (z : Fin 5) (hwz : (scheme I).rows.IsLawfulBelow (univ.erase z, 4)
      fun e ↦ w (Fin.castAdd _ e)) :
      (scheme I).rows.IsLawfulBelow (univ.erase z, 4) fun e ↦ g e :=
    (Rows.isLawfulBelow_congr (R := (scheme I).rows) (X := (univ.erase z, 4)) (w := g)
      (w' := fun e ↦ w (Fin.castAdd _ e)) fun e he ↦ hgw e fun hs ↦
      Seed.ne_univ_erase z (univ_subset_iff.mp (hs.ge.trans he.1))).mpr hwz
  have hg3 : (scheme I).rows.IsLawfulBelow (univ, 3) fun e ↦ g e := by
    convert hr₃ using 1
    exact funext fun e ↦ by rw [hg_def]; exact dite_eq_left e.2
  have hg : (scheme I).rows.IsLawfulBelow (univ, 4) fun e ↦ g e :=
    Rows.IsLawfulBelow.glue₃ (hgz x hwC) hg3 (hgz y hwD) (mem_below_cover hx hy hxy)
  obtain ⟨j₀, hj₀, -⟩ := Scheme.exists_leaf_eq (Mk := D.marks)
    (Scheme.orbitCode_splice_bot_mem_catalogue (S := scheme I) (k := 4) hg)
  obtain ⟨r, hr, hrg, -⟩ := Scheme.exists_isLawfulBelow_sheetLayer (hS := not_univ_four_le)
    (σ := Scheme.markedSheet _ _) (markedEntry_mem_spec D) D.cap_mem D.capRespects hj₀
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_castAdd_eq_of_boundary_sheetLayer (S := scheme I) (k := 4)
    (hS := not_univ_four_le) (hU x) (hU y) hd
  rw [hrg e he]
  refine hgw e fun hs ↦ hd.elim (fun h ↦ ?_) fun h ↦ ?_
  · have := h.1
    -- The scope of the old cell `e` in the marked top.
    change (Scheme.appendFullCellsScheme (scheme I) 4 _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase x (univ_subset_iff.mp this)
  · have := h.1
    -- The scope of the old cell `e` in the marked top.
    change (Scheme.appendFullCellsScheme (scheme I) 4 _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase y (univ_subset_iff.mp this)

/-! ### The lifts of the marked top -/

/-- The faces of the marked top are those of the amalgam. -/
theorem faces_markedTop : (markedTop I D).toCellScheme.faces = I.amalgam.toCellScheme.faces :=
  I.faces_tower 2

/-- The graded faces of the marked top are those of the amalgam. -/
theorem gradedFaces_markedTop :
    (markedTop I D).toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
  unfold CellScheme.gradedFaces
  rw [faces_markedTop]

/-- **Lifts below a pair not above `(univ, 4)`** are those of the profile layer. -/
theorem cappedLift_markedTop_iff {X Y : Finset (Fin 5) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin 5)), 4) ≤ Y) :
    (markedTop I D).rows.CappedLift hXY ↔ (scheme I).rows.CappedLift hXY := by
  have h := Scheme.isSourcePrefix_sheetLayer (scheme I) 4 (Scheme.markedEntry (scheme I) 4 D.marks)
    (Scheme.markedSheet _ _) D.cap not_univ_four_le hY
  rw [← h.cappedLift_iff hXY le_rfl, Scheme.comap_rows_castAdd]

/-- **Lifts between graded faces off the ground set** are lifts of the amalgam. -/
theorem cappedLift_markedTop_old {X Y : Finset (Fin 5) × ℕ}
    (hX : X ∈ (markedTop I D).toCellScheme.gradedFaces)
    (hY : Y ∈ (markedTop I D).toCellScheme.gradedFaces) (h : X ≤ Y) (hY1 : Y.1 ≠ univ) :
    (markedTop I D).rows.CappedLift h :=
  (cappedLift_markedTop_iff D h fun h' ↦ hY1 (univ_subset_iff.mp h'.1)).mpr
    ((cappedLift_scheme_old_iff h hY1).mpr
      (I.isBountiful (gradedFaces_markedTop D ▸ hX) (gradedFaces_markedTop D ▸ hY) h))

/-- **The lifts at the grades `j ≤ 3`**, from either coatom into `(univ, j)`: those of the
profile layer (`TowerProfile.cappedLift_top_le_three`). -/
theorem cappedLift_markedTop_le_three {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) {j : ℕ} (hj : j ≤ 3) :
    (markedTop I D).rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin 5)), j))
      ⟨erase_subset _ _, le_rfl⟩ := by
  have hY : ¬ ((univ : Finset (Fin 5)), 4) ≤ ((univ : Finset (Fin 5)), j) :=
    fun h ↦ absurd h.2 (by simp only; omega)
  refine (cappedLift_markedTop_iff D _ hY).mpr ?_
  exact (cappedLift_top_iff (I := I) _ hY).mp (cappedLift_top_le_three hx hj)

/-- The common face of the two coatoms is a face of the amalgam, with three points. -/
private theorem commonFace_props' {x y : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
    (hy : y ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) (hxy : x ≠ y) :
    univ.erase x ∩ univ.erase y ∈ I.amalgam.toCellScheme.faces ∧
      #(univ.erase x ∩ univ.erase y) = 3 := by
  have h := I.commonFace_mem_faces
  rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, by decide⟩
    convert h using 1
    ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]
    exact and_comm
  · refine ⟨?_, by decide⟩
    convert h using 1
    ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]

/-- **The lift at the grade `4`**, from either coatom into `(univ, 4)`, as
`TowerProfile.cappedLift_top_four`, with the extensions through the marked top. -/
theorem cappedLift_markedTop_four {x : Fin 5}
    (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
    (markedTop I D).rows.CappedLift (X := (univ.erase x, 4)) (Y := ((univ : Finset (Fin 5)), 4))
      ⟨erase_subset _ _, le_rfl⟩ := by
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := commonFace_props' (I := I) hx hy hxy
  have hcard (z : Fin 5) : #(univ.erase z) = 4 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  have hlift := cappedLift_markedTop_le_three D hx le_rfl
  have hwf := (Scheme.isWellFormed_sheetLayer (S := scheme I) (k := 4) (hS := not_univ_four_le)
    (ε := Scheme.markedEntry (scheme I) 4 D.marks) (σ := Scheme.markedSheet _ _) (κ := D.cap)
    isWellFormed_scheme (by omega) (by omega)).isWellFormed
  -- A leaf at `(univ, 4)`.
  obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
    (S := scheme I) (k := 4) (p := fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _))
  -- A cell at `(univ.erase x, 4)`.
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq_tower 2 (X := (univ.erase x, 4))
    ⟨I.erase_mem_faces hx, by omega, by rw [hcard]⟩ (Seed.ne_univ_erase x)
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := 3)
    (U₀ := (univ.erase x, 4)) (V₀ := (univ.erase y, 4)) (O₀ := (univ.erase x ∩ univ.erase y, 3))
    (U := (univ.erase x, 4)) (V := (univ, 3)) (O := (univ.erase x, 3))
    (erase_subset _ _) ⟨Fin.castAdd _ (Fin.castAdd _ c), ?_⟩ hlift le_rfl
    ⟨inter_subset_left, by omega⟩ ⟨inter_subset_right, by omega⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨erase_subset _ _, le_rfl⟩ (fun d hdU hdV ↦ ⟨subset_inter hdU.1 hdV.1, ?_⟩)
    (Rows.cappedLift_refl _) ?_ (extendsFromBoundary_bot_markedTop D hx hy hxy)
    le_rfl ⟨subset_rfl, by omega⟩ ⟨subset_univ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨subset_rfl, by omega⟩ (fun d hdU hdV ↦ ⟨hdU.1, hdV.2⟩) (Rows.cappedLift_refl _) hlift
    ⟨Fin.natAdd _ (Fin.castAdd _ i₀), Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _⟩
    fun u hu ↦ ?_
  · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd, hc]
  · -- A cell below both coatoms has grade at most the size of the common face.
    have h1 : (markedTop I D).toCellScheme.grade d ≤ #((markedTop I D).toCellScheme.scope d) :=
      hwf.grade_le_card d
    have h2 : #((markedTop I D).toCellScheme.scope d) ≤ 3 :=
      (card_le_card (subset_inter hdU.1 hdV.1)).trans hOcard.le
    change (markedTop I D).toCellScheme.grade d ≤ 3
    omega
  · exact cappedLift_markedTop_old D ⟨faces_markedTop D ▸ hOf, by omega, by rw [hOcard]⟩
      ⟨faces_markedTop D ▸ I.erase_mem_faces hy, by omega, by rw [hcard]⟩ _
      (Seed.ne_univ_erase y)
  · obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq_sheetLayer (S := scheme I) (k := 4)
      (hS := not_univ_four_le) hu
    exact ⟨Scheme.isConsistent_sheetLayer (hS := not_univ_four_le) isConsistent_scheme
        (markedEntry_mem_spec D) D.cap_mem D.capRespects _,
      fun d ↦ (Scheme.isShort_ne_top_row_sheetLayer (hS := not_univ_four_le)
        (markedEntry_mem_spec D) D.cap_mem i _).1,
      fun d ↦ (Scheme.isShort_ne_top_row_sheetLayer (hS := not_univ_four_le)
        (markedEntry_mem_spec D) D.cap_mem i _).2,
      fun h hh hs hbot ↦ extendsFromBoundary_markedTop D hx hy hxy hu hh hs hbot⟩

/-! ### Legality below the full grade -/

/-- **The marked top is bountiful**, as `TowerProfile.isBountiful_top`. -/
theorem isBountiful_markedTop : (markedTop I D).rows.IsBountiful := by
  have hcard (z : Fin 5) : #(univ.erase z) = 4 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  have hfull {x : Fin 5} (hx : x ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5)))
      (j : ℕ) (hj : j ≤ #(univ.erase x)) :
      (markedTop I D).rows.CappedLift (X := (univ.erase x, j))
        (Y := ((univ : Finset (Fin 5)), j)) ⟨erase_subset _ _, le_rfl⟩ := by
    rw [hcard] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact cappedLift_markedTop_le_three D hx (by omega)
    · exact cappedLift_markedTop_four D hx
  exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 4)
    (b := Fin.castSucc (Fin.last 3)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (faces_markedTop D ▸ hB) hne)
    (faces_markedTop D ▸ I.erase_last_mem_faces)
    (faces_markedTop D ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ cappedLift_markedTop_old D hX hY h hYne)
    (hfull (by simp)) (hfull (by simp))

/-- Every cell of the marked top has grade below `5`. -/
theorem grade_markedTop_lt (z : Fin (markedTop I D).card) :
    (markedTop I D).toCellScheme.grade z < 5 := by
  induction z using Fin.addCases with
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  | left z =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    induction z using Fin.addCases with
    | right j => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
    | left e =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact I.grade_tower_lt (by omega) e

/-- **Completeness below the full grade**, as `TowerProfile.exists_gradedIndex_eq_top`, with a leaf
at `(univ, 4)`. -/
theorem exists_gradedIndex_eq_markedTop (X : Finset (Fin 5) × ℕ)
    (hX : X ∈ (markedTop I D).toCellScheme.gradedFaces) (hX2 : X.2 < 5) :
    ∃ d, (markedTop I D).toCellScheme.gradedIndex d = X := by
  obtain ⟨B, j⟩ := X
  have hgi (e : Fin (I.tower 2).card) :
      (markedTop I D).toCellScheme.gradedIndex (Fin.castAdd _ (Fin.castAdd _ e)) =
        (I.tower 2).toCellScheme.gradedIndex e := by
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  by_cases hB : B = univ
  · subst hB
    have hj0 : 0 < j := hX.2.1
    simp only at hX2
    rcases (show j ≤ 2 ∨ j = 3 ∨ j = 4 by omega) with hj | rfl | rfl
    · obtain ⟨t, ht⟩ := I.exists_gradedIndex_eq_univ_tower_of_le hj0 2 hj
      exact ⟨_, (hgi t).trans ht⟩
    · obtain ⟨i₀, -⟩ := exists_entry_eq (RankProfile.bot_mem_rankCat (I := I) 3)
      exact ⟨Fin.castAdd _ (Fin.natAdd _ i₀), by
        rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd]⟩
    · obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq
        (Scheme.orbitCode_splice_bot_mem_catalogue (S := scheme I) (k := 4) (p := fun _ ↦ ⊥)
          (Rows.isLawfulBelow_const_bot _))
      exact ⟨Fin.natAdd _ (Fin.castAdd _ i₀),
        Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _⟩
  · obtain ⟨e, he⟩ := I.exists_gradedIndex_eq_tower 2 (gradedFaces_markedTop D ▸ hX) hB
    exact ⟨_, (hgi e).trans he⟩

/-- **The marked top is legal below the full grade.** -/
theorem isLegalBelowFullGrade_markedTop : (markedTop I D).IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_sheetLayer (hS := not_univ_four_le) isWellFormed_scheme
    (by omega) (by omega)
  isCoded := Scheme.isCoded_sheetLayer (hS := not_univ_four_le) isCoded_scheme
    (markedEntry_mem_spec D) D.cap_mem
  isConsistent := Scheme.isConsistent_sheetLayer (hS := not_univ_four_le) isConsistent_scheme
    (markedEntry_mem_spec D) D.cap_mem D.capRespects
  isBountiful := isBountiful_markedTop D
  grade_lt := grade_markedTop_lt D
  exists_gradedIndex_eq := exists_gradedIndex_eq_markedTop D

/-! ### The completion -/

variable (I) in
/-- The old cells of the marked top. -/
noncomputable def markedEmbed (D : MarkedSpec I) : Fin I.amalgam.card ↪o Fin (markedTop I D).card :=
  (embed3 I).trans (Fin.castAddOrderEmb _)

@[simp] theorem markedEmbed_apply (d : Fin I.amalgam.card) :
    markedEmbed I D d = Fin.castAdd _ (embed3 I d) := rfl

/-- The old cells of the marked top form a lower embedding of the amalgam. -/
theorem isLowerEmbedding_markedEmbed :
    I.amalgam.toCellScheme.IsLowerEmbedding (markedTop I D).toCellScheme (markedEmbed I D) :=
  (Scheme.isLowerEmbedding_castAdd 4 _ _ not_univ_four_le).comp isLowerEmbedding_embed3

/-- The rows of the marked top pull back to those of the amalgam. -/
theorem comap_rows_markedEmbed :
    (markedTop I D).rows.comap (isLowerEmbedding_markedEmbed D) = I.amalgam.rows := by
  have h := Rows.comap_comap (markedTop I D).rows
    (Scheme.isLowerEmbedding_castAdd 4 _ _ not_univ_four_le) isLowerEmbedding_embed3
  rw [Scheme.comap_rows_castAdd (h := not_univ_four_le), comap_rows_embed3] at h
  exact h.symm

/-- The old cells of the marked top keep their graded indices. -/
theorem gradedIndex_markedEmbed (d : Fin I.amalgam.card) :
    (markedTop I D).toCellScheme.gradedIndex (markedEmbed I D d) =
      I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (gradedIndex_embed3 d)

/-- Every cell of the marked top of scope other than the ground set is old. -/
theorem mem_range_markedEmbed (z : Fin (markedTop I D).card)
    (hz : (markedTop I D).toCellScheme.scope z ≠ univ) : z ∈ Set.range (markedEmbed I D) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  | left z =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hz
    obtain ⟨d, rfl⟩ := mem_range_embed3 z hz
    exact ⟨d, rfl⟩

/-- **The glued labelling extends to a lawful section of the marked top**, unchanged at the old
cells, through the leaves (`extendsFromBoundary_bot_markedTop`). -/
theorem exists_isLawful_markedTop :
    ∃ q : Fin (markedTop I D).card → Label.{u}, (markedTop I D).rows.IsLawful q ∧
      ∀ d, q (markedEmbed I D d) = I.amalgam.label d := by
  classical
  set w : Fin (markedTop I D).card → Label.{u} :=
    Function.extend (markedEmbed I D) I.amalgam.label fun _ ↦ ⊥ with hw
  have hwe (d : Fin I.amalgam.card) : w (markedEmbed I D d) = I.amalgam.label d :=
    (markedEmbed I D).injective.extend_apply _ _ d
  have hlaw (z : Fin 5) (hz : z ∈ ({Fin.last 4, Fin.castSucc (Fin.last 3)} : Finset (Fin 5))) :
      (markedTop I D).rows.IsLawfulBelow (univ.erase z, 4) fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (S := scheme I) (k := 4)
      (h := not_univ_four_le) (v := w)
      (fun h' ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h'.1))).mpr ?_
    refine (isLawfulBelow_scheme_old_iff (g := fun e ↦ w (Fin.castAdd _ e))
      (Seed.ne_univ_erase z)).mpr ?_
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase z, 4))
      (w := I.amalgam.label) (w' := fun d ↦ w (Fin.castAdd _ (embed3 I d)))
      fun d _ ↦ (hwe d).symm).mp (I.amalgam.isLawful.isLawfulBelow _)
  obtain ⟨r, hr, hrw, -⟩ := extendsFromBoundary_bot_markedTop D (x := Fin.last 4)
    (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp) (by decide) w
    (hlaw _ (by simp)) (hlaw _ (by simp)) fun _ _ ↦ by simp
  have hall (z : Fin (markedTop I D).card) : z ∈ (markedTop I D).toCellScheme.below (univ, 4) :=
    ⟨subset_univ _, by
      have := grade_markedTop_lt D z
      change (markedTop I D).toCellScheme.grade z ≤ 4
      omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_⟩
  rw [← hwe d]
  refine hrw ⟨markedEmbed I D d, hall _⟩ ?_
  rcases I.scope_subset_or (x := Fin.last 4) (y := Fin.castSucc (Fin.last 3)) (by simp) (by simp)
    (by decide) d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, gradedIndex_markedEmbed]
    exact ⟨h, by have := (hall (markedEmbed I D d)).2; rwa [gradedIndex_markedEmbed] at this⟩
  · refine .inr ?_
    rw [CellScheme.mem_below, gradedIndex_markedEmbed]
    exact ⟨h, by have := (hall (markedEmbed I D d)).2; rwa [gradedIndex_markedEmbed] at this⟩

variable (I) in
/-- **The leaf-and-marked completion below the full grade** of a seed on five points, for a
marked specification `D`. -/
noncomputable def markedCompletion (D : MarkedSpec I) : CompletionBelowFullGrade I where
  scheme := markedTop I D
  embed := markedEmbed I D
  isLowerEmbedding := isLowerEmbedding_markedEmbed D
  scope_embed d := congrArg Prod.fst (gradedIndex_markedEmbed D d)
  comap_rows := comap_rows_markedEmbed D
  mem_range_embed := mem_range_markedEmbed D
  faces_eq := faces_markedTop D
  isLegalBelowFullGrade := isLegalBelowFullGrade_markedTop D
  label := (exists_isLawful_markedTop D).choose
  isLawful := (exists_isLawful_markedTop D).choose_spec.1
  label_embed := (exists_isLawful_markedTop D).choose_spec.2

/-- **The reading of the marked cells**: a predicate on the reading of the old cells by the rows
holds at every marked cell of the marked top when it holds on `marks`. -/
theorem markedTop_mark_reads {P : (Fin (scheme I).card → Label.{u}) → Prop}
    (hP : ∀ e ∈ D.marks, P e) (m : Fin D.marks.card) :
    P fun d ↦ (scheme I).sheetRow 4 ((scheme I).markedEntry 4 D.marks) (Scheme.markedSheet _ _)
      D.cap (Fin.natAdd _ m) (Fin.castAdd _ d) :=
  Scheme.markedLayer_mark_reads hP m

/-- **The reading of the marked cells is an invariant of every lawful labelling.**  The rows of the
marked top do not depend on a labelling, so in every lawful section of it (in particular in every
labelling produced by the lifts, `extendsFromBoundary_markedTop` and
`extendsFromBoundary_bot_markedTop`, at `⊥` and at every short cap, from either coatom) every
marked cell satisfies `P` on its reading of the old cells when every member of `marks` does.  The
form that depends on the labelling (every new cell labelled `⊤` reads as `P` asks) is not an
invariant: the leaves read every catalogue entry, and a section may label a leaf `⊤`. -/
theorem forall_isLawful_mark_reads {P : (Fin (scheme I).card → Label.{u}) → Prop}
    (hP : ∀ e ∈ D.marks, P e) :
    ∀ q : Fin (markedTop I D).card → Label.{u}, (markedTop I D).rows.IsLawful q →
      ∀ m : Fin D.marks.card,
        P fun d ↦ (scheme I).sheetRow 4 ((scheme I).markedEntry 4 D.marks)
          (Scheme.markedSheet _ _) D.cap (Fin.natAdd _ m) (Fin.castAdd _ d) :=
  fun _ _ m ↦ markedTop_mark_reads D hP m

end TowerProfile

/-! ### A marked cell read as `⊥` at every leaf, in the marked top -/

namespace TowerProfile

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} (D : MarkedSpec I)

/-- **No marked gate in the marked top.**  For every marked specification `D` of a seed on five
points and every marked cell `m` whose row is `⊥` at every leaf (for instance a gate reading only
marked cells), some lawful labelling of the marked top extends the glued labelling of the amalgam
and is `⊥` at `m`.  So no marked cell is a gate that is not `⊥` in every lawful labelling with the
face of the first coatom type. -/
theorem exists_isLawful_markedTop_eq_bot (m : Fin D.marks.card)
    (hleaf : ∀ (i : Fin ((scheme I).catalogue 4).card) (t), (markedTop I D).rows.row
      (Fin.natAdd (scheme I).card (Fin.natAdd _ m)) t = ⊥ ∨
        t.1 ≠ Fin.natAdd (scheme I).card (Fin.castAdd D.marks.card i)) :
    ∃ q : Fin (markedTop I D).card → Label.{u}, (markedTop I D).rows.IsLawful q ∧
      (∀ d, q (markedEmbed I D d) = I.amalgam.label d) ∧
      q (Fin.natAdd (scheme I).card (Fin.natAdd _ m)) = ⊥ := by
  have hm := Scheme.markedLayer_cap_eq_bot_of_row_leaf (hS := not_univ_four_le) D.marks_subset
    D.cap_mem m hleaf
  -- a lawful labelling of the profile layer extending the glued labelling
  obtain ⟨q₀, hq₀, hq₀e⟩ := exists_isLawful_markedTop D
  have hp : (scheme I).rows.IsLawful fun d ↦ q₀ (Fin.castAdd _ d) := by
    have h := hq₀.comap (Scheme.isLowerEmbedding_castAdd (S := scheme I) 4 _ _ not_univ_four_le)
    rwa [Scheme.comap_rows_sheetLayer (hS := not_univ_four_le)] at h
  obtain ⟨r, hr, hrp, hrm⟩ := Scheme.exists_isLawfulBelow_markedLayer_eq_bot
    (hS := not_univ_four_le) D.marks_subset D.cap_mem D.capRespects m hm
    (p := fun d ↦ q₀ (Fin.castAdd _ d)) (hp.isLawfulBelow (univ, 4))
  have hall (z : Fin (markedTop I D).card) : z ∈ (markedTop I D).toCellScheme.below (univ, 4) :=
    ⟨subset_univ _, by
      have := grade_markedTop_lt D z
      -- the grade of the pair below is the grade of the cell
      change (markedTop I D).toCellScheme.grade z ≤ 4
      omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_, hrm⟩
  have hd : (scheme I).toCellScheme.grade (embed3 I d) ≤ 4 := by
    have h1 := (isLowerEmbedding_embed3 (I := I)).grade_eq d
    have h2 := I.grade_lt d
    omega
  rw [← hq₀e d]
  exact hrp (embed3 I d) hd

/-- **The marked top has a cell reading `⊥` at the grade `3` and at the grade `4`**: the cell of the
`⊥` profile of the profile layer, and the leaf of the `⊥` entry of the catalogue.  Both read every
old cell of the amalgam as `⊥`. -/
theorem exists_markedTop_row_eq_bot {N : ℕ} (hN : N = 3 ∨ N = 4) :
    ∃ u : Fin (markedTop I D).card,
      (markedTop I D).toCellScheme.gradedIndex u = ((univ : Finset (Fin 5)), N) ∧
      ∀ (d : Fin I.amalgam.card)
        (hd : markedEmbed I D d ∈
          (markedTop I D).toCellScheme.below ((markedTop I D).toCellScheme.gradedIndex u)),
        (markedTop I D).rows.row u ⟨_, hd⟩ = ⊥ := by
  rcases hN with rfl | rfl
  · obtain ⟨u, hu, hrow⟩ := exists_scheme_row_eq_bot (I := I)
    refine ⟨Fin.castAdd _ u, ?_, fun d hd ↦ ?_⟩
    · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hu]
    · have hd' : embed3 I d ∈ (scheme I).toCellScheme.below
          ((scheme I).toCellScheme.gradedIndex u) := by
        have := hd
        rw [CellScheme.mem_below, markedEmbed_apply,
          Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
        exact this
      rw [← hrow d hd']
      have key := congrArg (fun R : (scheme I).toCellScheme.Rows ↦ R.row u ⟨embed3 I d, hd'⟩)
        (Scheme.comap_rows_sheetLayer (S := scheme I) (k := 4) (hS := not_univ_four_le)
          (ε := (scheme I).markedEntry 4 D.marks) (σ := Scheme.markedSheet _ _) (κ := D.cap))
      exact key
  · obtain ⟨j₀, hj₀, -⟩ := Scheme.exists_leaf_eq (Mk := D.marks) (Scheme.bot_mem_catalogue
      (scheme I) 4)
    refine ⟨Fin.natAdd _ j₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ 4 _ j₀,
      fun d hd ↦ ?_⟩
    rw [Scheme.sheetLayer_row_natAdd (hS := not_univ_four_le)]
    -- the row of a leaf at an old cell is its entry
    change (scheme I).sheetRow 4 ((scheme I).markedEntry 4 D.marks) (Scheme.markedSheet _ _)
      D.cap j₀ (Fin.castAdd _ (embed3 I d)) = ⊥
    rw [Scheme.sheetRow_castAdd, hj₀]

end TowerProfile

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapReadingCatalogue
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapDetermination
-- import VaughtConjecture.Extension.MarkedCatalogueCompletion

/-!
# Reading marks in the leaf-and-marked layer

Roadmap, Layer 3 ((R2) of the table of 3.4, the reading of the new tops through private tops);
the leaf-and-marked layer of `VaughtConjecture.Extension.MarkedCatalogue`.

This file records what the leaf-and-marked layer gives, and does not give, for a reading of new
tops through private tops.  A **reading** is a finite set `ps` of pairs `(s, x)` of old cells; a
labelling `e` of the old cells **reads `ps`** (`Scheme.ReadsPairs`) when `e s ≤ e x` for every pair.
The statements here are about the layer and its lifts; no existence of a carrier is claimed.

**Compatibility of the reading marks** (compiled in this repository).  Let the marks be the
catalogue entries that read `ps` (`Scheme.pairReadingMarks`) and the cap the ceiling of the field
grid, constant (`Scheme.ceilingCap`).
* The cap lies in the field grid and respects capped agreement (`Scheme.ceilingCap_mem`,
  `Scheme.capRespects_ceilingCap`).
* **Every set of marks is closed** for this cap (`Scheme.markedClosed_ceilingCap`): above the
  ceiling, capped agreement of two catalogue entries is equality, since entries take values in the
  code grid below the ceiling.  So marked closure does not constrain the choice of marks.
* **Every marked cell reads `ps`** (`Scheme.markedLayer_mark_readsPairs`).
* **Every catalogue entry is the entry of a leaf** (`Scheme.exists_leaf_eq`), and a leaf reads the
  old cells by its entry (`Scheme.markedLayer_row_leaf_castAdd`).  So an entry not reading `ps`
  (the mixed labelling of the input `SeparationObstruction.T α`, context all `⊤`, donor
  `o′ = r′ = 2`, is of this kind) is the entry of a leaf and of no mark
  (`Scheme.not_mem_pairReadingMarks`), and that leaf does not read `ps`
  (`Scheme.markedLayer_leaf_not_readsPairs`).  A reading asked at **every** cell of full scope and
  grade `k` therefore fails in every leaf-and-marked layer whose catalogue has such an entry; only
  a reading asked at the cells labelled `⊤` can come from it.

**The lifts, and which labellings escape** (compiled in this repository).  A capped lift of the
layer serves a labelling `g` of the old cells, lawful below `(univ, k)`, by a template whose entry
is the orbit code of the splice of `g` (`Scheme.exists_template_markedLayer`).  The orbit code is
monotone in the label (`Label.monotone_orbitMap`), so **if `g` reads `ps` (at cells of grade at
most `k`), so does its code, and the code is a reading mark** (`Scheme.orbitCode_splice_mem_
pairReadingMarks`): every such labelling is served by a marked cell whenever it is served above the
cap, and by a leaf reading `ps` otherwise.  The labellings that **escape** are those whose code
does not read `ps`: they are served by a leaf not reading `ps`, along every lift (both coatoms, the
cap `⊥` and every short positive cap).  A carrier whose labelling makes `⊤` only cells reading `ps`
must keep those leaves below `⊤`; the forced-top constraint
(`Scheme.eq_top_natAdd_of_le_agreementHeight`) is what can prevent it.  At the seed of the input
with itself it does: the mixed entry is forced
(`Scheme.IsMixedSite.exists_top_lt`, `MixedSeed.not_exists_reading_markedLayer`,
`MixedSeed.not_exists_reading_fieldLayerOne`, in `VaughtConjecture.Continuation.SourceGapMixedEntry`
and `VaughtConjecture.Continuation.SourceGapMixedSeed`).

**The condition on the fill, and forced tops** (compiled in this repository).  A carrier reading at
its tops through the new cells of a sheet layer needs its labelling to **keep its tops reading**
(`Scheme.KeepsTopsReading`): every new cell labelled `⊤` has a reading entry.  Forced tops hold in
every sheet layer (`Scheme.eq_top_natAdd_sheetLayer`): a new cell `i` and an old cell `x` labelled
`⊤` force `⊤` at every new cell `j` whose cross height with `i` is at least the entry of `i` at
`x`.  So a labelling keeping its tops reading has every such `j` reading
(`Scheme.KeepsTopsReading.readsPairs_of_le`).  At the seed of the input with itself the mixed
labelling is within that cross height of a top (the obstruction of
`VaughtConjecture.Continuation.SourceGapMixedEntry` and
`VaughtConjecture.Continuation.SourceGapMixedSeed`).

**At the arity three** (`TowerProfile.readingSpec`): the marked specification of the marked top with
the reading marks and the ceiling cap exists for every reading of the profile layer at the grade
`4`, so the marked completion (`TowerProfile.markedCompletion`) exists for it, legal below the full
grade.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {k : ℕ}

/-- A labelling of the old cells **reads** the pairs `ps`: `e s ≤ e x` for every `(s, x) ∈ ps`. -/
def ReadsPairs (ps : Finset (Fin S.card × Fin S.card)) (e : Fin S.card → Label.{u}) : Prop :=
  ∀ p ∈ ps, e p.1 ≤ e p.2

variable (S k) in
/-- The **reading marks**: the catalogue entries reading `ps`. -/
noncomputable def pairReadingMarks (ps : Finset (Fin S.card × Fin S.card)) :
    Finset (Fin S.card → Label.{u}) := by
  classical
  exact (S.catalogue k).filter (ReadsPairs ps)

theorem mem_pairReadingMarks {ps : Finset (Fin S.card × Fin S.card)} {e : Fin S.card → Label.{u}} :
    e ∈ S.pairReadingMarks k ps ↔ e ∈ S.catalogue k ∧ ReadsPairs ps e := by
  classical
  simp [pairReadingMarks]

theorem pairReadingMarks_subset (ps : Finset (Fin S.card × Fin S.card)) :
    S.pairReadingMarks k ps ⊆ S.catalogue k :=
  fun _ he ↦ (mem_pairReadingMarks.mp he).1

/-- An entry not reading `ps` is not a reading mark. -/
theorem not_mem_pairReadingMarks {ps : Finset (Fin S.card × Fin S.card)}
    {e : Fin S.card → Label.{u}} (he : ¬ ReadsPairs ps e) : e ∉ S.pairReadingMarks k ps :=
  fun h ↦ he (mem_pairReadingMarks.mp h).2

variable (S k) in
/-- The **ceiling cap**: the largest point of the field grid, at every entry. -/
noncomputable def ceilingCap : (Fin S.card → Label.{u}) → Label.{u} :=
  fun _ ↦ gridPoint k (2 * S.card + 2)

theorem ceilingCap_mem (e : Fin S.card → Label.{u}) : S.ceilingCap k e ∈ S.fieldGrid k :=
  gridPoint_mem_grid le_rfl

theorem capRespects_ceilingCap : CapRespects S k (S.ceilingCap k) :=
  capRespects_const _

/-- A catalogue entry lies below the ceiling of the field grid. -/
theorem lt_ceiling_of_mem_catalogue {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue k)
    (d : Fin S.card) : a d < gridPoint k (2 * S.card + 2) := by
  rcases mem_codeGrid.mp (mem_codeGrid_of_mem_catalogue ha d) with h | ⟨b, hb, f, hf, h⟩
  · rw [h]; exact WithBot.bot_lt_coe _
  · rw [h]
    refine lt_of_le_of_lt ?_ (gridPoint_lt_gridPoint.mpr (by omega : b < 2 * S.card + 2))
    rw [gridPoint]
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    exact add_le_add_right (Nat.cast_le.mpr hf) _

/-- **Every set of marks is closed for the ceiling cap**: above the ceiling, two catalogue entries
agreeing capped at the cap are equal. -/
theorem markedClosed_ceilingCap {Mk : Finset (Fin S.card → Label.{u})} :
    MarkedClosed S k Mk (S.ceilingCap k) := by
  intro e he b hb h _ _ _ hhe hag
  have hlt : gridPoint k (2 * S.card + 2) < h := not_le.mp hhe
  have : b = e := funext fun d ↦ by
    have h1 := hag d
    rw [min_eq_left ((lt_ceiling_of_mem_catalogue hb d).trans hlt).le] at h1
    rcases le_total (e d) h with h2 | h2
    · rwa [min_eq_left h2] at h1
    · rw [min_eq_right h2] at h1
      exact absurd (h1 ▸ (lt_ceiling_of_mem_catalogue hb d).trans hlt) (lt_irrefl _)
  exact this ▸ he

/-- **Every marked cell of the reading marks reads `ps`.** -/
theorem markedLayer_mark_readsPairs {ps : Finset (Fin S.card × Fin S.card)}
    {κ : (Fin S.card → Label.{u}) → Label.{u}} (m : Fin (S.pairReadingMarks k ps).card) :
    ReadsPairs ps fun d ↦ S.sheetRow k (S.markedEntry k (S.pairReadingMarks k ps))
      (markedSheet _ _) κ (Fin.natAdd _ m) (Fin.castAdd _ d) :=
  markedLayer_mark_reads (P := ReadsPairs ps) (fun _ he ↦ (mem_pairReadingMarks.mp he).2) m

/-- **A leaf reads the old cells by its catalogue entry.** -/
theorem markedLayer_row_leaf_castAdd {Mk : Finset (Fin S.card → Label.{u})}
    {κ : (Fin S.card → Label.{u}) → Label.{u}} (i : Fin (S.catalogue k).card) (d : Fin S.card) :
    S.sheetRow k (S.markedEntry k Mk) (markedSheet _ _) κ (Fin.castAdd _ i) (Fin.castAdd _ d) =
      S.catalogueEntry k i d := by
  rw [sheetRow_castAdd, markedEntry_castAdd]

/-- **A catalogue entry not reading `ps` is the entry of a leaf not reading `ps`**, in every
leaf-and-marked layer. -/
theorem markedLayer_leaf_not_readsPairs {Mk : Finset (Fin S.card → Label.{u})}
    {κ : (Fin S.card → Label.{u}) → Label.{u}} {ps : Finset (Fin S.card × Fin S.card)}
    {b : Fin S.card → Label.{u}} (hb : b ∈ S.catalogue k) (hbr : ¬ ReadsPairs ps b) :
    ∃ j, S.markedEntry k Mk j = b ∧ markedSheet _ Mk.card j = false ∧
      ¬ ReadsPairs ps fun d ↦ S.sheetRow k (S.markedEntry k Mk) (markedSheet _ _) κ j
        (Fin.castAdd _ d) := by
  obtain ⟨j, hj, hjs⟩ := exists_leaf_eq (Mk := Mk) hb
  refine ⟨j, hj, hjs, ?_⟩
  simp only [sheetRow_castAdd, hj]
  exact hbr

/-- **A labelling reading `ps` has a reading mark as code**: if `g` is lawful below `(univ, k)` and
reads `ps` at cells of grade at most `k`, the orbit code of its splice is a reading mark.  The
orbit code is monotone in the label. -/
theorem orbitCode_splice_mem_pairReadingMarks {ps : Finset (Fin S.card × Fin S.card)}
    {g : Fin S.card → Label.{u}} (hg : S.rows.IsLawfulBelow (univ, k) fun d ↦ g d)
    (hps : ∀ p ∈ ps, S.toCellScheme.grade p.1 ≤ k ∧ S.toCellScheme.grade p.2 ≤ k)
    (hr : ReadsPairs ps g) :
    orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g) ∈ S.pairReadingMarks k ps := by
  refine mem_pairReadingMarks.mpr ⟨orbitCode_splice_bot_mem_catalogue hg, fun p hp ↦ ?_⟩
  rw [orbitCode_apply, orbitCode_apply]
  refine monotone_orbitMap k _ ?_
  rw [CellScheme.splice_of_le (hps p hp).1, CellScheme.splice_of_le (hps p hp).2]
  exact hr p hp

/-! ### Forced tops in a sheet layer, and the condition on the fill -/

variable {M : ℕ} {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
  {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **Forced tops in a sheet layer.**  In a lawful labelling `q` of a sheet layer, if the new cell
`i` and an old cell `x` of grade at most `k` are labelled `⊤`, then the new cell `j` is labelled `⊤`
whenever the entry of `i` at `x` is at most the cross height of `i` and `j` (the row of `i` reads
`j` at least as `x`). -/
theorem eq_top_natAdd_sheetLayer {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.sheetLayer k ε σ κ hS).rows.IsLawful q) {i j : Fin M} {x : Fin S.card}
    (hx : S.toCellScheme.grade x ≤ k) (hi : q (Fin.natAdd S.card i) = ⊤)
    (hxq : q (Fin.castAdd M x) = ⊤) (hle : ε i x ≤ S.crossHeight k ε σ κ i j) :
    q (Fin.natAdd S.card j) = ⊤ := by
  have hb : (S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card i) =
      ((univ : Finset (Fin n)), k) := appendFullCellsScheme_gradedIndex_natAdd S k M i
  have hxb : Fin.castAdd M x ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below
      ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [hb, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, hx⟩
  have hjb : Fin.natAdd S.card j ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below
      ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
    rw [hb, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd]
  refine hq.label_eq_top_of_row_le hi (s := ⟨_, hxb⟩) (x := ⟨_, hjb⟩) hxq ?_
  rw [sheetLayer_row_natAdd, sheetLayer_row_natAdd, sheetRow_castAdd, sheetRow_natAdd]
  exact hle

/-- A labelling of a sheet layer **keeps its tops reading `ps`**: every new cell it labels `⊤` has
an entry reading `ps`.  This is the condition on the fill of a carrier whose reading cells are the
new cells: the cells labelled `⊤` must read. -/
def KeepsTopsReading (ps : Finset (Fin S.card × Fin S.card)) (ε : Fin M → Fin S.card → Label.{u})
    (q : Fin (S.card + M) → Label.{u}) : Prop :=
  ∀ j, q (Fin.natAdd S.card j) = ⊤ → ReadsPairs ps (ε j)

/-- **The forced-top constraint on the fill**: a lawful labelling keeping its tops reading `ps`
has, for every new cell `i` labelled `⊤` and every old cell `x` of grade at most `k` labelled `⊤`,
every new cell `j` whose cross height with `i` is at least the entry of `i` at `x` reading `ps`.
Contrapositively, a non-reading entry within that cross height of a top makes the condition
fail. -/
theorem KeepsTopsReading.readsPairs_of_le {ps : Finset (Fin S.card × Fin S.card)}
    {q : Fin (S.card + M) → Label.{u}} (hq : (S.sheetLayer k ε σ κ hS).rows.IsLawful q)
    (hkeep : KeepsTopsReading ps ε q) {i j : Fin M} {x : Fin S.card}
    (hx : S.toCellScheme.grade x ≤ k) (hi : q (Fin.natAdd S.card i) = ⊤)
    (hxq : q (Fin.castAdd M x) = ⊤) (hle : ε i x ≤ S.crossHeight k ε σ κ i j) :
    ReadsPairs ps (ε j) :=
  hkeep j (eq_top_natAdd_sheetLayer hq hx hi hxq hle)

end Scheme

namespace TowerProfile

variable {α : Ordinal.{u}} (I : Seed.{u} α 3)

/-- **The reading specification at the arity three**: the reading marks of `ps` and the ceiling
cap. -/
noncomputable def readingSpec (ps : Finset (Fin (scheme I).card × Fin (scheme I).card)) :
    MarkedSpec I where
  marks := (scheme I).pairReadingMarks 4 ps
  cap := (scheme I).ceilingCap 4
  marks_subset := Scheme.pairReadingMarks_subset ps
  cap_mem := Scheme.ceilingCap_mem
  capRespects := Scheme.capRespects_ceilingCap
  closed := Scheme.markedClosed_ceilingCap

end TowerProfile

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapMixedEntry
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapReadingCatalogue
-- import VaughtConjecture.Continuation.SourceGapSeparationObstruction

/-!
# The mixed entry is forced at the tops of a full-catalogue layer

Roadmap, Layer 3 ((R2) of the table of 3.4, the reading of the new tops at the cells labelled `⊤`);
the sheet layers of `VaughtConjecture.Extension.MarkedCatalogue` and the forced tops of
`VaughtConjecture.Continuation.SourceGapReadingCatalogue`.

**The site** (`Scheme.IsMixedSite S y z o r z' o' r'`).  A scheme `S` with cells of grade at most
`2`, whose cells of grade `2` are a **context** pair `o`, `r` and a **donor** pair `o'`, `r'`; the
rows of `o` and `r` read exactly `y`, `z`, `o`, `r` (the cells `y`, `z` of grade at most `1`), the
rows of `o'` and `r'` read exactly `y`, `z'`, `o'`, `r'`; the row of `o` reads `y` and `z` at least
as `o`, the row of `o'` reads `y` and `z'` at least as `o'`; and the scope of a context cell of
grade `2` is not contained in that of a donor cell of grade `2`.  The cells of the amalgam of two
copies of the input `SeparationObstruction.T` over the face `{0}` form such a site
(`MixedEntry.isMixedSite_A`), and so do they in every layer of cells of full scope and grade `1`
over it (`Scheme.IsMixedSite.appendFullCells`).

**The mixed labelling** (`Scheme.mixedLabelling e b o' r'`): the grid point `ω * b + 2` at `o'` and
`r'`, and elsewhere the collapse of `e` above `ω * b + 2` (labels at least `ω * b + 2` go to `⊤`).
For a lawful labelling `e` of a site at least `ω * b + 2` at the four cells of grade `2`, it is
lawful (`Scheme.IsMixedSite.isLawful_mixedLabelling`): at the cells of grade at most `1` by the
collapse of a transformation (`Label.TransformsTo.collapse`), at the cells of grade `2` by their
rows, which read only cells at least `ω * b + 2` or at `⊥`.  It is `⊤` at every context cell and
`ω * b + 2` at the donor cells of grade `2`, and agrees with `e` capped at `ω * b + 2`.

**The mixed entry is forced** (compiled in this repository,
`Scheme.IsMixedSite.exists_top_lt_of_serves`).  Let `L` be a sheet layer at grade `2` over a site
whose entries lie in the canonical catalogue and which **serves the capped agreements**
(`Scheme.ServesAgreements`: a catalogue entry agreeing with the entry of a new cell `i` capped at a
grid point at most a value of that entry is the entry of a new cell `j` with sheet cap from `i` at
least that point).  This holds when every catalogue entry is an entry and the caps are at least the
values of their entries (`Scheme.servesAgreements_of_le`; the canonical field layer, and the
leaf-and-marked layer with the ceiling cap), and in the leaf-and-marked layer for every set of
marks marked-closed for its cap (`Scheme.servesAgreements_markedLayer`), the closure under which
the lifts along marked cells hold.  Let `q` be a lawful labelling of `L` labelling `⊤` the four
cells of grade `2`.  Then some new cell `j` is labelled `⊤` and its entry reads `o'` and `r'`
strictly below every context cell `y`, `z`, `o`, `r`.  Proof: availability from `o` gives a new
cell `u` labelled `⊤`; its entry `e` is lawful, orbit-canonical, and other than `⊥` at the four
cells of grade `2`; the least of these values is a grid point `ω * b + 2`; the orbit code of the
mixed labelling at `b` is a catalogue entry agreeing with `e` capped at `ω * b + 2`
(`Label.min_orbitCode_eq`), so it is the entry of a new cell whose cross height with `u` is at
least that least value, and that cell is `⊤`
(`Scheme.eq_top_natAdd_sheetLayer`); the orbit code keeps the order of the keys
(`Label.visibilityReplace_orbitCode_le_iff`), and `ω * b + 2 < ⊤`.

No legality, bountifulness, choice of marks or caps beyond marked closure, or condition on the
layer at grade `1` enters.  The canonical field layer is the sheet layer with one sheet
(`Scheme.fieldLayer_eq_sheetLayer`), so it is covered as well.  In the form of a reading
(`Scheme.IsMixedSite.not_exists_reading`): no context cell `s` is read at most as `o'` by every new
cell labelled `⊤`.  Over the amalgam of two copies of
`SeparationObstruction.T` and any layer of cells of full scope and grade `1` over it (the lower
layer at the arity one, canonical or leaf-and-marked with any marks), this holds for the
leaf-and-marked layer at grade `2` with any marks marked-closed for its cap
(`MixedEntry.not_exists_reading_markedLayer`) and for the canonical field layer at grade `2`
(`MixedEntry.not_exists_reading_fieldLayer`).

The reading at the tops (`StageType.ReadsEachNewTopAtTops`) asks, for the new top `o'` of grade
`2`, some cell `s` of the context labelled `⊤` (`y`, `z`, `o` or `r`) read at most as `o'` by every
cell of full scope and grade `2` labelled `⊤`.  So a coface reading each new top at its tops at
this input, with the donor `T` itself, does not come from the completion at the arity one, canonical
or leaf-and-marked: at the seed of `T` with itself this is compiled in
`VaughtConjecture.Continuation.SourceGapMixedSeed` (`MixedSeed.isMixedSite`,
`MixedSeed.not_exists_reading_fieldLayerOne`, `MixedSeed.not_exists_reading_markedLayer`).  A
reading coface exists at this input (`ReadingInstance.exists_readsEachNewTop_T`, through a display
of kinds; `StageType.exists_readsEachNewTop_T`, through the doubled completion), not through a
catalogue layer.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {y z o r z' o' r' : Fin S.card}

/-- The **site of the mixed labelling** in a scheme `S` of grade at most `2`: the context cells
`y`, `z`, `o`, `r`, the donor cells `z'`, `o'`, `r'`, with the cells of grade `2` exactly `o`, `r`,
`o'`, `r'`, and the reading of the rows of these four cells as in two copies of
`SeparationObstruction.T` glued along `y`. -/
structure IsMixedSite (S : Scheme.{u} n) (y z o r z' o' r' : Fin S.card) : Prop where
  grade_le (d : Fin S.card) : S.toCellScheme.grade d ≤ 2
  grade_eq_two_iff (d : Fin S.card) :
    S.toCellScheme.grade d = 2 ↔ d = o ∨ d = r ∨ d = o' ∨ d = r'
  grade_y : S.toCellScheme.grade y ≤ 1
  grade_z : S.toCellScheme.grade z ≤ 1
  rowAt_context (c : Fin S.card) (hc : c = o ∨ c = r) (d : Fin S.card) :
    S.rowAt c d ≠ ⊥ ↔ d = y ∨ d = z ∨ d = o ∨ d = r
  rowAt_donor (c : Fin S.card) (hc : c = o' ∨ c = r') (d : Fin S.card) :
    S.rowAt c d ≠ ⊥ ↔ d = y ∨ d = z' ∨ d = o' ∨ d = r'
  rowAt_o_le_y : S.rowAt o o ≤ S.rowAt o y
  rowAt_o_le_z : S.rowAt o o ≤ S.rowAt o z
  rowAt_o'_le_y : S.rowAt o' o' ≤ S.rowAt o' y
  rowAt_o'_le_z' : S.rowAt o' o' ≤ S.rowAt o' z'
  not_scope_subset (s t : Fin S.card) (hs : s = o ∨ s = r) (ht : t = o' ∨ t = r') :
    ¬ S.toCellScheme.scope s ⊆ S.toCellScheme.scope t

/-- A lawful labelling keeps the order of a row that reads `x` at least as the cell `c` itself. -/
theorem le_of_rowAt_le {e : Fin S.card → Label.{u}} (he : S.rows.IsLawful e) {c x : Fin S.card}
    (hc : S.rowAt c c ≠ ⊥) (hle : S.rowAt c c ≤ S.rowAt c x)
    (hg : S.toCellScheme.grade x ≤ S.toCellScheme.grade c) : e c ≤ e x := by
  have hcc : c ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c) := mem_below_of_rowAt_ne_bot hc
  have hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex c) :=
    mem_below_of_rowAt_ne_bot fun h ↦ hc (le_bot_iff.mp (h ▸ hle))
  rw [rowAt_of_mem hcc, rowAt_of_mem hx] at hle
  have h := (he.locality c).le_of_le (d := ⟨c, hcc⟩) (d' := ⟨x, hx⟩) hle hg
  simp only [min_self] at h
  exact h.trans (min_le_left _ _)

namespace IsMixedSite

variable (hs : S.IsMixedSite y z o r z' o' r')
include hs

theorem grade_o : S.toCellScheme.grade o = 2 := (hs.grade_eq_two_iff o).mpr (.inl rfl)
theorem grade_r : S.toCellScheme.grade r = 2 := (hs.grade_eq_two_iff r).mpr (.inr (.inl rfl))
theorem grade_o' : S.toCellScheme.grade o' = 2 :=
  (hs.grade_eq_two_iff o').mpr (.inr (.inr (.inl rfl)))
theorem grade_r' : S.toCellScheme.grade r' = 2 :=
  (hs.grade_eq_two_iff r').mpr (.inr (.inr (.inr rfl)))

/-- A context cell is not a donor cell of grade `2`. -/
theorem not_donor {s : Fin S.card} (hsc : s = y ∨ s = z ∨ s = o ∨ s = r) : ¬ (s = o' ∨ s = r') := by
  intro hd
  have h2 : S.toCellScheme.grade s = 2 := (hs.grade_eq_two_iff s).mpr (.inr (.inr hd))
  rcases hsc with rfl | rfl | rfl | rfl
  · have := hs.grade_y; omega
  · have := hs.grade_z; omega
  · exact hs.not_scope_subset s s (.inl rfl) hd le_rfl
  · exact hs.not_scope_subset s s (.inr rfl) hd le_rfl

/-- **The order of a lawful labelling at a site**: the context cells `y`, `z` are at least `o`, the
donor cells `y`, `z'` at least `o'`. -/
theorem le_of_isLawful {e : Fin S.card → Label.{u}} (he : S.rows.IsLawful e) :
    e o ≤ e y ∧ e o ≤ e z ∧ e o' ≤ e y ∧ e o' ≤ e z' := by
  have ho : S.rowAt o o ≠ ⊥ := (hs.rowAt_context o (.inl rfl) o).mpr (.inr (.inr (.inl rfl)))
  have ho' : S.rowAt o' o' ≠ ⊥ := (hs.rowAt_donor o' (.inl rfl) o').mpr (.inr (.inr (.inl rfl)))
  refine ⟨le_of_rowAt_le he ho hs.rowAt_o_le_y ?_, le_of_rowAt_le he ho hs.rowAt_o_le_z ?_,
    le_of_rowAt_le he ho' hs.rowAt_o'_le_y ?_, le_of_rowAt_le he ho' hs.rowAt_o'_le_z' ?_⟩
  · rw [hs.grade_o]; have := hs.grade_y; omega
  · rw [hs.grade_o]; have := hs.grade_z; omega
  · rw [hs.grade_o']; have := hs.grade_y; omega
  · rw [hs.grade_o']; exact hs.grade_le z'

end IsMixedSite

/-! ### The mixed labelling -/

variable (o' r') in
/-- The **mixed labelling** of `e` at the block `b`: the grid point `ω * b + 2` at `o'` and `r'`,
and elsewhere the collapse of `e` above `ω * b + 2`. -/
noncomputable def mixedLabelling (e : Fin S.card → Label.{u}) (b : ℕ) : Fin S.card → Label.{u} :=
  fun d ↦ if d = o' ∨ d = r' then gridPoint 2 b else Label.collapse (ω * (b : Ordinal.{u})) 2 (e d)

theorem mixedLabelling_of_donor {e : Fin S.card → Label.{u}} {b : ℕ} {d : Fin S.card}
    (hd : d = o' ∨ d = r') : mixedLabelling o' r' e b d = gridPoint 2 b := ite_eq_left hd

theorem mixedLabelling_of_not_donor {e : Fin S.card → Label.{u}} {b : ℕ} {d : Fin S.card}
    (hd : ¬ (d = o' ∨ d = r')) :
    mixedLabelling o' r' e b d = Label.collapse (ω * (b : Ordinal.{u})) 2 (e d) := ite_eq_right hd

/-- The collapse above the grid point `ω * b + 2` sends a label at least that point to `⊤`. -/
theorem collapse_of_le {b : ℕ} {x : Label.{u}} (hx : gridPoint 2 b ≤ x) :
    Label.collapse (ω * (b : Ordinal.{u})) 2 x = ⊤ :=
  reduce_of_le hx

/-- The collapse fixes `⊥`. -/
theorem collapse_bot (b : ℕ) : Label.collapse (ω * (b : Ordinal.{u})) 2 (⊥ : Label.{u}) = ⊥ :=
  reduce_bot

/-- The start `ω * b` of a block is zero or a limit. -/
private theorem isSuccPrelimit_block (b : ℕ) : Order.IsSuccPrelimit (ω * (b : Ordinal.{u})) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right ω _)

namespace IsMixedSite

variable (hs : S.IsMixedSite y z o r z' o' r')
include hs

/-- **The mixed labelling is lawful** for a lawful labelling `e` at least `ω * b + 2` at the four
cells of grade `2`. -/
theorem isLawful_mixedLabelling {e : Fin S.card → Label.{u}} (he : S.rows.IsLawful e) {b : ℕ}
    (hb : ∀ c, (c = o ∨ c = r ∨ c = o' ∨ c = r') → gridPoint 2 b ≤ e c) :
    S.rows.IsLawful (mixedLabelling o' r' e b) := by
  obtain ⟨hoy, hoz, ho'y, ho'z'⟩ := hs.le_of_isLawful he
  -- every cell read by a cell of grade `2` other than at `⊥` is at least `ω * b + 2`
  have hctx (d : Fin S.card) (hd : d = y ∨ d = z ∨ d = o ∨ d = r) : gridPoint 2 b ≤ e d := by
    have ho := hb o (.inl rfl)
    rcases hd with rfl | rfl | rfl | rfl
    exacts [ho.trans hoy, ho.trans hoz, ho, hb _ (.inr (.inl rfl))]
  have hdon (d : Fin S.card) (hd : d = y ∨ d = z' ∨ d = o' ∨ d = r') : gridPoint 2 b ≤ e d := by
    have ho' := hb o' (.inr (.inr (.inl rfl)))
    rcases hd with rfl | rfl | rfl | rfl
    exacts [ho'.trans ho'y, ho'.trans ho'z', ho', hb _ (.inr (.inr (.inr rfl)))]
  have hne (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o' ∨ c = r') : e c ≠ ⊥ := fun h ↦ by
    have h' := hb c hc
    rw [h, le_bot_iff] at h'
    exact WithBot.coe_ne_bot h'
  -- a cell read at `⊥` by a cell of grade `2` is `⊥` in `e`, so is not a donor cell of grade `2`
  have hbotread (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o' ∨ c = r')
      (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) (hd : S.rows.row c d = ⊥) :
      e d = ⊥ ∧ ¬ ((d : Fin S.card) = o' ∨ (d : Fin S.card) = r') := by
    have h := (he.locality c).eq_bot hd
    simp only [_root_.min_eq_bot, hne c hc, or_false] at h
    refine ⟨h, fun hd' ↦ hne d (.inr (.inr hd')) h⟩
  have hrow (c : Fin S.card) (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
      S.rows.row c d = S.rowAt c d := (rowAt_of_mem d.2).symm
  refine ⟨fun d ↦ ?_, fun c ↦ ?_, fun s t hst hg ↦ ?_⟩
  · -- order
    by_cases hd : d = o' ∨ d = r'
    · rw [mixedLabelling_of_donor hd, (hs.grade_eq_two_iff d).mpr (.inr (.inr hd))]
      exact isSelfVisible_gridPoint 2 b
    · rw [mixedLabelling_of_not_donor hd]
      exact (he.orderly d).reduce _
  · -- locality
    by_cases hc2 : S.toCellScheme.grade c = 2
    · have hc4 := (hs.grade_eq_two_iff c).mp hc2
      have hgr (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
          S.toCellScheme.grade d ≤ 2 := hs.grade_le d
      rcases hc4 with hc | hc | hc | hc
      · -- the context cell `o`: the section is `⊤` at the cells read other than at `⊥`
        have hcc : ¬ (c = o' ∨ c = r') := hs.not_donor (.inr (.inr (.inl hc)))
        refine transformsTo_of_eq_bot_iff _ hgr (isSelfVisible_top 2) _ _ fun d ↦ ?_
        rw [mixedLabelling_of_not_donor hcc, collapse_of_le (hctx c (.inr (.inr (.inl hc)))),
          min_top_right]
        split_ifs with hd
        · obtain ⟨h1, h2⟩ := hbotread c (.inl hc) d hd
          rw [mixedLabelling_of_not_donor h2, h1, collapse_bot]
        · have hd' := (hs.rowAt_context c (.inl hc) d).mp (hrow c d ▸ hd)
          rw [mixedLabelling_of_not_donor (hs.not_donor hd'), collapse_of_le (hctx d hd')]
      · -- the context cell `r`
        have hcc : ¬ (c = o' ∨ c = r') := hs.not_donor (.inr (.inr (.inr hc)))
        refine transformsTo_of_eq_bot_iff _ hgr (isSelfVisible_top 2) _ _ fun d ↦ ?_
        rw [mixedLabelling_of_not_donor hcc, collapse_of_le (hctx c (.inr (.inr (.inr hc)))),
          min_top_right]
        split_ifs with hd
        · obtain ⟨h1, h2⟩ := hbotread c (.inr (.inl hc)) d hd
          rw [mixedLabelling_of_not_donor h2, h1, collapse_bot]
        · have hd' := (hs.rowAt_context c (.inr hc) d).mp (hrow c d ▸ hd)
          rw [mixedLabelling_of_not_donor (hs.not_donor hd'), collapse_of_le (hctx d hd')]
      · -- the donor cell `o'`: the section is `ω * b + 2` at the cells read other than at `⊥`
        refine transformsTo_of_eq_bot_iff _ hgr (isSelfVisible_gridPoint 2 b) _ _ fun d ↦ ?_
        rw [mixedLabelling_of_donor (.inl hc)]
        split_ifs with hd
        · obtain ⟨h1, h2⟩ := hbotread c (.inr (.inr (.inl hc))) d hd
          rw [mixedLabelling_of_not_donor h2, h1, collapse_bot, min_eq_left bot_le]
        · have hd' := (hs.rowAt_donor c (.inl hc) d).mp (hrow c d ▸ hd)
          refine min_eq_right ?_
          by_cases hdd : (d : Fin S.card) = o' ∨ (d : Fin S.card) = r'
          · rw [mixedLabelling_of_donor hdd]
          · rw [mixedLabelling_of_not_donor hdd, collapse_of_le (hdon d hd')]
            exact le_top
      · -- the donor cell `r'`
        refine transformsTo_of_eq_bot_iff _ hgr (isSelfVisible_gridPoint 2 b) _ _ fun d ↦ ?_
        rw [mixedLabelling_of_donor (.inr hc)]
        split_ifs with hd
        · obtain ⟨h1, h2⟩ := hbotread c (.inr (.inr (.inr hc))) d hd
          rw [mixedLabelling_of_not_donor h2, h1, collapse_bot, min_eq_left bot_le]
        · have hd' := (hs.rowAt_donor c (.inr hc) d).mp (hrow c d ▸ hd)
          refine min_eq_right ?_
          by_cases hdd : (d : Fin S.card) = o' ∨ (d : Fin S.card) = r'
          · rw [mixedLabelling_of_donor hdd]
          · rw [mixedLabelling_of_not_donor hdd, collapse_of_le (hdon d hd')]
            exact le_top
    · -- a cell of grade at most `1`: the collapse of the locality of `e`
      have hc1 : S.toCellScheme.grade c ≤ 1 := by have := hs.grade_le c; omega
      have hnd (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ 1) : ¬ (d = o' ∨ d = r') :=
        fun h ↦ by rw [(hs.grade_eq_two_iff d).mpr (.inr (.inr h))] at hd; omega
      have hK (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
          S.toCellScheme.grade d ≤ 1 := d.2.2.trans hc1
      convert (he.locality c).collapse (isSuccPrelimit_block b) hK (by omega : 1 < 2) using 1
      funext d
      rw [Function.comp_apply, mixedLabelling_of_not_donor (hnd d (hK d)),
        mixedLabelling_of_not_donor (hnd c hc1)]
      exact ((monotone_reduce _).map_min).symm
  · -- availability
    obtain ⟨u', hu', hle⟩ := he.availability s t hst hg
    by_cases hsd : s = o' ∨ s = r'
    · refine ⟨u', hu', ?_⟩
      rw [mixedLabelling_of_donor hsd]
      by_cases hud : u' = o' ∨ u' = r'
      · rw [mixedLabelling_of_donor hud]
      · rw [mixedLabelling_of_not_donor hud, collapse_of_le ((hb s (.inr (.inr hsd))).trans hle)]
        exact le_top
    · by_cases hud : u' = o' ∨ u' = r'
      · exfalso
        have hgu : S.toCellScheme.grade u' = 2 := (hs.grade_eq_two_iff u').mpr (.inr (.inr hud))
        have hgt : S.toCellScheme.grade t = 2 := by
          rw [← hgu]; exact (congrArg Prod.snd hu').symm
        rcases (hs.grade_eq_two_iff s).mp (hg.trans hgt) with h | h | h | h
        · exact hs.not_scope_subset s u' (.inl h) hud
            (hst.trans (congrArg Prod.fst hu').symm.le)
        · exact hs.not_scope_subset s u' (.inr h) hud
            (hst.trans (congrArg Prod.fst hu').symm.le)
        · exact hsd (.inl h)
        · exact hsd (.inr h)
      · refine ⟨u', hu', ?_⟩
        rw [mixedLabelling_of_not_donor hsd, mixedLabelling_of_not_donor hud]
        exact monotone_reduce _ hle

end IsMixedSite

/-! ### The mixed entry is forced -/

variable {M : ℕ} {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
  {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}

/-- An old cell lies below every new cell of a sheet layer at grade `2` over a site. -/
private theorem old_mem_below_new (hs : S.IsMixedSite y z o r z' o' r') (c : Fin S.card)
    (i : Fin M) : Fin.castAdd M c ∈ (S.sheetLayer 2 ε σ κ hS).toCellScheme.below
      ((S.sheetLayer 2 ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
  rw [appendFullCellsScheme_gradedIndex_natAdd, CellScheme.mem_below,
    appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨subset_univ _, hs.grade_le c⟩

/-- A new cell labelled `⊤` reads every old cell labelled `⊤` other than at `⊥`. -/
private theorem ne_bot_of_eq_top (hs : S.IsMixedSite y z o r z' o' r')
    {q : Fin (S.card + M) → Label.{u}} (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    {i : Fin M} (hi : q (Fin.natAdd S.card i) = ⊤) {c : Fin S.card}
    (hc : q (Fin.castAdd M c) = ⊤) : ε i c ≠ ⊥ := by
  intro h
  have h' := (hq.locality (Fin.natAdd S.card i)).eq_bot (d := ⟨_, old_mem_below_new hs c i⟩)
    (by rw [sheetLayer_row_natAdd, sheetRow_castAdd, h])
  simp only [hc, hi, min_self] at h'
  exact top_ne_bot h'

/-- A catalogue entry other than `⊥` at a cell of grade `2` is a grid point at grade `2`. -/
private theorem exists_eq_gridPoint {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue 2)
    {c : Fin S.card} (hc : S.toCellScheme.grade c = 2) (hne : a c ≠ ⊥) :
    ∃ b ≤ 2 * S.card, a c = gridPoint 2 b := by
  have hv : IsSelfVisible 2 (a c) := hc ▸ (mem_catalogue.mp ha).1.orderly c
  rcases mem_codeGrid.mp (mem_codeGrid_of_mem_catalogue ha c) with h | ⟨b, hb, f, hf, h⟩
  · exact absurd h hne
  · rw [h, isSelfVisible_coe, Label.omega0_mul_add_natCast_mod, Nat.cast_le] at hv
    obtain rfl : f = 2 := le_antisymm hf hv
    exact ⟨b, hb, h⟩

/-- The layer **serves the capped agreements** at grade `k`: every catalogue entry `a` agreeing
with the entry of a new cell `i` capped at a grid point `ω * b + k` at most some value of that entry
is the entry of a new cell `j` whose sheet cap from `i` is at least `ω * b + k`. -/
def ServesAgreements (S : Scheme.{u} n) (k : ℕ) (ε : Fin M → Fin S.card → Label.{u})
    (σ : Fin M → Bool) (κ : (Fin S.card → Label.{u}) → Label.{u}) : Prop :=
  ∀ i, ∀ a ∈ S.catalogue k, ∀ b : ℕ, (∃ x, gridPoint k b ≤ ε i x) →
    (∀ d, min (a d) (gridPoint k b) = min (ε i d) (gridPoint k b)) →
      ∃ j, ε j = a ∧ gridPoint k b ≤ S.sheetCap ε σ κ i j

/-- A layer with every catalogue entry an entry, and caps at least the values of their entries,
serves the capped agreements. -/
theorem servesAgreements_of_le {k : ℕ} (hκ : ∀ i x, ε i x ≤ κ (ε i))
    (hall : ∀ a ∈ S.catalogue k, ∃ j, ε j = a) : S.ServesAgreements k ε σ κ := by
  intro i a ha b ⟨x, hx⟩ _
  obtain ⟨j, hj⟩ := hall a ha
  refine ⟨j, hj, ?_⟩
  rw [sheetCap]
  split_ifs
  exacts [le_top, hx.trans (hκ i x)]

/-- **The leaf-and-marked layer serves the capped agreements** for every set of marks in the
catalogue that is marked-closed for its cap: along a leaf, by the leaf of the entry; along a marked
cell, by the leaf of the entry at a point at most its cap, and above its cap by the marked cell of
the entry, which marked closure puts in the marks. -/
theorem servesAgreements_markedLayer {k : ℕ} {Mk : Finset (Fin S.card → Label.{u})}
    (hcl : MarkedClosed S k Mk κ) :
    S.ServesAgreements k (S.markedEntry k Mk) (markedSheet _ Mk.card) κ := by
  intro i a ha b _ hag
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j, hj, hjs⟩ := exists_leaf_eq (Mk := Mk) ha
    refine ⟨j, hj, ?_⟩
    rw [sheetCap, ite_eq_left (by rw [markedSheet_castAdd, hjs])]
    exact le_top
  | right m =>
    by_cases hle : gridPoint k b ≤ κ (S.markedEntry k Mk (Fin.natAdd _ m))
    · obtain ⟨j, hj, hjs⟩ := exists_leaf_eq (Mk := Mk) ha
      refine ⟨j, hj, ?_⟩
      rw [sheetCap, ite_eq_right (by rw [markedSheet_natAdd, hjs]; decide)]
      exact hle
    · have hmk : S.markedEntry k Mk (Fin.natAdd _ m) ∈ Mk := by
        rw [markedEntry_natAdd]; exact markEntry_mem Mk m
      obtain ⟨j, hj, hjs⟩ := exists_mark_eq (k := k)
        (hcl _ hmk a ha _ (isSelfVisible_gridPoint k b) (isShort_gridPoint k b)
          (WithBot.bot_lt_coe _) hle hag)
      refine ⟨j, hj, ?_⟩
      rw [sheetCap, ite_eq_left (by rw [markedSheet_natAdd, hjs])]
      exact le_top

namespace IsMixedSite

variable (hs : S.IsMixedSite y z o r z' o' r')
include hs

/-- **The mixed entry is forced at the tops.**  In a sheet layer at grade `2` over a site, with
entries in the canonical catalogue and some new cell, serving the capped agreements, every lawful
labelling `⊤` at the four cells of grade `2` labels `⊤` a new cell whose entry reads `o'` and `r'`
strictly below every context cell. -/
theorem exists_top_lt_of_serves (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M)
    (hserve : S.ServesAgreements 2 ε σ κ) {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o' ∨ c = r') → q (Fin.castAdd M c) = ⊤) :
    ∃ j, q (Fin.natAdd S.card j) = ⊤ ∧
      ∀ s, (s = y ∨ s = z ∨ s = o ∨ s = r) → ε j o' < ε j s ∧ ε j r' < ε j s := by
  -- availability from `o` gives a new cell `u` labelled `⊤`
  obtain ⟨u, hu, hle⟩ := hq.availability (Fin.castAdd M o) (Fin.natAdd S.card j₀)
    (by rw [appendFullCellsScheme_scope_natAdd]; exact subset_univ _)
    (by rw [appendFullCellsScheme_grade_castAdd, appendFullCellsScheme_grade_natAdd, hs.grade_o])
  rw [htop o (.inl rfl), top_le_iff] at hle
  rw [appendFullCellsScheme_gradedIndex_natAdd] at hu
  obtain ⟨i, rfl⟩ := exists_natAdd_eq_sheetLayer hu
  set e := ε i with he_def
  obtain ⟨hel, -, hecode⟩ := mem_catalogue.mp (hε i)
  have hne (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o' ∨ c = r') : e c ≠ ⊥ :=
    ne_bot_of_eq_top hs hq hle (htop c hc)
  -- the least value of `e` at the four cells of grade `2`, a grid point `ω * b + 2`
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image ({o, r, o', r'} : Finset (Fin S.card)) e
    ⟨o, by simp⟩
  have hx₀' : x₀ = o ∨ x₀ = r ∨ x₀ = o' ∨ x₀ = r' := by simpa using hx₀
  have hmin' (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o' ∨ c = r') : e x₀ ≤ e c :=
    hmin c (by simpa using hc)
  have hg₀ : S.toCellScheme.grade x₀ = 2 := (hs.grade_eq_two_iff x₀).mpr hx₀'
  obtain ⟨b, hb, hbx⟩ := exists_eq_gridPoint (hε i) hg₀ (hne x₀ hx₀')
  have hgb (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o' ∨ c = r') : gridPoint 2 b ≤ e c :=
    hbx ▸ hmin' c hc
  -- the mixed labelling and its code
  set g := mixedLabelling o' r' e b
  have hg : S.rows.IsLawful g := hs.isLawful_mixedLabelling hel hgb
  have hsplice : S.toCellScheme.splice 2 (fun _ ↦ ⊥) g = g :=
    funext fun d ↦ CellScheme.splice_of_le (hs.grade_le d)
  have hmem : orbitCode 2 g ∈ S.catalogue 2 := by
    have h := orbitCode_splice_bot_mem_catalogue (hg.isLawfulBelow (univ, 2))
    rwa [hsplice] at h
  obtain ⟨hoy, hoz, ho'y, ho'z'⟩ := hs.le_of_isLawful hel
  have hag (d : Fin S.card) : min (g d) (gridPoint 2 b) = min (e d) (gridPoint 2 b) := by
    by_cases hd : d = o' ∨ d = r'
    · rw [show g d = gridPoint 2 b from mixedLabelling_of_donor hd, min_self,
        min_eq_right (hgb d (.inr (.inr hd)))]
    · rw [show g d = Label.collapse _ 2 (e d) from mixedLabelling_of_not_donor hd]
      rcases le_or_gt (gridPoint 2 b) (e d) with h | h
      · rw [collapse_of_le h, min_eq_right h, min_top_left]
      · rw [Label.collapse, reduce_of_lt h]
  have hcode (d : Fin S.card) :
      min (orbitCode 2 g d) (gridPoint 2 b) = min (e d) (gridPoint 2 b) :=
    min_orbitCode_eq (isSelfVisible_gridPoint 2 b) (isShort_gridPoint 2 b) hecode hag d
  -- the cell of the code is labelled `⊤`
  obtain ⟨j, hj, hcap⟩ := hserve i _ hmem b ⟨x₀, hbx.ge⟩ hcode
  have hcross : e x₀ ≤ S.crossHeight 2 ε σ κ i j := by
    rw [show e x₀ = gridPoint 2 b from hbx, crossHeight]
    refine le_min (le_agreementHeight (gridPoint_mem_grid (by omega)) fun d ↦ ?_) hcap
    rw [hj]; exact (hcode d).symm
  have hjtop : q (Fin.natAdd S.card j) = ⊤ :=
    eq_top_natAdd_sheetLayer hq (hg₀.le) hle (htop x₀ hx₀') hcross
  refine ⟨j, hjtop, fun s hsc ↦ ?_⟩
  -- the code keeps the order of the keys: `⊤` at the context cells, `ω * b + 2` at `o'`, `r'`
  have hgs : g s = ⊤ := by
    rw [show g s = Label.collapse _ 2 (e s) from mixedLabelling_of_not_donor (hs.not_donor hsc)]
    refine collapse_of_le ?_
    rcases hsc with rfl | rfl | rfl | rfl
    exacts [(hgb o (.inl rfl)).trans hoy, (hgb o (.inl rfl)).trans hoz, hgb _ (.inl rfl),
      hgb _ (.inr (.inl rfl))]
  have hlt (d : Fin S.card) (hd : d = o' ∨ d = r') : orbitCode 2 g d < orbitCode 2 g s := by
    have hgd : g d = gridPoint 2 b := mixedLabelling_of_donor hd
    refine lt_of_not_ge fun hle' ↦ ?_
    have h1 := monotone_visibilityReplace (k := 2) le_rfl hle'
    rw [visibilityReplace_orbitCode_le_iff (hgd ▸ WithBot.coe_ne_bot) (hgs ▸ top_ne_bot), hgs,
      hgd, visibilityReplace_top, isSelfVisible_gridPoint 2 b, top_le_iff] at h1
    exact ne_top_of_mem_codeGrid (grid_subset_codeGrid 2 b (gridPoint_mem_grid le_rfl)) h1
  rw [hj]
  exact ⟨hlt o' (.inl rfl), hlt r' (.inr rfl)⟩

/-- **The mixed entry is forced at the tops**, for a layer with every catalogue entry an entry and
caps at least the values of their entries. -/
theorem exists_top_lt (hε : ∀ i, ε i ∈ S.catalogue 2) (hκ : ∀ i x, ε i x ≤ κ (ε i))
    (hall : ∀ a ∈ S.catalogue 2, ∃ j, ε j = a) {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o' ∨ c = r') → q (Fin.castAdd M c) = ⊤) :
    ∃ j, q (Fin.natAdd S.card j) = ⊤ ∧
      ∀ s, (s = y ∨ s = z ∨ s = o ∨ s = r) → ε j o' < ε j s ∧ ε j r' < ε j s :=
  hs.exists_top_lt_of_serves hε (hall _ (orbitCode_splice_bot_mem_catalogue (S := S) (k := 2)
    (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (servesAgreements_of_le hκ hall) hq htop

end IsMixedSite

/-! ### Layers of grade one over a site -/

section Append

variable {M : ℕ} {rr : Fin M → Fin (S.card + M) → Label.{u}}
  {h1 : ∀ d, ¬ ((univ : Finset (Fin n)), 1) ≤ S.toCellScheme.gradedIndex d}

/-- An old cell does not read a new cell of full scope. -/
theorem rowAt_appendFullCells_natAdd (c : Fin S.card) (i : Fin M) :
    (S.appendFullCells 1 M rr h1).rowAt (Fin.castAdd M c) (Fin.natAdd S.card i) = ⊥ := by
  refine rowAt_of_notMem fun h ↦ h1 c ?_
  rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd,
    appendFullCellsScheme_gradedIndex_castAdd] at h
  exact h

private theorem natAdd_ne_castAdd (i : Fin M) (x : Fin S.card) :
    Fin.natAdd S.card i ≠ Fin.castAdd M x := fun h ↦ by
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- **A site stays a site after appending cells of full scope and grade `1`.** -/
theorem IsMixedSite.appendFullCells (hs : S.IsMixedSite y z o r z' o' r') :
    (S.appendFullCells 1 M rr h1).IsMixedSite (Fin.castAdd M y) (Fin.castAdd M z)
      (Fin.castAdd M o) (Fin.castAdd M r) (Fin.castAdd M z') (Fin.castAdd M o')
      (Fin.castAdd M r') := by
  have hinj (a b : Fin S.card) : Fin.castAdd M a = Fin.castAdd M b ↔ a = b :=
    (Fin.castAdd_injective S.card M).eq_iff
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ?_, ?_, fun c hc d ↦ ?_, fun c hc d ↦ ?_, ?_, ?_, ?_, ?_,
    fun s t hs' ht' ↦ ?_⟩
  · induction d using Fin.addCases with
    | left d => rw [appendFullCellsScheme_grade_castAdd]; exact hs.grade_le d
    | right i => rw [appendFullCellsScheme_grade_natAdd]; omega
  · induction d using Fin.addCases with
    | left d =>
      rw [appendFullCellsScheme_grade_castAdd, hs.grade_eq_two_iff, hinj, hinj, hinj, hinj]
    | right i =>
      rw [appendFullCellsScheme_grade_natAdd]
      simp only [natAdd_ne_castAdd, OfNat.one_ne_ofNat, or_self]
  · rw [appendFullCellsScheme_grade_castAdd]; exact hs.grade_y
  · rw [appendFullCellsScheme_grade_castAdd]; exact hs.grade_z
  · obtain ⟨c', rfl, hc'⟩ : ∃ c', Fin.castAdd M c' = c ∧ (c' = o ∨ c' = r) := by
      rcases hc with rfl | rfl
      exacts [⟨o, rfl, .inl rfl⟩, ⟨r, rfl, .inr rfl⟩]
    induction d using Fin.addCases with
    | left d => rw [rowAt_appendFullCells_castAdd, hs.rowAt_context c' hc', hinj, hinj, hinj, hinj]
    | right i => simp only [rowAt_appendFullCells_natAdd, ne_eq, not_true_eq_false,
        natAdd_ne_castAdd, or_self]
  · obtain ⟨c', rfl, hc'⟩ : ∃ c', Fin.castAdd M c' = c ∧ (c' = o' ∨ c' = r') := by
      rcases hc with rfl | rfl
      exacts [⟨o', rfl, .inl rfl⟩, ⟨r', rfl, .inr rfl⟩]
    induction d using Fin.addCases with
    | left d => rw [rowAt_appendFullCells_castAdd, hs.rowAt_donor c' hc', hinj, hinj, hinj, hinj]
    | right i => simp only [rowAt_appendFullCells_natAdd, ne_eq, not_true_eq_false,
        natAdd_ne_castAdd, or_self]
  · rw [rowAt_appendFullCells_castAdd, rowAt_appendFullCells_castAdd]; exact hs.rowAt_o_le_y
  · rw [rowAt_appendFullCells_castAdd, rowAt_appendFullCells_castAdd]; exact hs.rowAt_o_le_z
  · rw [rowAt_appendFullCells_castAdd, rowAt_appendFullCells_castAdd]; exact hs.rowAt_o'_le_y
  · rw [rowAt_appendFullCells_castAdd, rowAt_appendFullCells_castAdd]; exact hs.rowAt_o'_le_z'
  · obtain ⟨s', rfl, hs''⟩ : ∃ s', Fin.castAdd M s' = s ∧ (s' = o ∨ s' = r) := by
      rcases hs' with rfl | rfl
      exacts [⟨o, rfl, .inl rfl⟩, ⟨r, rfl, .inr rfl⟩]
    obtain ⟨t', rfl, ht''⟩ : ∃ t', Fin.castAdd M t' = t ∧ (t' = o' ∨ t' = r') := by
      rcases ht' with rfl | rfl
      exacts [⟨o', rfl, .inl rfl⟩, ⟨r', rfl, .inr rfl⟩]
    rw [appendFullCellsScheme_scope_castAdd, appendFullCellsScheme_scope_castAdd]
    exact hs.not_scope_subset s' t' hs'' ht''

end Append

/-- The row of a new cell of a sheet layer at grade `2` over a site at an old cell is its entry. -/
theorem IsMixedSite.rowAt_natAdd_castAdd (hs : S.IsMixedSite y z o r z' o' r') {M : ℕ}
    {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
    {κ : (Fin S.card → Label.{u}) → Label.{u}}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d} (j : Fin M)
    (x : Fin S.card) :
    (S.sheetLayer 2 ε σ κ hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M x) = ε j x := by
  rw [rowAt_of_mem (old_mem_below_new hs x j), sheetLayer_row_natAdd, sheetRow_castAdd]

/-- **No context cell is read as low as `o'` at the tops**: in a layer as in
`Scheme.IsMixedSite.exists_top_lt_of_serves`, no context cell `s` is read at most as `o'` by every
new cell labelled `⊤`. -/
theorem IsMixedSite.not_exists_reading (hs : S.IsMixedSite y z o r z' o' r') {M : ℕ}
    {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
    {κ : (Fin S.card → Label.{u}) → Label.{u}}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M) (hserve : S.ServesAgreements 2 ε σ κ)
    {q : Fin (S.card + M) → Label.{u}} (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o' ∨ c = r') → q (Fin.castAdd M c) = ⊤) :
    ¬ ∃ s, (s = y ∨ s = z ∨ s = o ∨ s = r) ∧ ∀ j, q (Fin.natAdd S.card j) = ⊤ →
      (S.sheetLayer 2 ε σ κ hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M s) ≤
        (S.sheetLayer 2 ε σ κ hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M o') := by
  rintro ⟨s, hsc, hread⟩
  obtain ⟨j, hj, hlt⟩ := hs.exists_top_lt_of_serves hε j₀ hserve hq htop
  have h := hread j hj
  rw [hs.rowAt_natAdd_castAdd, hs.rowAt_natAdd_castAdd] at h
  exact (hlt s hsc).1.not_ge h

/-- `Scheme.IsMixedSite.not_exists_reading` for a layer of cells of full scope whose rows are equal
to sheet rows. -/
theorem IsMixedSite.not_exists_reading_of_eq (hs : S.IsMixedSite y z o r z' o' r') {M : ℕ}
    {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
    {κ : (Fin S.card → Label.{u}) → Label.{u}}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M) (hserve : S.ServesAgreements 2 ε σ κ)
    {rr : Fin M → Fin (S.card + M) → Label.{u}} (hrr : rr = S.sheetRow 2 ε σ κ)
    {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.appendFullCells 2 M rr hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o' ∨ c = r') → q (Fin.castAdd M c) = ⊤) :
    ¬ ∃ s, (s = y ∨ s = z ∨ s = o ∨ s = r) ∧ ∀ j, q (Fin.natAdd S.card j) = ⊤ →
      (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M s) ≤
        (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M o') := by
  subst hrr
  exact hs.not_exists_reading hε j₀ hserve hq htop

/-- **The field rows are the sheet rows with one sheet** of the catalogue entries, at every cap. -/
theorem fieldRow_eq_sheetRow {k : ℕ} (κ : (Fin S.card → Label.{u}) → Label.{u}) :
    (fun i ↦ S.fieldRow k (S.catalogueEntry k i)) =
      S.sheetRow k (S.catalogueEntry k) (fun _ ↦ false) κ := by
  funext i x
  induction x using Fin.addCases with
  | left d => rw [fieldRow_castAdd, sheetRow_castAdd]
  | right j =>
    rw [sheetRow_natAdd, crossHeight_of_eq (σ := fun _ ↦ false) rfl]
    exact Fin.append_right _ _ j

/-- **The canonical field layer is the sheet layer with one sheet** of the catalogue entries, at
every cap. -/
theorem fieldLayer_eq_sheetLayer {k : ℕ}
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d)
    (κ : (Fin S.card → Label.{u}) → Label.{u}) :
    S.fieldLayer k hS = S.sheetLayer k (S.catalogueEntry k) (fun _ ↦ false) κ hS :=
  congrArg (fun rr ↦ S.appendFullCells k _ rr hS) (fieldRow_eq_sheetRow κ)

end Scheme
/-! ### The amalgam of two copies of the input `T` -/

namespace MixedEntry

open SeparationObstruction SeparatedInstance

/-- The cells on `Fin 3` of the amalgam of two copies of `SeparationObstruction.T` over `{0}`:
`y` (`0`, scope `{0}`), the dead cells `e` (`1`, `{1}`) and `e'` (`5`, `{2}`), `z` (`2`) and `z'`
(`6`) of grade `1`, `o`, `r` (`3`, `4`, scope `{0, 1}`) and `o'`, `r'` (`7`, `8`, scope `{0, 2}`) of
grade `2`. -/
def cells : CellScheme (Fin 9) (Fin 3) :=
  ⟨univ, {∅, {0}, {1}, {2}, {0, 1}, {0, 2}},
    ![{0}, {1}, {0, 1}, {0, 1}, {0, 1}, {2}, {0, 2}, {0, 2}, {0, 2}], ![1, 1, 1, 2, 2, 1, 1, 2, 2]⟩

/-- The kinds of row values: `⊥`, `2`, `ω + 2`. -/
noncomputable def kindLabel : Fin 3 → Label.{u} := ![⊥, low, omegaAddTwo]

/-- The kinds of the rows: those of `SeparationObstruction.T` on each copy, `⊥` across the copies;
as there, values at cells not below the reading cell are never read. -/
def rowKind : Fin 9 → Fin 9 → Fin 3 :=
  ![![1, 0, 1, 0, 0, 0, 1, 0, 0], fun _ ↦ 0, ![1, 0, 1, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 2, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 2, 0, 0, 0, 0], fun _ ↦ 0,
    ![1, 0, 0, 0, 0, 0, 1, 0, 0], ![2, 0, 0, 0, 0, 0, 2, 2, 1], ![1, 0, 0, 0, 0, 0, 1, 1, 2]]

/-- The rows (`MixedEntry.rowValue_context`, `MixedEntry.rowValue_donor`). -/
noncomputable def rowValue (s d : Fin 9) : Label.{u} := kindLabel (rowKind s d)

/-- The amalgam, as a scheme on three points. -/
noncomputable abbrev A : Scheme.{u} 3 := ⟨9, cells, ⟨fun s d ↦ rowValue s d.1⟩⟩

/-- The cells `0, 1, 2, 3, 4` of the amalgam carry the rows of `SeparationObstruction.T`. -/
theorem rowValue_context (s d : Fin 5) :
    rowValue.{u} (Fin.castLE (by omega) s) (Fin.castLE (by omega) d) =
      SeparationObstruction.rowValue s d := by
  fin_cases s <;> fin_cases d <;> rfl

/-- The cells `0, 5, 6, 7, 8` of the amalgam carry the rows of `SeparationObstruction.T`. -/
theorem rowValue_donor (s d : Fin 5) :
    rowValue.{u} (![0, 5, 6, 7, 8] s) (![0, 5, 6, 7, 8] d) =
      SeparationObstruction.rowValue s d := by
  fin_cases s <;> fin_cases d <;> rfl

/-- No cell of the amalgam has full scope. -/
theorem not_univ_le (j : ℕ) (d : Fin A.{u}.card) :
    ¬ ((univ : Finset (Fin 3)), j) ≤ A.{u}.toCellScheme.gradedIndex d := fun h ↦ by
  have key : ∀ d : Fin 9, cells.scope d ≠ univ := by decide
  exact key d (univ_subset_iff.mp h.1)

/-- The row of `c` read at `d`. -/
theorem rowAt_A (c d : Fin 9) :
    A.{u}.rowAt c d =
      kindLabel (if cells.gradedIndex d ≤ cells.gradedIndex c then rowKind c d else 0) := by
  by_cases h : cells.gradedIndex d ≤ cells.gradedIndex c
  · rw [Scheme.rowAt_of_mem h, ite_eq_left h]; rfl
  · rw [Scheme.rowAt_of_notMem h, ite_eq_right h]; rfl

/-- A kind is read other than at `⊥` exactly when it is not `0`. -/
theorem kindLabel_ne_bot_iff (k : Fin 3) : kindLabel.{u} k ≠ ⊥ ↔ k ≠ 0 := by
  fin_cases k
  · simp [kindLabel]
  · exact iff_of_true WithBot.coe_ne_bot (by decide)
  · exact iff_of_true WithBot.coe_ne_bot (by decide)

/-- **The amalgam is a site of the mixed labelling**: context `y, z, o, r = 0, 2, 3, 4`, donor
`z', o', r' = 6, 7, 8`. -/
theorem isMixedSite_A : A.{u}.IsMixedSite 0 2 3 4 6 7 8 := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, by decide, by decide, fun c hc d ↦ ?_, fun c hc d ↦ ?_,
    ?_, ?_, ?_, ?_, fun s t hs ht ↦ ?_⟩
  · revert d; decide
  · revert d; decide
  · rw [rowAt_A, kindLabel_ne_bot_iff]
    rcases hc with rfl | rfl <;> revert d <;> decide
  · rw [rowAt_A, kindLabel_ne_bot_iff]
    rcases hc with rfl | rfl <;> revert d <;> decide
  any_goals (rw [rowAt_A, rowAt_A]; exact le_of_eq (congrArg kindLabel (by decide)))
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide

/-! ### The completions at the arity one over the amalgam -/

section Completion

variable {M₁ : ℕ} {rr : Fin M₁ → Fin (A.{u}.card + M₁) → Label.{u}}

/-- The site in any layer of cells of full scope and grade `1` over the amalgam. -/
theorem isMixedSite_appendFullCells :
    (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).IsMixedSite (Fin.castAdd M₁ 0)
      (Fin.castAdd M₁ 2) (Fin.castAdd M₁ 3) (Fin.castAdd M₁ 4) (Fin.castAdd M₁ 6)
      (Fin.castAdd M₁ 7) (Fin.castAdd M₁ 8) :=
  isMixedSite_A.{u}.appendFullCells

/-- **The leaf-and-marked completion does not read `o'` at its tops.**  Over any layer of cells of
full scope and grade `1` over the amalgam (the leaf-and-marked layer with any marks and caps, or
the canonical field layer), in the leaf-and-marked layer at grade `2` with any marks in the
catalogue and any cap for which they are marked-closed (`Scheme.MarkedClosed`; the ceiling cap
with any marks, `Scheme.markedClosed_ceilingCap`), every lawful labelling `⊤` at `o`, `r`, `o'`,
`r'` labels `⊤` a cell of full scope and grade `2` reading `o'` strictly below each of `y`, `z`,
`o`, `r`. -/
theorem not_exists_reading_markedLayer
    (Mk : Finset (Fin (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).card → Label.{u}))
    (hMk : Mk ⊆ (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).catalogue 2)
    {κ : (Fin (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).card → Label.{u}) → Label.{u}}
    (hcl : (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).MarkedClosed 2 Mk κ)
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).markedLayer 2 Mk κ
      hS).rows.IsLawful q)
    (htop : ∀ c : Fin 9, (c = 3 ∨ c = 4 ∨ c = 7 ∨ c = 8) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ¬ ∃ s : Fin 9, (s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).markedLayer 2 Mk κ hS).rowAt
          (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ s)) ≤
      ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).markedLayer 2 Mk κ hS).rowAt
          (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ 7)) := by
  rintro ⟨s, hsc, hread⟩
  refine (isMixedSite_appendFullCells.{u} (M₁ := M₁) (rr := rr)).not_exists_reading
    (Scheme.markedEntry_mem hMk)
    (Scheme.exists_leaf_eq (Mk := Mk) (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_markedLayer hcl) hq (fun c hc ↦ ?_) ⟨Fin.castAdd M₁ s, ?_, hread⟩
  · obtain ⟨c', rfl, hc'⟩ : ∃ c' : Fin 9, Fin.castAdd M₁ c' = c ∧
        (c' = 3 ∨ c' = 4 ∨ c' = 7 ∨ c' = 8) := by
      rcases hc with rfl | rfl | rfl | rfl
      exacts [⟨3, rfl, .inl rfl⟩, ⟨4, rfl, .inr (.inl rfl)⟩, ⟨7, rfl, .inr (.inr (.inl rfl))⟩,
        ⟨8, rfl, .inr (.inr (.inr rfl))⟩]
    exact htop c' hc'
  · rcases hsc with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

/-- **The canonical completion does not read `o'` at its tops**: as
`MixedEntry.not_exists_reading_markedLayer`, for the canonical field layer at grade `2` (the layer
at grade two of `Seed.fieldLayerOne` over its lower layer). -/
theorem not_exists_reading_fieldLayer
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      (A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).fieldLayer 2 hS).rows.IsLawful q)
    (htop : ∀ c : Fin 9, (c = 3 ∨ c = 4 ∨ c = 7 ∨ c = 8) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ¬ ∃ s : Fin 9, (s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).fieldLayer 2 hS).rowAt (Fin.natAdd _ j)
          (Fin.castAdd _ (Fin.castAdd M₁ s)) ≤
      ((A.{u}.appendFullCells 1 M₁ rr (not_univ_le.{u} 1)).fieldLayer 2 hS).rowAt (Fin.natAdd _ j)
          (Fin.castAdd _ (Fin.castAdd M₁ 7)) := by
  rintro ⟨s, hsc, hread⟩
  refine (isMixedSite_appendFullCells.{u} (M₁ := M₁) (rr := rr)).not_exists_reading_of_eq
    (fun i ↦ Scheme.catalogueEntry_mem i)
    (Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_of_le (fun _ _ ↦ le_top) fun a ha ↦ Scheme.exists_catalogueEntry_eq ha)
    (Scheme.fieldRow_eq_sheetRow fun _ ↦ ⊤) hq
    (fun c hc ↦ ?_) ⟨Fin.castAdd M₁ s, ?_, hread⟩
  · obtain ⟨c', rfl, hc'⟩ : ∃ c' : Fin 9, Fin.castAdd M₁ c' = c ∧
        (c' = 3 ∨ c' = 4 ∨ c' = 7 ∨ c' = 8) := by
      rcases hc with rfl | rfl | rfl | rfl
      exacts [⟨3, rfl, .inl rfl⟩, ⟨4, rfl, .inr (.inl rfl)⟩, ⟨7, rfl, .inr (.inr (.inl rfl))⟩,
        ⟨8, rfl, .inr (.inr (.inr rfl))⟩]
    exact htop c' hc'
  · rcases hsc with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

end Completion

end MixedEntry

end VaughtConjecture

end
