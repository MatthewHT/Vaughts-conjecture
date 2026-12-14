-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G2fbf0719f4b32
import AFKBatch.G145c172bfe096
import AFKBatch.G2021fa9b6b506
import AFKBatch.G348036b02106f
import AFKBatch.Gc07a484e1bf61
import VaughtConjecture.Label.StepWitness


-- VaughtConjecture.Continuation.SourceGapSeparationObstruction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapSeparatedInstance

/-!
# Separation through the lost top fails: the separated pinned extension property is false

Roadmap, Layer 3 ((R2) of the table of 3.4); the separated pinned extensions of
`VaughtConjecture.Continuation.SourceGapDetermination`.

**The obstruction.**  Let `D'` be a legal one-point coface of a source-gap context `t'` that
separates the new tops through the lost top `r` at grade `K` (`StageType.SeparatesThrough`), and
let `q` be a lawful labelling of `D'` in which `r` is `⊤` and has grade `K`.  Availability puts `r`
below a cell `u` of graded index `(univ, K)` labelled `⊤`, and `u` reads every new top at least as
`r`, so every new top is `⊤` in `q` (`CellScheme.Rows.IsLawful.label_eq_top_of_row_le`).  Every
lawful labelling of `t'` extends to `D'` (bountifulness at the cap `⊥`,
`StageType.exists_isLawful_extend_of_restrictFace`).  So if `t'` has a lawful labelling with `r` at
`⊤` and a root cell `y` not at `⊤`, and the donor bounds a new top `x` by `y` in every lawful
labelling, no such `D'` exists.  The strict gaps do not prevent this: the owner can be lowered
below `y`, and `r` itself, of full scope and grade `K`, serves availability.

**The input** (`SeparationObstruction.T`, `SeparationObstruction.isLegal_T`).  On two points with
the interval plan, five cells:

| cell     | scope    | grade | row                                                | label |
|----------|----------|-------|----------------------------------------------------|-------|
| 0 (`y`)  | `{0}`    | 1     | `y ↦ 2`                                            | `⊤`   |
| 1 (`e`)  | `{1}`    | 1     | `⊥`                                                | `⊥`   |
| 2 (`z`)  | `univ`   | 1     | `y ↦ 2`, `z ↦ 2`                                   | `⊤`   |
| 3 (`o`)  | `univ`   | 2     | `y ↦ ω + 2`, `z ↦ ω + 2`, `o ↦ ω + 2`, `r ↦ 2`     | `⊤`   |
| 4 (`r`)  | `univ`   | 2     | `y ↦ 2`, `z ↦ 2`, `o ↦ 2`, `r ↦ ω + 2`             | `⊤`   |

(rows read `e` at `⊥`).  It is a legal source-gap context of grade `2` along the root `{0}`, with
lost point `1`, owner `o` and lost top `r` (`SeparationObstruction.isSourceGapContextAt_T`): the
gap at the owner is `visibilityReplace 2 2 2 = 2 < ω + 2`, at the owner and at the retained top
`y`.  The labelling `(2, ⊥, 2, 2, ⊤)` is lawful: `r` at `⊤`, the root top `y` at `2`.  The donor is
`T` itself, a legal one-point coface of its face on `{0}`, with the new top `z`: the row of `z`
reads `y` and `z` alike, so every lawful labelling has `z ≤ y`.

**The result** (compiled in this repository).  No legal one-point coface of `T` with face `T`
along the root followed by the new point separates the new tops through `r` at grade `2`
(`SeparationObstruction.not_exists_separatesThrough`); so the separated pinned extension property
`StageType.HasSeparatedPinnedExtensions α` is false at every stage
(`SeparationObstruction.not_hasSeparatedPinnedExtensions`), with no hypothesis.  The reductions
compiled from it (`Realization.cutoffDetermination_isSourceGapContext`,
`Realization.residualReceiving_of_hasSeparatedPinnedExtensions` and the block-stage forms) are
correct but have a false hypothesis; this says nothing about cutoff determination for source-gap
contexts or about (R2).  Separating through another cell (the owner, or a cell depending on the
donor) is not refuted here.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.SeparationObstruction

open Finset Label CellScheme StageType SeparatedInstance
open scoped Ordinal

/-! ### A two-valued shifter at a grade bound -/

/-- The label `2`, the low row value. -/
noncomputable abbrev low : Label.{u} := ((2 : ℕ) : Label.{u})

theorem low_lt_coe_omega0 : low.{u} < ((ω : Ordinal.{u}) : Label.{u}) := by
  rw [low, natCast_label]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Ordinal.natCast_lt_omega0 2))

theorem not_omegaAddTwo_lt' : ¬ omegaAddTwo.{u} < ((ω : Ordinal.{u}) : Label.{u}) :=
  fun h ↦ (not_lt.mpr le_self_add) (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h))

theorem low_lt_omegaAddTwo : low.{u} < omegaAddTwo.{u} :=
  low_lt_coe_omega0.trans_le (not_lt.mp not_omegaAddTwo_lt')

theorem isSelfVisible_low : IsSelfVisible 2 low.{u} := by simp [low]

theorem isSelfVisible_omegaAddTwo_two : IsSelfVisible 2 omegaAddTwo.{u} :=
  isSelfVisible_coe_add Ordinal.isSuccLimit_omega0.isSuccPrelimit le_rfl

/-- **The two-valued shifter is a witness** with the step suppressor at `K`, for `a ≤ b`
self-visible at `K`. -/
theorem isWitness_twoLevel_step (K : ℕ) {a b : Label.{u}} (ha : IsSelfVisible K a)
    (hb : IsSelfVisible K b) (hab : a ≤ b) : IsWitness (stepSuppressor K) (twoLevel a b) where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := by simp [twoLevel, WithBot.bot_lt_coe]
  monotone := by
    intro x y hxy
    simp only [twoLevel]
    by_cases hy : y < ((ω : Ordinal.{u}) : Label.{u})
    · rw [ite_eq_left (hxy.trans_lt hy), ite_eq_left hy]
      by_cases hx0 : x = ⊥
      · rw [ite_eq_left hx0]
        exact bot_le
      · rw [ite_eq_right hx0,
          ite_eq_right (show ¬ y = ⊥ from fun h ↦ hx0 (le_bot_iff.mp (h ▸ hxy)))]
    · rw [ite_eq_right hy]
      split_ifs <;> first | exact bot_le | exact hab | exact le_rfl
  visibilityReplace_comm x k hx i hi := by
    have hinv : twoLevel a b (visibilityReplace k i x) = twoLevel a b x := by
      simp only [twoLevel, Label.visibilityReplace_lt_iff Ordinal.isSuccLimit_omega0.isSuccPrelimit,
        visibilityReplace_eq_bot_iff]
    rw [hinv]
    have hsv : IsSelfVisible K (twoLevel a b x) := by
      simp only [twoLevel]
      split_ifs
      exacts [isSelfVisible_bot _, ha, hb]
    by_cases hk : k ≤ K
    · exact ((hsv.mono hk).visibilityReplace_eq i).symm
    · rw [stepSuppressor_of_lt (by omega), le_bot_iff] at hx
      rw [hx, visibilityReplace_bot]

/-- Rows of grade at most `K` with values `⊥`, `2`, `ω + 2` transform to sections with values
`⊥`, `a`, `b` at the same cells. -/
theorem transformsTo_twoLevel_step {E : Type*} {grade : E → ℕ} {K : ℕ} (hg : ∀ d, grade d ≤ K)
    {r t : E → Label.{u}} {a b : Label.{u}} (ha : IsSelfVisible K a) (hb : IsSelfVisible K b)
    (hab : a ≤ b)
    (h : ∀ d, (r d = ⊥ ∧ t d = ⊥) ∨ (r d = low ∧ t d = a) ∨ (r d = omegaAddTwo ∧ t d = b)) :
    TransformsTo grade r t :=
  ⟨_, _, isWitness_twoLevel_step K ha hb hab, fun d ↦ by
    rw [stepSuppressor_of_le (hg d), min_top_right]
    rcases h d with ⟨hr, ht⟩ | ⟨hr, ht⟩ | ⟨hr, ht⟩ <;> rw [hr, ht, twoLevel]
    · simp [WithBot.bot_lt_coe]
    · rw [ite_eq_left low_lt_coe_omega0, ite_eq_right (by simp [low])]
    · rw [ite_eq_right not_omegaAddTwo_lt']⟩

/-! ### The input -/

/-- The cells on `Fin 2`, with faces the intervals: `y` (`0`) of scope `{0}`, the dead cell `e`
(`1`) of scope `{1}`, `z` (`2`) of scope `univ`, all of grade `1`, and `o` (`3`), `r` (`4`) of
scope `univ` and grade `2`. -/
def cells : CellScheme (Fin 5) (Fin 2) :=
  ⟨univ, Geometry.intervalPlan univ, ![{0}, {1}, univ, univ, univ], ![1, 1, 1, 2, 2]⟩

/-- The rows: `y` and `z` read `y`, `z` at `2`; `o` reads `y`, `z`, `o` at `ω + 2` and `r` at `2`;
`r` reads `y`, `z`, `o` at `2` and `r` at `ω + 2`; every row reads `e` at `⊥`, and `e` reads `⊥`.
Entries at cells not below the reading cell are never read. -/
noncomputable def rowValue : Fin 5 → Fin 5 → Label.{u} :=
  ![![low, ⊥, low, ⊥, ⊥], fun _ ↦ ⊥, ![low, ⊥, low, ⊥, ⊥],
    ![omegaAddTwo, ⊥, omegaAddTwo, omegaAddTwo, low], ![low, ⊥, low, low, omegaAddTwo]]

/-- The scheme on two points. -/
noncomputable abbrev S : Scheme.{u} 2 := ⟨5, cells, ⟨fun s d ↦ rowValue s d.1⟩⟩

/-- The labelling `(v, ⊥, v, w, s)`. -/
noncomputable def lab (v w s : Label.{u}) : Fin 5 → Label.{u} := ![v, ⊥, v, w, s]

/-- **Lawful sections**: `(v, ⊥, v, w, s)` is lawful when `v` is self-visible at `1`, `w` and `s`
at `2`, `w ≤ v`, and `min v s = min w s`. -/
theorem isLawful_lab {v w s : Label.{u}} (hv : IsSelfVisible 1 v) (hw : IsSelfVisible 2 w)
    (hs : IsSelfVisible 2 s) (hwv : w ≤ v) (hvs : min v s = min w s) :
    S.{u}.rows.IsLawful (lab v w s) where
  orderly d := by
    fin_cases d
    exacts [hv, isSelfVisible_bot _, hv, hw, hs]
  locality c := by
    have hg : ∀ (c : Fin 5) (d : cells.below (cells.gradedIndex c)),
        cells.grade d ≤ cells.grade c :=
      fun c d ↦ d.2.2
    fin_cases c
    · -- `y`: the row reads `y` at `2`; the section is `v` there
      refine transformsTo_twoLevel_step (K := 1) (fun d ↦ hg 0 d) hv hv le_rfl fun ⟨d, hd⟩ ↦ ?_
      have hd' : cells.gradedIndex d ≤ cells.gradedIndex 0 := hd
      fin_cases d <;> first | exact absurd hd' (by decide) | simp [lab, rowValue]
    · convert TransformsTo.bot _ _ using 1
      funext d
      -- the transformed section at the dead cell `e`
      change min _ (lab v w s 1) = ⊥
      simp [lab]
    · -- `z`: the row reads `y`, `z` at `2`; the section is `v` there
      refine transformsTo_twoLevel_step (K := 1) (fun d ↦ hg 2 d) hv hv le_rfl fun ⟨d, hd⟩ ↦ ?_
      have hd' : cells.gradedIndex d ≤ cells.gradedIndex 2 := hd
      fin_cases d <;> first | exact absurd hd' (by decide) | simp [lab, rowValue]
    · -- `o`: the section capped at `w` is `w` at `y`, `z`, `o` and `min s w` at `r`
      refine transformsTo_twoLevel_step (K := 2) (fun d ↦ hg 3 d) (hs.min hw) hw
        (min_le_right _ _) fun ⟨d, hd⟩ ↦ ?_
      fin_cases d <;> simp [lab, rowValue, min_eq_right hwv]
    · -- `r`: the section capped at `s` is `min w s` at `y`, `z`, `o` and `s` at `r`
      refine transformsTo_twoLevel_step (K := 2) (fun d ↦ hg 4 d) (hw.min hs) hs
        (min_le_right _ _) fun ⟨d, hd⟩ ↦ ?_
      fin_cases d <;> simp [lab, rowValue, hvs]
  availability c t hct hg := by
    have key : ∀ c t : Fin 5, cells.scope c ⊆ cells.scope t → cells.grade c = cells.grade t →
        cells.gradedIndex c = cells.gradedIndex t ∨ (t = 2 ∧ (c = 0 ∨ c = 1)) := by decide
    rcases key c t hct hg with h | ⟨rfl, rfl | rfl⟩
    · exact ⟨c, h, le_rfl⟩
    · exact ⟨2, rfl, le_rfl⟩
    · exact ⟨2, rfl, bot_le⟩

/-- **Lawful sections below `(univ, 1)`**, necessary conditions: `e` is `⊥` and `z` equals `y`
(`z` reads `y` as itself, and `y` lies below `z`). -/
private theorem conditions_univ_one {w : Fin 5 → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun d ↦ w d)) :
    w 1 = ⊥ ∧ w 0 = w 2 := by
  obtain ⟨-, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  have m : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 → cells.gradedIndex i ≤ ((univ : Finset (Fin 2)), 1)
    := by decide
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have := (hl 1 (m 1 (by decide))).eq_bot (d := ⟨1, CellScheme.mem_below_gradedIndex _ 1⟩) rfl
    simpa using this
  · obtain ⟨u, hu, hle⟩ := ha 0 2 (m 2 (by decide)) (by decide) rfl
    have : ∀ u : Fin 5, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
    rwa [this u hu] at hle
  · have := (hl 2 (m 2 (by decide))).le_of_le (d := ⟨2, CellScheme.mem_below_gradedIndex _ 2⟩)
      (d' := ⟨0, show cells.gradedIndex 0 ≤ cells.gradedIndex 2 by decide⟩) le_rfl le_rfl
    simpa using this

/-- **The capped lift from `({0}, 1)` to `(univ, 1)`**: the prescription `v` at `y` lifts to
`(v, ⊥, v, ⊥, ⊥)`. -/
private theorem cappedLift_zero
    (h : (({0} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨hq1, hq02⟩ := conditions_univ_one (CellScheme.Rows.isLawfulBelow_extendBot.mpr hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have m0 : cells.gradedIndex 0 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  set v := p ⟨0, m0⟩
  have hv : IsSelfVisible 1 v := hp.orderly ⟨0, m0⟩
  have hc0 : min (wq 0) c = min v c := by
    have := hpq ⟨0, m0⟩; rwa [hqw] at this
  refine ⟨fun d ↦ lab v ⊥ ⊥ d, CellScheme.Rows.IsLawful.isLawfulBelow
    (isLawful_lab hv (isSelfVisible_bot _) (isSelfVisible_bot _) bot_le (by simp)) _,
    fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · exact hc0.symm
    · -- the lift at `e` is `⊥`
      change min ⊥ c = min (wq 1) c
      rw [hq1]
    · -- the lift at `z` is the prescription at `y`
      change min v c = min (wq 2) c
      rw [← hq02, hc0]
    · exact absurd hd' (by decide)
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 5, cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) → d = 0 := by
      decide
    obtain rfl := key d hd'
    rfl

/-- **The capped lift from `({1}, 1)` to `(univ, 1)`**: the cell `e` is `⊥` in every lawful
labelling, so the ambient labelling is a lift. -/
private theorem cappedLift_one
    (h : (({1} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦
    ⟨q, hq, fun _ ↦ rfl, fun ⟨d, hd⟩ ↦ ?_⟩
  have hd' : cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) := hd
  have key : ∀ d : Fin 5, cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) → d = 1 := by
    decide
  obtain rfl := key d hd'
  have hq1 := (conditions_univ_one (CellScheme.Rows.isLawfulBelow_extendBot.mpr hq)).1
  rw [CellScheme.Rows.extendBot_of_mem q
    (show cells.gradedIndex 1 ≤ ((univ : Finset (Fin 2)), 1) by decide)] at hq1
  have hp1 : p ⟨1, hd⟩ = ⊥ := by
    have := (hp.locality ⟨1, hd⟩).eq_bot (d := ⟨⟨1, hd⟩,
      le_refl ((S.{u}.toCellScheme.reindex Subtype.val).gradedIndex ⟨1, hd⟩)⟩) rfl
    simpa using this
  rw [hp1]
  exact hq1

/-- **The scheme is legal.** -/
theorem isLegal_S : S.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ by
    have key : ∀ d : Fin 5, cells.scope d ∈ cells.faces ∧ 0 < cells.grade d ∧
        cells.grade d ≤ #(cells.scope d) := by decide
    exact key d⟩⟩
  isCoded s t := by
    have key : ∀ s d : Fin 5, rowValue.{u} s d = ⊥ ∨ rowValue.{u} s d = low ∨
        rowValue.{u} s d = omegaAddTwo := by
      intro s d
      fin_cases s <;> fin_cases d <;> simp [rowValue]
    -- the rows of `S` are `rowValue`
    change rowValue s t.1 < _
    rcases key s t.1 with h | h | h <;> rw [h]
    · exact WithBot.bot_lt_coe _
    · exact natCast_label_lt_omega0_sq 2
    · exact lt_omega0_sq_iff.mpr (.inr ⟨1, 2, by simp [omegaAddTwo]⟩)
  isConsistent c := by
    have key : ∀ c : Fin 5, c = 1 ∨ ∃ v w s' : Label.{u},
        (∀ d, rowValue c d = lab v w s' d) ∧ S.{u}.rows.IsLawful (lab v w s') := by
      have hl0 := isLawful_lab (v := low.{u}) (w := ⊥) (s := ⊥)
        (isSelfVisible_low.mono (by omega)) (isSelfVisible_bot _) (isSelfVisible_bot _) bot_le
        (by simp)
      intro c
      fin_cases c
      · exact .inr ⟨low, ⊥, ⊥, fun d ↦ by fin_cases d <;> rfl, hl0⟩
      · exact .inl rfl
      · exact .inr ⟨low, ⊥, ⊥, fun d ↦ by fin_cases d <;> rfl, hl0⟩
      · exact .inr ⟨omegaAddTwo, omegaAddTwo, low, fun d ↦ by fin_cases d <;> rfl,
          isLawful_lab (isSelfVisible_omegaAddTwo_two.mono (by omega))
            isSelfVisible_omegaAddTwo_two isSelfVisible_low le_rfl rfl⟩
      · exact .inr ⟨low, low, omegaAddTwo, fun d ↦ by fin_cases d <;> rfl,
          isLawful_lab (isSelfVisible_low.mono (by omega)) isSelfVisible_low
            isSelfVisible_omegaAddTwo_two le_rfl rfl⟩
    -- consistency at `c` is lawfulness of its row below its graded index
    change S.{u}.rows.IsLawfulBelow (cells.gradedIndex c) (S.{u}.rows.row c)
    rcases key c with hc | ⟨v, w, s', he, hl⟩
    · have : S.{u}.rows.row c = fun _ ↦ ⊥ := by
        funext d
        -- the row of `c` is `rowValue c`
        change rowValue c d.1 = ⊥
        have h1 : ∀ c' : Fin 5, c' = 1 → ∀ d', rowValue.{u} c' d' = ⊥ := by
          rintro c' rfl d'
          rfl
        exact h1 c hc d.1
      rw [this]
      exact CellScheme.Rows.isLawfulBelow_const_bot _
    · have : S.{u}.rows.row c = fun d ↦ lab v w s' d.1 := funext fun d ↦ he d.1
      rw [this]
      exact CellScheme.Rows.IsLawful.isLawfulBelow hl _
  isBountiful := by
    refine CellScheme.Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
    obtain ⟨B, j⟩ := X
    obtain ⟨C, k⟩ := Y
    obtain ⟨-, hj0, hjB⟩ := hX
    obtain ⟨hBC, -⟩ := h
    have key : ∀ B C : Finset (Fin 2), B ⊆ C → B ≠ ∅ →
        B = C ∨ (B = {0} ∧ C = Finset.univ) ∨ (B = {1} ∧ C = Finset.univ) := by decide
    have hB : B ≠ ∅ := by
      rintro rfl
      simp at hjB
      omega
    rcases key B C hBC hB with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact CellScheme.Rows.cappedLift_of_fst_eq _ rfl
    · obtain rfl : j = 1 := by simp at hjB; omega
      exact cappedLift_zero _
    · obtain rfl : j = 1 := by simp at hjB; omega
      exact cappedLift_one _
  isComplete X hX := by
    obtain ⟨B, j⟩ := X
    obtain ⟨-, hj0, hjB⟩ := hX
    have hj2 : j ≤ 2 := hjB.trans (by simpa using card_le_univ B)
    have key : ∀ B : Finset (Fin 2), ∀ j : Fin 3, 0 < (j : ℕ) → (j : ℕ) ≤ #B →
        ∃ d : Fin 5, cells.gradedIndex d = (B, (j : ℕ)) := by decide
    exact key B ⟨j, by omega⟩ hj0 hjB

/-! ### The context -/

/-- **The input**: the scheme `S` labelled `⊤` at `y`, `z`, `o`, `r` and `⊥` at the dead cell. -/
noncomputable def T (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S
  label := lab ⊤ ⊤ ⊤
  isWellFormed := isLegal_S.isWellFormed
  isCoded := isLegal_S.isCoded
  isLawful := isLawful_lab (isSelfVisible_top 1) (isSelfVisible_top 2) (isSelfVisible_top 2)
    le_rfl rfl
  atStage d := by fin_cases d <;> simp [lab]

/-- The cells of the input, by their index. -/
abbrev cellT (α : Ordinal.{u}) (i : Fin 5) : Fin (T α).card := i

/-- **The input is legal.** -/
theorem isLegal_T (α : Ordinal.{u}) : (T α).IsLegal := isLegal_S

/-- In every lawful labelling of the input, `z` is at most `y`: the row of `z` reads both alike. -/
theorem le_of_isLawful {α : Ordinal.{u}} {P : Fin (T α).card → Label.{u}}
    (hP : (T α).rows.IsLawful P) : P (cellT α 2) ≤ P (cellT α 0) := by
  have := (hP.locality (cellT α 2)).le_of_le
    (d := ⟨cellT α 2, CellScheme.mem_below_gradedIndex _ _⟩)
    (d' := ⟨cellT α 0, show cells.gradedIndex 0 ≤ cells.gradedIndex 2 by decide⟩) le_rfl le_rfl
  simpa using this

/-- **The input is a source-gap context** of grade `2` along the root `{0}`, with lost point `1`,
owner `o` and lost top `r`. -/
theorem isSourceGapContextAt_T (α : Ordinal.{u}) :
    (T α).IsSourceGapContextAt 2 (Fin.castSuccEmb : Fin 1 ↪ Fin 2) 1 (cellT α 3) (cellT α 4) where
  notMem_range := fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi
  topGrade_eq := le_antisymm (topGrade_le_iff.mpr fun d _ ↦ (T α).grade_le d)
    (grade_le_topGrade (t := T α) (d := cellT α 3) rfl :)
  scope_owner := rfl
  grade_owner := rfl
  label_owner := rfl
  label_lost := rfl
  mem_scope_lost := mem_univ _
  gap_owner := by
    rw [Scheme.rowAt_of_mem (show cells.gradedIndex 4 ≤ cells.gradedIndex 3 by decide),
      Scheme.rowAt_of_mem (show cells.gradedIndex 3 ≤ cells.gradedIndex 3 from le_rfl)]
    -- the row of `o` reads `r` at `2` and `o` at `ω + 2`
    change visibilityReplace 2 2 low < omegaAddTwo
    simpa [low] using low_lt_omegaAddTwo.{u}
  gap_retained a ha hla := by
    have key : ∀ a : Fin 5, 1 ∉ cells.scope a → a = 0 ∨ a = 1 := by decide
    rcases key a hla with rfl | rfl
    · -- the cell `0` is `y`
      change visibilityReplace 2 2 ((T α).rowAt (cellT α 3) (cellT α 4)) <
        (T α).rowAt (cellT α 3) (cellT α 0)
      rw [Scheme.rowAt_of_mem (show cells.gradedIndex 4 ≤ cells.gradedIndex 3 by decide),
        Scheme.rowAt_of_mem (show cells.gradedIndex 0 ≤ cells.gradedIndex 3 by decide)]
      -- the row of `o` reads `r` at `2` and `y` at `ω + 2`
      change visibilityReplace 2 2 low < omegaAddTwo
      simpa [low] using low_lt_omegaAddTwo.{u}
    · exact absurd ha (by simp [T, lab])

/-! ### The obstruction -/

/-- **No legal one-point coface of the input with face the input along the root `{0}` followed by
the new point separates the new tops through the lost top `r` at grade `2`.**  The lawful
labelling `(2, ⊥, 2, 2, ⊤)` of the input extends to such a coface; its face along the root followed
by the new point keeps the new top `z` at most `y`, which is `2`; but `r` is `⊤` of grade `2`, so a
cell of graded index `(univ, 2)` is `⊤`, and it reads `z` at least as `r`, so `z` is `⊤`. -/
theorem not_exists_separatesThrough (α : Ordinal.{u}) :
    ¬ ∃ (D' : StageType.{u} α 3) (hD' : D' ∈ (T α).cofaces),
      restrictFace (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) D' = some (T α) ∧
        SeparatesThrough hD'.2 (Fin.castSuccEmb : Fin 1 ↪ Fin 2) 2 (cellT α 4) := by
  rintro ⟨D', ⟨hD'l, h₁⟩, h₂, hsep⟩
  -- the lawful labelling `(2, ⊥, 2, 2, ⊤)` of the input, extended to `D'`
  have hA : (T α).rows.IsLawful (lab low low ⊤) :=
    isLawful_lab (isSelfVisible_low.mono (by omega)) isSelfVisible_low (isSelfVisible_top 2)
      le_rfl rfl
  obtain ⟨q, hq, hqA⟩ := exists_isLawful_extend_of_restrictFace hD'l h₁ hA
  -- the donor face keeps `z` at most `y`
  have hzy := le_of_isLawful (isLawful_comp_faceCell h₂ hq)
  -- the cell `y` of the donor face is the cell `y` of the context face
  have hy : faceCell h₂ (cellT α 0) = faceCell h₁ (cellT α 0) := by
    have hsc : D'.toCellScheme.scope (faceCell h₂ (cellT α 0)) =
        (cells.scope 0).map (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) :=
      scope_faceCell h₂ _
    obtain ⟨z, hz⟩ := exists_faceCell_eq_of_last_notMem h₁ (s := faceCell h₂ (cellT α 0)) (by
      rw [hsc]
      decide)
    have hsz : (cells.scope z).map (Fin.castSuccEmb : Fin 2 ↪ Fin 3) =
        (cells.scope 0).map (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) := by
      rw [← hsc, ← hz, scope_faceCell]
      rfl
    have key : ∀ z : Fin 5, (cells.scope z).map (Fin.castSuccEmb : Fin 2 ↪ Fin 3) =
        (cells.scope 0).map (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) → z = 0 := by
      decide
    rw [← hz, key z hsz]
  rw [hy, hqA] at hzy
  -- the lost top is `⊤` in `q`, so a cell of graded index `(univ, 2)` is `⊤`
  have hr : q (faceCell h₁ (cellT α 4)) = ⊤ := hqA _
  obtain ⟨u₀, hu₀⟩ := (isLegal_iff.mp hD'l).2.2 (univ, 2)
    ⟨D'.univ_mem_faces, by omega, by simp⟩
  obtain ⟨u, hu, hqu⟩ := hq.availability (faceCell h₁ (cellT α 4)) u₀
    (by rw [show D'.toCellScheme.scope u₀ = univ from congrArg Prod.fst hu₀]
        exact subset_univ _)
    (by rw [grade_faceCell, show D'.toCellScheme.grade u₀ = 2 from congrArg Prod.snd hu₀]; rfl)
  rw [hu₀] at hu
  rw [hr, top_le_iff] at hqu
  -- the new top `z` of the donor face
  set x := faceCell h₂ (cellT α 2)
  have hx : x ∈ D'.visibleCells (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) :=
    D'.toScheme.faceCell_mem_visibleCells _ _
  have hxl : Fin.last 2 ∈ D'.toCellScheme.scope x := by
    rw [scope_faceCell, mem_map]
    exact ⟨Fin.last 1, mem_univ _, extendByLast_last _⟩
  have hxt : D'.label x = ⊤ := (label_faceCell h₂ _).trans rfl
  have hread := hsep x hx hxl hxt u hu
  have hmem {c : Fin D'.card} (hc : D'.toCellScheme.grade c ≤ 2) :
      c ∈ D'.toCellScheme.below (D'.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, hc⟩
  have hgr : D'.toCellScheme.grade (faceCell h₁ (cellT α 4)) ≤ 2 := by
    rw [grade_faceCell]; exact le_rfl
  have hgx : D'.toCellScheme.grade x ≤ 2 := by
    rw [grade_faceCell]; exact (by decide : (1 : ℕ) ≤ 2)
  rw [Scheme.rowAt_of_mem (hmem hgr), Scheme.rowAt_of_mem (hmem hgx)] at hread
  have hxtop := hq.label_eq_top_of_row_le (s := ⟨_, hmem hgr⟩) (x := ⟨x, hmem hgx⟩) hqu hr hread
  rw [hxtop] at hzy
  exact (low_lt_omegaAddTwo.trans_le le_top).ne (top_le_iff.mp hzy)

/-- **The separated pinned extension property is false at every stage**: at the input `T α`,
along the root `{0}`, with the donor `T α` itself (a legal one-point coface of its face on `{0}`,
of top grade `2`), no separating coface exists. -/
theorem not_hasSeparatedPinnedExtensions (α : Ordinal.{u}) :
    ¬ HasSeparatedPinnedExtensions α := fun hsep ↦ by
  have hf : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (T α).toCellScheme.faces := by
    -- the faces of the input are the interval plan
    change _ ∈ Geometry.intervalPlan univ
    decide
  have ht : restrictFace Fin.castSuccEmb (T α) = some ((T α).comap _ hf) :=
    restrictFace_of_mem _ _ hf
  obtain ⟨D', hD', hD'd, hsp⟩ := hsep (T α) _ _ _ _ (isLegal_T α) (isSourceGapContextAt_T α) _ ht
    (T α) ⟨isLegal_T α, ht⟩ (topGrade_le_iff.mpr fun d _ ↦ (T α).grade_le d)
  exact not_exists_separatesThrough α ⟨D', hD', hD'd, hsp⟩

end VaughtConjecture.SeparationObstruction

end

-- VaughtConjecture.Continuation.SourceGapLowProvision
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapSeparationObstruction
-- import VaughtConjecture.Extension.CanonicalCode

/-!
# The LOW lift provisions at the twisted seed

Roadmap, Layer 3 ((R2) of the table of 3.4); the go/no-go test of bountifulness of the completion at
the arity one with its catalogue at the grade `2` restricted to LOW-admitted entries, at the seed of
the input `SeparationObstruction.T α` with the twisted donor (`TwistedDonor.seedU`, in
`VaughtConjecture.Continuation.SourceGapTwistedEntry`).

The lift of an admitted layer from a coatom into `(univ, k)` holds under two **lift provisions** (at
the cap `⊥` and at the positive caps): every boundary labelling lawful below the coatom, agreeing
with an admitted profile capped at `h`, agrees below the coatom with a profile lawful on the cut,
agreeing with the admitted profile capped at `h` and admitted.  At this seed the profiles are pairs
of labellings of the two faces sharing the root `y`, and the provisions are statements about such
pairs.

* **The lawful labellings of the input** (`SeparationObstruction.eq_lab_of_isLawful`): exactly the
  labellings `(v, ⊥, v, w, s)` with `w ≤ v` and `min v s = min w s` (the converse of
  `SeparationObstruction.isLawful_lab`).
* **The LOW clause at the seed** (`SeparationObstruction.LowVia L R`), in partner form with **the
  owner `o` as the partner**: if `max e' r' < o` then `max o frontier ≤ z'` and `≤ o'`; it reads
  `o'` and `z'` against `o` (`SeparationObstruction.lowVia_iff`).
* **The provision from the donor coatom** (`SeparationObstruction.capProvision_donor`), at every cap
  `h` self-visible at `2`, `⊥` included: an admitted pair `(L, R)` and a lawful donor face `f`
  agreeing with `R` capped at `h` are served by the context face `L` capped at `h` at `o` and `r`
  (with the root of `f`), lawful, agreeing with `L` capped at `h`, and admitted with `f`.  This is
  the lift at which the full-catalogue completion used the twisted entry (context `⊤`, `o'`
  lowered): the admitted replacement lowers `o` and `r` with `o'`.
* **The provision from the context coatom** (`SeparationObstruction.capProvision_context`): a lawful
  context face `f` agreeing with `L` capped at `h` is served by the donor face of `R` when its `o'`
  is below `h` (the admission of `(L, R)` and the strict gap at the donor root force `f o = o`
  there), and otherwise by the donor face with `o'` raised to `max h (f o)`.

**The self seed** (the input with itself; `SeparationObstruction.LowViaSelf`: the designated tops
`z'`, `o'`, `r'`, the designated cell below the top `e'`, the partner the owner): the mixed state
(the context at `⊤`, `o'` and `r'` below `⊤`) is not admitted
(`SeparationObstruction.not_lowViaSelf_mixed`), the actual state is
(`SeparationObstruction.lowViaSelf_T`), and both provisions hold at every cap self-visible at `2`
(`SeparationObstruction.capProvisionSelf_donor`, `SeparationObstruction.capProvisionSelf_context`).

**Status.**  Go at the level of the states: at both seeds no boundary labelling fails a LOW
provision, from either coatom, at any cap.  Not compiled here: the gluing of the two faces into a
profile of the amalgam (lawfulness on the cut), the transfer of the admission to the orbit code of
the profile (`SourceGapRequests.AdmitsLowVia.code`, with every designated
cell, the owner, the lost top and the partner of grade at most `2`), and the admitted layer at the
arity one itself (the admitted-lift theorem is stated for the levels of the
profile tower).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.SeparationObstruction

open Finset Label CellScheme SeparatedInstance

/-! ### The lawful labellings of the input -/

/-- **The lawful labellings of the input are the labellings `(v, ⊥, v, w, s)`** with `w ≤ v` and
`min v s = min w s` (the converse of `SeparationObstruction.isLawful_lab`): `e` is `⊥` (its row is
`⊥` at itself), `z` is `y` (the row of `z` reads both alike, and `y` lies below the only cell of the
graded index of `z`), `o ≤ y` (the row of `o`), and `min y r = min o r` (the row of `r` reads `y`
and `o` alike, and `r` is at most the suppressor at the grade `2`). -/
theorem eq_lab_of_isLawful {P : Fin 5 → Label.{u}} (hP : S.{u}.rows.IsLawful P) :
    P = lab (P 0) (P 3) (P 4) ∧ P 3 ≤ P 0 ∧ min (P 0) (P 4) = min (P 3) (P 4) := by
  have hmem (c d : Fin 5) (h : cells.gradedIndex d ≤ cells.gradedIndex c) :
      d ∈ cells.below (cells.gradedIndex c) := h
  -- `e` is `⊥`
  have h1 : P 1 = ⊥ := hP.eq_bot_of_row_self_eq_bot 1 rfl
  -- `z` is `y`
  have hzy : P 2 ≤ P 0 := by
    have := (hP.locality 2).le_of_le (d := ⟨2, hmem 2 2 le_rfl⟩) (d' := ⟨0, hmem 2 0 (by decide)⟩)
      le_rfl le_rfl
    simpa using this
  have hyz : P 0 ≤ P 2 := by
    obtain ⟨u, hu, hle⟩ := hP.availability 0 2 (by decide) rfl
    have key : ∀ u : Fin 5, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
    rwa [key u hu] at hle
  -- `o ≤ y`
  have hoy : P 3 ≤ P 0 := by
    have := (hP.locality 3).le_of_le (d := ⟨3, hmem 3 3 le_rfl⟩) (d' := ⟨0, hmem 3 0 (by decide)⟩)
      le_rfl (show cells.grade 0 ≤ cells.grade 3 by decide)
    simp only [min_self] at this
    exact this.trans (min_le_left _ _)
  -- `min y r = min o r`
  have hyr : min (P 0) (P 4) = min (P 3) (P 4) := by
    obtain ⟨g, σ, hw, he⟩ := hP.locality 4
    have e0 := he ⟨0, hmem 4 0 (by decide)⟩
    have e3 := he ⟨3, hmem 4 3 (by decide)⟩
    have e4 := he ⟨4, hmem 4 4 le_rfl⟩
    simp only [min_self] at e0 e3 e4
    change min (P 0) (P 4) = min (σ low) (g 1) at e0
    change min (P 3) (P 4) = min (σ low) (g 2) at e3
    change P 4 = min (σ omegaAddTwo) (g 2) at e4
    refine le_antisymm ?_ (min_le_min_right _ hoy)
    rw [e3]
    refine le_min ?_ ?_
    · rw [e0]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (by rw [e4]; exact min_le_right _ _)
  refine ⟨funext fun d ↦ ?_, hoy, hyr⟩
  fin_cases d
  · rfl
  · exact h1
  · exact le_antisymm hzy hyz
  · rfl
  · rfl

/-! ### The LOW clause at the twisted seed, read on the two faces -/

/-- **The LOW clause at the seed in partner form**, read on the two faces: `L` the labelling of the
context face, `R` that of the donor face (both labellings of the scheme of the input, sharing the
root cell `y`).  The owner is the cell `o` (`3`) of `L`, the lost top the cell `r` (`4`) of `L`,
`K = 2`; the designated donor cells below the top are `e'` (`1`) and `r'` (`4`) of `R`, the
designated tops `z'` (`2`) and `o'` (`3`) of `R`; **the partner is the owner** (the field is the
value at `o`).  This is `SourceGapRequests.AdmitsLowVia` at these data. -/
def LowVia (L R : Fin 5 → Label.{u}) : Prop :=
  max (R 1) (R 4) < L 3 →
    max (L 3) (min (L 3) (visibilityReplace 2 2 (L 4))) ≤ R 2 ∧
    max (L 3) (min (L 3) (visibilityReplace 2 2 (L 4))) ≤ R 3

/-- The LOW clause with the partner at the owner reads `o'` and `z'` against `o`. -/
theorem lowVia_iff {L R : Fin 5 → Label.{u}} :
    LowVia L R ↔ (max (R 1) (R 4) < L 3 → L 3 ≤ R 2 ∧ L 3 ≤ R 3) := by
  rw [LowVia, max_eq_left (min_le_left _ _)]

/-- Agreement capped at `h` above `h` stays above `h`. -/
theorem le_of_min_eq_of_le {x y h : Label.{u}} (e : min x h = min y h) (hy : h ≤ y) : h ≤ x := by
  rw [min_eq_right hy] at e
  exact min_eq_right_iff.mp e

/-! ### The lift provision from the donor coatom -/

/-- **The LOW lift provision from the donor coatom**, at every cap `h` self-visible at `2` (`⊥`
included): let `(L, R)` be an admitted state (lawful faces sharing `y`), and `f` a lawful labelling
of the donor face agreeing with `R` capped at `h`.  Then the context face `W` obtained from `L` by
capping `o` and `r` at `h`, with the root `y` of `f`, is lawful, agrees with `L` capped at `h`, and
`(W, f)` is admitted.  So the twisted entry is not needed: the lift from the donor coatom is served
by an admitted state. -/
theorem capProvision_donor {h : Label.{u}} (hh : IsSelfVisible 2 h) {L R f : Fin 5 → Label.{u}}
    (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R) (hy : L 0 = R 0)
    (hadm : LowVia L R) (hf : S.{u}.rows.IsLawful f) (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (L d) h) ∧ LowVia W f := by
  obtain ⟨hLe, hwa, has⟩ := eq_lab_of_isLawful hL
  obtain ⟨hRe, hw'a, has'⟩ := eq_lab_of_isLawful hR
  obtain ⟨hfe, -, -⟩ := eq_lab_of_isLawful hf
  set a := L 0
  set w := L 3
  set s := L 4
  rw [← hy] at hw'a has'
  have ha : min (f 0) h = min a h := (hfR 0).trans (by rw [hy])
  have hw3 : min (f 3) h = min (R 3) h := hfR 3
  have hs4 : min (f 4) h = min (R 4) h := hfR 4
  have hvw : IsSelfVisible 2 w := hL.orderly 3
  have hvs : IsSelfVisible 2 s := hL.orderly 4
  -- the context face, capped at `h` at `o` and `r`
  have h1 : min w h ≤ f 0 := by
    rcases lt_or_ge w h with hwh | hwh
    · rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, min_eq_left hwh.le]; exact hwa
      · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha hah)
    · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha (hwh.trans hwa))
  have h2 : min (f 0) (min s h) = min (min w h) (min s h) := by
    rcases lt_or_ge w h with hwh | hwh
    · rw [min_eq_left hwh.le]
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_assoc]
      · have hfa : h ≤ f 0 := le_of_min_eq_of_le ha hah
        have hsw : s ≤ w := by
          by_contra hsw
          have hws : w < s := not_le.mp hsw
          have hlt : w < min a s := lt_min (hwh.trans_le hah) hws
          rw [has, min_eq_left hws.le] at hlt
          exact lt_irrefl _ hlt
        rw [min_eq_right ((min_le_right _ _).trans hfa), min_eq_right ((min_le_left _ _).trans hsw)]
    · have hfa : h ≤ f 0 := le_of_min_eq_of_le ha (hwh.trans hwa)
      rw [min_eq_right hwh, min_eq_right ((min_le_right _ _).trans hfa),
        min_eq_right (min_le_right _ _)]
  have hL1 : L 1 = ⊥ := by rw [hLe]; rfl
  have hL2 : L 2 = a := by rw [hLe]; rfl
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hf1 : f 1 = ⊥ := by rw [hfe]; rfl
  have hf2 : f 2 = f 0 := by rw [hfe]; rfl
  refine ⟨lab (f 0) (min w h) (min s h),
    isLawful_lab (hf.orderly 0) (hvw.min hh) (hvs.min hh) h1 h2, rfl, fun d ↦ ?_, ?_⟩
  · fin_cases d
    · exact ha
    · change min ⊥ h = min (L 1) h; rw [hL1]
    · change min (f 0) h = min (L 2) h; rw [hL2]; exact ha
    · change min (min w h) h = min w h; rw [min_assoc, min_self]
    · change min (min s h) h = min s h; rw [min_assoc, min_self]
  · rw [lowVia_iff]
    intro hlt
    change max (f 1) (f 4) < min w h at hlt
    rw [hf1, max_eq_right bot_le] at hlt
    refine ⟨by rw [hf2]; exact h1, ?_⟩
    have hf4h : f 4 < h := hlt.trans_le (min_le_right _ _)
    have hR4 : R 4 = f 4 := Label.eq_of_min_eq_of_lt hs4 hf4h
    have hwR : w ≤ R 3 := ((lowVia_iff.mp hadm) (by
      rw [hR1, max_eq_right bot_le, hR4]; exact hlt.trans_le (min_le_left _ _))).2
    change min w h ≤ f 3
    rcases lt_or_ge (f 3) h with h3 | h3
    · rw [← Label.eq_of_min_eq_of_lt hw3 h3]; exact (min_le_left _ _).trans hwR
    · exact (min_le_right _ _).trans h3

/-! ### The lift provision from the context coatom -/

/-- **The LOW lift provision from the context coatom**, at every cap `h` self-visible at `2` (`⊥`
included): let `(L, R)` be an admitted state, and `f` a lawful labelling of the context face
agreeing with `L` capped at `h`.  Then some lawful donor face `W` with the root of `f` agrees with
`R` capped at `h`, and `(f, W)` is admitted: below `h` the donor face of `R` is kept (admission of
`(L, R)` and the strict gap force it), at or above `h` the donor's `o'` is raised to
`max h (f o)`. -/
theorem capProvision_context {h : Label.{u}} (hh : IsSelfVisible 2 h) {L R f : Fin 5 → Label.{u}}
    (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R) (hy : L 0 = R 0)
    (hadm : LowVia L R) (hf : S.{u}.rows.IsLawful f) (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (R d) h) ∧ LowVia f W := by
  obtain ⟨hLe, hwa, -⟩ := eq_lab_of_isLawful hL
  obtain ⟨hRe, hw'a, has'⟩ := eq_lab_of_isLawful hR
  obtain ⟨hfe, hfwa, -⟩ := eq_lab_of_isLawful hf
  set a := L 0
  set w := L 3
  rw [← hy] at hw'a has'
  have ha : min (f 0) h = min a h := hfL 0
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hR2 : R 2 = a := by rw [hRe, ← hy]; rfl
  have hf1 : f 1 = ⊥ := by rw [hfe]; rfl
  have hf2 : f 2 = f 0 := by rw [hfe]; rfl
  have hadm' := lowVia_iff.mp hadm
  rw [hR1, max_eq_right bot_le] at hadm'
  -- the strict gap on the donor face: above `h` at the root, `r'` is at most `o'`
  have hs'w' (hah : h ≤ a) (hw'h : R 3 < h) : R 4 ≤ R 3 := by
    by_contra hsw
    have hws : R 3 < R 4 := not_le.mp hsw
    have hlt : R 3 < min a (R 4) := lt_min (hw'h.trans_le hah) hws
    rw [has', min_eq_left hws.le] at hlt
    exact lt_irrefl _ hlt
  rcases lt_or_ge (R 3) h with hw'h | hw'h
  · -- below `h`: keep the donor face of `R`
    have hwh : w < h := by
      by_contra hwh
      have hhw : h ≤ w := not_lt.mp hwh
      have hs := hs'w' (hhw.trans hwa) hw'h
      exact absurd ((hadm' (hs.trans_lt (hw'h.trans_le hhw))).2.trans_lt hw'h) (not_lt.mpr hhw)
    have hf3 : f 3 = w := Label.eq_of_min_eq_of_lt (hfL 3).symm hwh
    have h1 : R 3 ≤ f 0 := by
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah]; exact hw'a
      · exact hw'h.le.trans (le_of_min_eq_of_le ha hah)
    have h2 : min (f 0) (R 4) = min (R 3) (R 4) := by
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah]; exact has'
      · have hs := hs'w' hah hw'h
        have hfa : h ≤ f 0 := le_of_min_eq_of_le ha hah
        rw [min_eq_right (hs.trans (hw'h.le.trans hfa)), min_eq_right hs]
    refine ⟨lab (f 0) (R 3) (R 4), isLawful_lab (hf.orderly 0) (hR.orderly 3) (hR.orderly 4) h1 h2,
      rfl, fun d ↦ ?_, ?_⟩
    · fin_cases d
      · exact ha.trans (by rw [hy]; rfl)
      · change min ⊥ h = min (R 1) h; rw [hR1]
      · change min (f 0) h = min (R 2) h; rw [hR2]; exact ha
      · rfl
      · rfl
    · rw [lowVia_iff]
      intro hlt
      change max ⊥ (R 4) < f 3 at hlt
      rw [max_eq_right bot_le, hf3] at hlt
      exact ⟨hfwa, by rw [hf3]; exact (hadm' hlt).2⟩
  · -- at or above `h`: raise `o'` to `max h (f o)`
    have hfa : h ≤ f 0 := le_of_min_eq_of_le ha (hw'h.trans hw'a)
    set M := max h (f 3)
    have hM : IsSelfVisible 2 M := hh.max (hf.orderly 3)
    have h1 : M ≤ f 0 := max_le hfa hfwa
    have h2 : min (f 0) (min (R 4) M) = min M (min (R 4) M) := by
      rw [min_eq_right ((min_le_right _ _).trans h1), min_eq_right (min_le_right _ _)]
    refine ⟨lab (f 0) M (min (R 4) M), isLawful_lab (hf.orderly 0) hM ((hR.orderly 4).min hM) h1 h2,
      rfl, fun d ↦ ?_, ?_⟩
    · fin_cases d
      · exact ha.trans (by rw [hy]; rfl)
      · change min ⊥ h = min (R 1) h; rw [hR1]
      · change min (f 0) h = min (R 2) h; rw [hR2]; exact ha
      · change min M h = min (R 3) h
        rw [min_eq_right (le_max_left _ _), min_eq_right hw'h]
      · change min (min (R 4) M) h = min (R 4) h
        rw [min_assoc, min_eq_right (le_max_left _ _)]
    · rw [lowVia_iff]
      intro _
      exact ⟨hfwa, le_max_right _ _⟩

/-! ### The self seed: the donor is the context -/

/-- **The LOW clause at the self seed** (the input with itself) in partner form, the partner the
owner: as `SeparationObstruction.LowVia`, with the designated donor cell below the top `e'` only and
the designated tops `z'`, `o'`, `r'` (all `⊤` in the donor `T`). -/
def LowViaSelf (L R : Fin 5 → Label.{u}) : Prop :=
  R 1 < L 3 →
    max (L 3) (min (L 3) (visibilityReplace 2 2 (L 4))) ≤ R 2 ∧
    max (L 3) (min (L 3) (visibilityReplace 2 2 (L 4))) ≤ R 3 ∧
    max (L 3) (min (L 3) (visibilityReplace 2 2 (L 4))) ≤ R 4

theorem lowViaSelf_iff {L R : Fin 5 → Label.{u}} :
    LowViaSelf L R ↔ (R 1 < L 3 → L 3 ≤ R 2 ∧ L 3 ≤ R 3 ∧ L 3 ≤ R 4) := by
  rw [LowViaSelf, max_eq_left (min_le_left _ _)]

/-- **The mixed state is excluded at the self seed**: the context at `⊤` with the donor's `o'`,
`r'` at a label `c < ⊤` is not admitted. -/
theorem not_lowViaSelf_mixed {c : Label.{u}} (hc : c < ⊤) :
    ¬ LowViaSelf (lab ⊤ ⊤ ⊤) (lab ⊤ c c) := fun h ↦ by
  rw [lowViaSelf_iff] at h
  have := (h (by change (⊥ : Label.{u}) < ⊤; exact bot_lt_top)).2.1
  exact hc.not_ge this

/-- The actual state of the self seed is admitted. -/
theorem lowViaSelf_T : LowViaSelf (lab ⊤ ⊤ ⊤ : Fin 5 → Label.{u}) (lab ⊤ ⊤ ⊤) := by
  rw [lowViaSelf_iff]
  exact fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩

/-- **The provision from the donor coatom at the self seed**, at every cap self-visible at `2`: as
`SeparationObstruction.capProvision_donor`, the context capped at `h` at `o` and `r`. -/
theorem capProvisionSelf_donor {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {L R f : Fin 5 → Label.{u}} (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R)
    (hy : L 0 = R 0) (hadm : LowViaSelf L R) (hf : S.{u}.rows.IsLawful f)
    (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (L d) h) ∧ LowViaSelf W f := by
  obtain ⟨hLe, hwa, has⟩ := eq_lab_of_isLawful hL
  obtain ⟨hRe, -, -⟩ := eq_lab_of_isLawful hR
  obtain ⟨hfe, -, -⟩ := eq_lab_of_isLawful hf
  set a := L 0
  set w := L 3
  set s := L 4
  have ha : min (f 0) h = min a h := (hfR 0).trans (by rw [hy])
  have hvw : IsSelfVisible 2 w := hL.orderly 3
  have hvs : IsSelfVisible 2 s := hL.orderly 4
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hadm' := lowViaSelf_iff.mp hadm
  rw [hR1] at hadm'
  have h1 : min w h ≤ f 0 := by
    rcases lt_or_ge w h with hwh | hwh
    · rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, min_eq_left hwh.le]; exact hwa
      · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha hah)
    · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha (hwh.trans hwa))
  have h2 : min (f 0) (min s h) = min (min w h) (min s h) := by
    rcases lt_or_ge w h with hwh | hwh
    · rw [min_eq_left hwh.le]
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_assoc]
      · have hfa : h ≤ f 0 := le_of_min_eq_of_le ha hah
        have hsw : s ≤ w := by
          by_contra hsw
          have hws : w < s := not_le.mp hsw
          have hlt : w < min a s := lt_min (hwh.trans_le hah) hws
          rw [has, min_eq_left hws.le] at hlt
          exact lt_irrefl _ hlt
        rw [min_eq_right ((min_le_right _ _).trans hfa), min_eq_right ((min_le_left _ _).trans hsw)]
    · have hfa : h ≤ f 0 := le_of_min_eq_of_le ha (hwh.trans hwa)
      rw [min_eq_right hwh, min_eq_right ((min_le_right _ _).trans hfa),
        min_eq_right (min_le_right _ _)]
  have hL1 : L 1 = ⊥ := by rw [hLe]; rfl
  have hL2 : L 2 = a := by rw [hLe]; rfl
  have hf2 : f 2 = f 0 := by rw [hfe]; rfl
  -- a donor cell of `f` below `h` is the donor cell of `R`, read at least as `o`
  have hdon (x : Fin 5) (hx : x = 3 ∨ x = 4) (hw0 : ⊥ < w) : min w h ≤ f x := by
    rcases lt_or_ge (f x) h with hxh | hxh
    · rw [← Label.eq_of_min_eq_of_lt (hfR x) hxh]
      refine (min_le_left _ _).trans ?_
      rcases hx with rfl | rfl
      exacts [(hadm' hw0).2.1, (hadm' hw0).2.2]
    · exact (min_le_right _ _).trans hxh
  refine ⟨lab (f 0) (min w h) (min s h),
    isLawful_lab (hf.orderly 0) (hvw.min hh) (hvs.min hh) h1 h2, rfl, fun d ↦ ?_, ?_⟩
  · fin_cases d
    · exact ha
    · change min ⊥ h = min (L 1) h; rw [hL1]
    · change min (f 0) h = min (L 2) h; rw [hL2]; exact ha
    · change min (min w h) h = min w h; rw [min_assoc, min_self]
    · change min (min s h) h = min s h; rw [min_assoc, min_self]
  · rw [lowViaSelf_iff]
    intro hlt
    have hw0 : ⊥ < w := (bot_le.trans_lt hlt).trans_le (min_le_left _ _)
    exact ⟨by rw [hf2]; exact h1, hdon 3 (.inl rfl) hw0, hdon 4 (.inr rfl) hw0⟩

/-- **The provision from the context coatom at the self seed**, at every cap self-visible at `2`:
the donor cells `o'`, `r'` of `R` are kept below `h`, and raised to `max h (f o)` at or above it. -/
theorem capProvisionSelf_context {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {L R f : Fin 5 → Label.{u}} (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R)
    (hy : L 0 = R 0) (hadm : LowViaSelf L R) (hf : S.{u}.rows.IsLawful f)
    (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (R d) h) ∧ LowViaSelf f W := by
  obtain ⟨-, hwa, -⟩ := eq_lab_of_isLawful hL
  obtain ⟨hRe, hw'a, has'⟩ := eq_lab_of_isLawful hR
  obtain ⟨hfe, hfwa, -⟩ := eq_lab_of_isLawful hf
  set a := L 0
  set w := L 3
  rw [← hy] at hw'a has'
  have ha : min (f 0) h = min a h := hfL 0
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hR2 : R 2 = a := by rw [hRe, ← hy]; rfl
  have hf1 : f 1 = ⊥ := by rw [hfe]; rfl
  have hadm' := lowViaSelf_iff.mp hadm
  rw [hR1] at hadm'
  -- a donor cell of `R` below `h` puts `o` below `h`, and then `f o = o` reads below it
  have hwlt (x : Fin 5) (hx : x = 3 ∨ x = 4) (hxh : R x < h) : w < h := by
    by_contra hwh
    have hhw : h ≤ w := not_lt.mp hwh
    have hw0 : ⊥ < w := (bot_le.trans_lt hxh).trans_le hhw
    have hle : w ≤ R x := by
      rcases hx with rfl | rfl
      exacts [(hadm' hw0).2.1, (hadm' hw0).2.2]
    exact absurd (hle.trans_lt hxh) (not_lt.mpr hhw)
  have hf3le (hwh : w < h) (x : Fin 5) (hx : x = 3 ∨ x = 4) : f 3 ≤ R x := by
    rw [Label.eq_of_min_eq_of_lt (hfL 3).symm hwh]
    change w ≤ R x
    rcases eq_bot_or_bot_lt w with hw0 | hw0
    · rw [hw0]; exact bot_le
    · rcases hx with rfl | rfl
      exacts [(hadm' hw0).2.1, (hadm' hw0).2.2]
  have hs'w' (hah : h ≤ a) (hw'h : R 3 < h) : R 4 ≤ R 3 := by
    by_contra hsw
    have hws : R 3 < R 4 := not_le.mp hsw
    have hlt : R 3 < min a (R 4) := lt_min (hw'h.trans_le hah) hws
    rw [has', min_eq_left hws.le] at hlt
    exact lt_irrefl _ hlt
  have hagr (W3 W4 : Label.{u}) (h3 : min W3 h = min (R 3) h) (h4 : min W4 h = min (R 4) h) (d) :
      min (lab (f 0) W3 W4 d) h = min (R d) h := by
    fin_cases d
    · exact ha.trans (by rw [hy]; rfl)
    · change min ⊥ h = min (R 1) h; rw [hR1]
    · change min (f 0) h = min (R 2) h; rw [hR2]; exact ha
    · exact h3
    · exact h4
  rcases lt_or_ge (R 3) h with hw'h | hw'h
  · -- `o'` below `h`: keep the donor face of `R`
    have hwh := hwlt 3 (.inl rfl) hw'h
    have h1 : R 3 ≤ f 0 := by
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah]; exact hw'a
      · exact hw'h.le.trans (le_of_min_eq_of_le ha hah)
    have h2 : min (f 0) (R 4) = min (R 3) (R 4) := by
      rcases lt_or_ge a h with hah | hah
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah]; exact has'
      · have hs := hs'w' hah hw'h
        have hfa : h ≤ f 0 := le_of_min_eq_of_le ha hah
        rw [min_eq_right (hs.trans (hw'h.le.trans hfa)), min_eq_right hs]
    refine ⟨lab (f 0) (R 3) (R 4), isLawful_lab (hf.orderly 0) (hR.orderly 3) (hR.orderly 4) h1 h2,
      rfl, hagr _ _ rfl rfl, ?_⟩
    rw [lowViaSelf_iff]
    intro _
    exact ⟨hfwa, hf3le hwh 3 (.inl rfl), hf3le hwh 4 (.inr rfl)⟩
  · have hfa : h ≤ f 0 := le_of_min_eq_of_le ha (hw'h.trans hw'a)
    set M := max h (f 3)
    have hM : IsSelfVisible 2 M := hh.max (hf.orderly 3)
    have h1 : M ≤ f 0 := max_le hfa hfwa
    rcases lt_or_ge (R 4) h with hs'h | hs'h
    · -- `o'` at or above `h`, `r'` below: raise `o'`, keep `r'`
      have hwh := hwlt 4 (.inr rfl) hs'h
      have h2 : min (f 0) (R 4) = min M (R 4) := by
        rw [min_eq_right (hs'h.le.trans hfa), min_eq_right (hs'h.le.trans (le_max_left _ _))]
      refine ⟨lab (f 0) M (R 4), isLawful_lab (hf.orderly 0) hM (hR.orderly 4) h1 h2, rfl,
        hagr _ _ (by rw [min_eq_right (le_max_left _ _), min_eq_right hw'h]) rfl, ?_⟩
      rw [lowViaSelf_iff]
      intro _
      exact ⟨hfwa, le_max_right _ _, hf3le hwh 4 (.inr rfl)⟩
    · -- both at or above `h`: raise both
      refine ⟨lab (f 0) M M, isLawful_lab (hf.orderly 0) hM hM h1
        (by rw [min_eq_right h1, min_self]),
        rfl, hagr _ _ (by rw [min_eq_right (le_max_left _ _), min_eq_right hw'h])
          (by rw [min_eq_right (le_max_left _ _), min_eq_right hs'h]), ?_⟩
      rw [lowViaSelf_iff]
      intro _
      exact ⟨hfwa, le_max_right _ _, le_max_right _ _⟩

end VaughtConjecture.SeparationObstruction

end

-- VaughtConjecture.Extension.MarkedCatalogue
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer
-- import VaughtConjecture.Extension.Gate

/-!
# Sheet layers: leaves and marked cells of full scope

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.5 (one layer of cells of full scope over a scheme), in
the form with two kinds of new cells: **leaves**, whose rows are the field rows of the canonical
catalogue and serve availability as in the canonical field layer, and **marked cells**, whose rows
read the old cells by a chosen family of catalogue entries and read the leaves only up to a cap.

## Sheet layers

Let `S` be a scheme on `n` points none of whose cells lies above `(univ, k)`.  A **sheet layer**
(`Scheme.sheetLayer S k ε σ κ hS`) appends `M` cells of scope `univ` and grade `k`; the new cell
`i` has an **entry** `ε i` (a labelling of the old cells), a **sheet** `σ i` (a boolean), and the
**cap** `κ (ε i)` of its entry.  Its row (`Scheme.sheetRow`) reads the old cells by its entry and
the new cell `j` at the **cross height** (`Scheme.crossHeight`): the agreement height of the two
entries, capped at `κ (ε i)` when the two sheets differ.  With one sheet this is the field row of
the canonical field layer.

* **The agreement of two rows capped at `h`** (`Scheme.min_sheetRow_eq`): two rows agree capped at
  `h` when their entries and their agreement heights do, their caps agree capped at `h`, and the
  two cells lie in one sheet or `h` is at most the cap of the second.  At the cross height of two
  cells all four hold, which gives locality.
* **The rows are lawful** (`Scheme.isLawful_sheetRow`) when the entries lie in the canonical
  catalogue, the caps lie in the field grid, and the cap respects capped agreement of entries (the
  hypothesis `Scheme.CapRespects`).  So the layer is consistent (`Scheme.isConsistent_sheetLayer`);
  it is well formed, coded, and its new rows are short at `k` and never the formal top.
* **Extension at the cap `⊥`** (`Scheme.exists_isLawfulBelow_sheetLayer`): every labelling
  lawful below `(univ, k)` extends through the new cells by the row of any new cell whose entry is
  the orbit code of its splice (the **template**), read by the orbit decoder at the least grid
  point.
* **Extension at a short positive cap** (`Scheme.exists_extension_sheetLayer`): along the row of a
  new cell `j`, by the row of a template `j₀` that lies in the sheet of `j` or whenever the cap is
  at most the cap of `j`.  At a cap above the cap of `j` and with the template in the other sheet,
  the row of `j₀` reads the cells of the sheet of `j` uncapped while that of `j` caps them, and the
  two rows differ capped at `h`; so a lift along a marked cell above its cap needs a marked
  template.
* **Extension from the boundary** (`Scheme.extendsFromBoundary_bot_sheetLayer`,
  `Scheme.extendsFromBoundary_sheetLayer_of_fill`), as for the canonical field layer.

## Leaves and marked cells

**The leaf-and-marked layer** (`Scheme.markedLayer S k Mk κ hS`) is the sheet layer with one leaf
(sheet `false`) for every entry of the canonical catalogue and one marked cell (sheet `true`) for
every member of a subset `Mk` of the catalogue.  The leaves are templates for every extension at
`⊥` and for every lift along a leaf, and for a lift along a marked cell at a cap at most its cap
(`Scheme.exists_template_markedLayer`).  A lift along a marked cell `m` at a cap `h` above its cap
needs the orbit code of the boundary labelling, which agrees with the entry of `m` capped at `h`,
to lie in `Mk`: the closure hypothesis `Scheme.MarkedClosed`.  Every marked cell reads the old
cells by its member of `Mk` (`Scheme.markedLayer_row_mark_castAdd`): a predicate on the reading of
the old cells holds at every marked cell when it holds on `Mk`.

## Placement

Checkpoint 2.5 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label

variable {n : ℕ} (S : Scheme.{u} n) (k : ℕ) {M : ℕ}

/-! ### Cross heights and sheet rows -/

/-- The cap of the reading of the new cell `j` by the new cell `i`: none (`⊤`) in one sheet, and
the cap of the entry of `i` across the sheets. -/
noncomputable def sheetCap (ε : Fin M → Fin S.card → Label.{u}) (σ : Fin M → Bool)
    (κ : (Fin S.card → Label.{u}) → Label.{u}) (i j : Fin M) : Label.{u} :=
  if σ i = σ j then ⊤ else κ (ε i)

/-- The **cross height** of the new cells `i` and `j`: the agreement height of their entries in the
field grid, capped by `sheetCap`. -/
noncomputable def crossHeight (ε : Fin M → Fin S.card → Label.{u}) (σ : Fin M → Bool)
    (κ : (Fin S.card → Label.{u}) → Label.{u}) (i j : Fin M) : Label.{u} :=
  min (agreementHeight (S.fieldGrid k) (ε i) (ε j)) (S.sheetCap ε σ κ i j)

/-- The **sheet row** of the new cell `i`: its entry on the old cells and the cross heights on the
new cells. -/
noncomputable def sheetRow (ε : Fin M → Fin S.card → Label.{u}) (σ : Fin M → Bool)
    (κ : (Fin S.card → Label.{u}) → Label.{u}) (i : Fin M) : Fin (S.card + M) → Label.{u} :=
  Fin.append (ε i) fun j ↦ S.crossHeight k ε σ κ i j

variable {S k} {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
  {κ : (Fin S.card → Label.{u}) → Label.{u}}

/-- The sheet row reads the old cells by the entry. -/
@[simp] theorem sheetRow_castAdd (i : Fin M) (d : Fin S.card) :
    S.sheetRow k ε σ κ i (Fin.castAdd M d) = ε i d :=
  Fin.append_left _ _ d

/-- The sheet row reads the new cells at the cross heights. -/
@[simp] theorem sheetRow_natAdd (i j : Fin M) :
    S.sheetRow k ε σ κ i (Fin.natAdd S.card j) = S.crossHeight k ε σ κ i j :=
  Fin.append_right _ _ j

/-- In one sheet the cross height is the agreement height. -/
theorem crossHeight_of_eq {i j : Fin M} (h : σ i = σ j) :
    S.crossHeight k ε σ κ i j = agreementHeight (S.fieldGrid k) (ε i) (ε j) := by
  rw [crossHeight, sheetCap, ite_eq_left h, min_top_right]

/-- Across the sheets the cross height is the agreement height capped at the cap of the first
entry. -/
theorem crossHeight_of_ne {i j : Fin M} (h : σ i ≠ σ j) :
    S.crossHeight k ε σ κ i j = min (agreementHeight (S.fieldGrid k) (ε i) (ε j)) (κ (ε i)) := by
  rw [crossHeight, sheetCap, ite_eq_right h]

/-- The cross height of a new cell with itself is the ceiling of the field grid. -/
theorem crossHeight_self (i : Fin M) :
    S.crossHeight k ε σ κ i i = gridPoint k (2 * S.card + 2) := by
  rw [crossHeight_of_eq rfl, agreementHeight_self (gridPoint_mem_grid le_rfl)
    fun x hx ↦ le_gridPoint_of_mem_grid hx]

/-- The cross heights lie in the field grid when the caps do. -/
theorem crossHeight_mem_fieldGrid (hκ : ∀ e, κ e ∈ S.fieldGrid k) (i j : Fin M) :
    S.crossHeight k ε σ κ i j ∈ S.fieldGrid k := by
  have hA := (agreementHeight_spec (bot_mem_grid k (2 * S.card + 2)) (ε i) (ε j)).1
  by_cases h : σ i = σ j
  · rw [crossHeight_of_eq h]
    exact hA
  · rw [crossHeight_of_ne h]
    rcases min_choice (agreementHeight (S.fieldGrid k) (ε i) (ε j)) (κ (ε i)) with h' | h' <;>
      rw [h']
    exacts [hA, hκ _]

/-- The sheet row of an entry of the catalogue takes its values in the code grid with block bound
`2 N + 2`. -/
theorem sheetRow_mem_codeGrid (hε : ∀ i, ε i ∈ S.catalogue k) (hκ : ∀ e, κ e ∈ S.fieldGrid k)
    (i : Fin M) (x : Fin (S.card + M)) :
    S.sheetRow k ε σ κ i x ∈ codeGrid k (2 * S.card + 2) := by
  induction x using Fin.addCases with
  | left d =>
    rw [sheetRow_castAdd]
    exact codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue (hε i) d)
  | right j =>
    rw [sheetRow_natAdd]
    exact grid_subset_codeGrid _ _ (crossHeight_mem_fieldGrid hκ i j)

/-- Capping distributes over a minimum. -/
private theorem min_min_distrib (a b c : Label.{u}) :
    min (min a b) c = min (min a c) (min b c) := by
  rw [min_assoc, min_assoc a c, min_left_comm c b c, min_self]

/-- The caps of two cells agree capped at `h` when one sheet holds both, or when `h` is at most
the cap of the second and the caps of the entries agree capped at `h`. -/
private theorem min_sheetCap_eq {i j l : Fin M} {h : Label.{u}}
    (hκ : min (κ (ε i)) h = min (κ (ε j)) h) (hσ : σ i = σ j ∨ h ≤ κ (ε j)) :
    min (S.sheetCap ε σ κ i l) h = min (S.sheetCap ε σ κ j l) h := by
  have hκj : σ i ≠ σ j → min (κ (ε j)) h = h := fun hne ↦ min_eq_right (hσ.resolve_left hne)
  unfold sheetCap
  by_cases hil : σ i = σ l <;> by_cases hjl : σ j = σ l
  · rw [ite_eq_left hil, ite_eq_left hjl]
  · rw [ite_eq_left hil, ite_eq_right hjl, min_top_left, hκj (fun h' ↦ hjl (h'.symm.trans hil))]
  · rw [ite_eq_right hil, ite_eq_left hjl, min_top_left, hκ, hκj (fun h' ↦ hil (h'.trans hjl))]
  · rw [ite_eq_right hil, ite_eq_right hjl, hκ]

/-- **Two sheet rows agree capped at `h`** when their entries agree capped at `h`, so do their
agreement heights with every labelling and their caps, and the two cells lie in one sheet or `h`
is at most the cap of the second. -/
theorem min_sheetRow_eq {i j : Fin M} {h : Label.{u}}
    (hold : ∀ d, min (ε i d) h = min (ε j d) h)
    (hA : ∀ c, min (agreementHeight (S.fieldGrid k) (ε i) c) h =
      min (agreementHeight (S.fieldGrid k) (ε j) c) h)
    (hκ : min (κ (ε i)) h = min (κ (ε j)) h) (hσ : σ i = σ j ∨ h ≤ κ (ε j))
    (x : Fin (S.card + M)) :
    min (S.sheetRow k ε σ κ i x) h = min (S.sheetRow k ε σ κ j x) h := by
  induction x using Fin.addCases with
  | left d => rw [sheetRow_castAdd, sheetRow_castAdd]; exact hold d
  | right l =>
    rw [sheetRow_natAdd, sheetRow_natAdd, crossHeight, crossHeight, min_min_distrib,
      min_min_distrib (agreementHeight _ (ε j) _), hA (ε l), min_sheetCap_eq hκ hσ]

/-! ### The sheet layer -/

/-- **A cap respects capped agreement** of the catalogue entries: two entries that agree capped at
a cap `h` self-visible and short at `k` have caps that agree capped at `h`.  A constant cap
respects capped agreement. -/
def CapRespects (S : Scheme.{u} n) (k : ℕ) (κ : (Fin S.card → Label.{u}) → Label.{u}) : Prop :=
  ∀ a ∈ S.catalogue k, ∀ b ∈ S.catalogue k, ∀ h : Label.{u}, IsSelfVisible k h → IsShort k h →
    (∀ d, min (a d) h = min (b d) h) → min (κ a) h = min (κ b) h

/-- A constant cap respects capped agreement. -/
theorem capRespects_const (c : Label.{u}) : CapRespects S k fun _ ↦ c :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

variable (S k ε σ κ) in
/-- **The sheet layer** at grade `k`: the cells of `S`, followed by `M` cells of scope `univ` and
grade `k`, the `i`-th with the sheet row of `i`. -/
noncomputable abbrev sheetLayer
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.appendFullCells k M (S.sheetRow k ε σ κ) hS

variable {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- The row of a new cell is its sheet row. -/
theorem sheetLayer_row_natAdd (i : Fin M) (t) :
    (S.sheetLayer k ε σ κ hS).rows.row (Fin.natAdd S.card i) t = S.sheetRow k ε σ κ i t.1 :=
  appendFullCells_row_natAdd i t

/-- **The sheet row of a cell is a lawful section of the sheet layer.**  On the old cells it is the
entry, lawful in `S`; at a new cell `i` its locality is the identity capped at the cross height
(`Scheme.min_sheetRow_eq`); availability at the full face holds at the cell itself, whose
diagonal entry is the ceiling of the grid. -/
theorem isLawful_sheetRow (hε : ∀ i, ε i ∈ S.catalogue k) (hκ : ∀ e, κ e ∈ S.fieldGrid k)
    (hκr : CapRespects S k κ) (j : Fin M) :
    (S.sheetLayer k ε σ κ hS).rows.IsLawful (S.sheetRow k ε σ κ j) := by
  have hG : (⊥ : Label.{u}) ∈ S.fieldGrid k := bot_mem_grid _ _
  refine isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s _ ↦ ?_
  · convert (mem_catalogue.mp (hε j)).1 using 1
    exact funext fun d ↦ sheetRow_castAdd j d
  · rw [sheetRow_natAdd]
    exact isSelfVisible_of_mem_grid (crossHeight_mem_fieldGrid hκ j i)
  · set c := S.crossHeight k ε σ κ j i
    have hc := isSelfVisible_of_mem_grid (crossHeight_mem_fieldGrid (ε := ε) (σ := σ) hκ j i)
    -- the cross height is at most the agreement height of the two entries
    have hcA : c ≤ agreementHeight (S.fieldGrid k) (ε i) (ε j) := by
      rw [agreementHeight_comm]
      exact min_le_left _ _
    obtain ⟨hAG, hAs⟩ := agreementHeight_spec hG (ε i) (ε j)
    have hrow : ∀ x, min (S.sheetRow k ε σ κ i x) c = min (S.sheetRow k ε σ κ j x) c := by
      refine min_sheetRow_eq (fun d ↦ min_eq_min_of_le (hAs d) hcA) (fun e ↦ ?_) ?_ ?_
      · exact min_eq_min_of_le (agreementHeight_tri hG (ε i) (ε j) e) hcA
      · exact min_eq_min_of_le (hκr _ (hε i) _ (hε j) _ (isSelfVisible_of_mem_grid hAG)
          (isShort_of_mem_grid hAG) hAs) hcA
      · by_cases hij : σ i = σ j
        · exact .inl hij
        · refine .inr ?_
          change S.crossHeight k ε σ κ j i ≤ _
          rw [crossHeight_of_ne fun h ↦ hij h.symm]
          exact min_le_right _ _
    convert (TransformsTo.refl (fun t : (S.appendFullCellsScheme k M).below
      ((S.appendFullCellsScheme k M).gradedIndex (Fin.natAdd S.card i)) ↦
        (S.appendFullCellsScheme k M).grade t)
          fun t ↦ S.sheetRow k ε σ κ i t.1)
      |>.min_const (K := k) (fun t ↦ t.2.2.trans (appendFullCellsScheme_grade_natAdd S k _ i).le)
        hc using 1
    funext t
    rw [sheetRow_natAdd]
    exact (hrow t.1).symm
  · refine ⟨j, ?_⟩
    rw [sheetRow_natAdd, crossHeight_self]
    exact le_gridPoint_of_mem_codeGrid (sheetRow_mem_codeGrid hε hκ j s)

/-- **The sheet layer is consistent**: the old rows are those of `S`, and the new rows are lawful
sheet rows. -/
theorem isConsistent_sheetLayer (hcons : S.rows.IsConsistent) (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ) :
    (S.sheetLayer k ε σ κ hS).rows.IsConsistent :=
  isConsistent_appendFullCells hcons fun i ↦ isLawful_sheetRow hε hκ hκr i

/-- **The sheet layer is well formed.** -/
theorem isWellFormed_sheetLayer (hwf : S.IsWellFormed) (hk0 : 0 < k) (hkn : k ≤ n) :
    (S.sheetLayer k ε σ κ hS).IsWellFormed :=
  isWellFormed_appendFullCells hwf hk0 hkn

/-- **The sheet layer is coded**: the new rows take values in the code grid, below `ω ^ 2`. -/
theorem isCoded_sheetLayer (hc : S.IsCoded) (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) : (S.sheetLayer k ε σ κ hS).IsCoded :=
  isCoded_appendFullCells hc fun i x ↦
    lt_omega0_sq_of_mem_codeGrid (sheetRow_mem_codeGrid hε hκ i x)

/-- **The new rows are short at `k` and never the formal top.** -/
theorem isShort_ne_top_row_sheetLayer (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (i : Fin M) (t) :
    IsShort k ((S.sheetLayer k ε σ κ hS).rows.row (Fin.natAdd S.card i) t) ∧
      (S.sheetLayer k ε σ κ hS).rows.row (Fin.natAdd S.card i) t ≠ ⊤ := by
  rw [sheetLayer_row_natAdd]
  exact ⟨isShort_of_mem_codeGrid (sheetRow_mem_codeGrid hε hκ i t.1),
    ne_top_of_mem_codeGrid (sheetRow_mem_codeGrid hε hκ i t.1)⟩

/-! ### Cells of the sheet layer -/

/-- An old cell of grade at most `k` lies below `(univ, k)` in the sheet layer. -/
theorem castAdd_mem_below_sheetLayer {d : Fin S.card} (hd : S.toCellScheme.grade d ≤ k) :
    Fin.castAdd M d ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k) :=
  ⟨subset_univ _, (appendFullCellsScheme_grade_castAdd S k _ d).trans_le hd⟩

/-- A new cell lies below `(univ, k)` in the sheet layer. -/
theorem natAdd_mem_below_sheetLayer (i : Fin M) :
    Fin.natAdd S.card i ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k) :=
  (appendFullCellsScheme_gradedIndex_natAdd S k _ i).le

variable (S k ε σ κ hS) in
/-- **`S` is a source prefix of its sheet layer** at every pair that is not above `(univ, k)`. -/
theorem isSourcePrefix_sheetLayer {Y : Finset (Fin n) × ℕ}
    (hY : ¬ ((univ : Finset (Fin n)), k) ≤ Y) :
    S.toCellScheme.IsSourcePrefix (S.sheetLayer k ε σ κ hS).toCellScheme (Fin.castAdd _) Y :=
  ⟨isLowerEmbedding_castAdd _ _ _ _, appendFullCellsScheme_scope_castAdd S k _,
    fun d hd ↦ ⟨⟨d, lt_card_of_mem_below hY hd⟩, rfl⟩⟩

/-- **The rows of the sheet layer pull back to those of `S`** along the old cells. -/
theorem comap_rows_sheetLayer :
    (S.sheetLayer k ε σ κ hS).rows.comap (isLowerEmbedding_castAdd k M _ hS) = S.rows :=
  comap_rows_castAdd

/-- A cell of the sheet layer of graded index `(univ, k)` is new. -/
theorem exists_natAdd_eq_sheetLayer {u : Fin (S.sheetLayer k ε σ κ hS).card}
    (hu : (S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex u = (univ, k)) :
    ∃ i, Fin.natAdd S.card i = u := by
  by_cases hlt : (u : ℕ) < S.card
  · refine absurd ?_ (hS ⟨u, hlt⟩)
    rw [← appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < S.card + M := u.2
    exact ⟨⟨u - S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- A cell of the sheet layer below a pair that is not above `(univ, k)` is old. -/
theorem exists_castAdd_eq_sheetLayer {X : Finset (Fin n) × ℕ}
    (hX : ¬ ((univ : Finset (Fin n)), k) ≤ X)
    {d : Fin (S.sheetLayer k ε σ κ hS).card}
    (hd : d ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below X) :
    ∃ e, Fin.castAdd _ e = d :=
  ⟨⟨d, lt_card_of_mem_below hX hd⟩, rfl⟩

/-! ### Extension through the new cells -/

/-- **Extension at the cap `⊥`, below `(univ, k)`**, by a template: every labelling `p` lawful
below `(univ, k)` in `S` extends, unchanged at the old cells of grade at most `k`, to a labelling
lawful below `(univ, k)` in the sheet layer, given a new cell `j₀` whose entry is the orbit code
`b` of the splice of `p`.  It is the sheet row of `j₀` read by the orbit decoder at the least grid
point. -/
theorem exists_isLawfulBelow_sheetLayer (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ) {p : Fin S.card → Label.{u}}
    {j₀ : Fin M} (hj₀ : ε j₀ = orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p)) :
    ∃ r : (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k) → Label.{u},
      (S.sheetLayer k ε σ κ hS).rows.IsLawfulBelow (univ, k) r ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ k),
          r ⟨Fin.castAdd _ d, castAdd_mem_below_sheetLayer hd⟩ = p d) ∧
        ∀ x, r x = orbitDecoder k (S.toCellScheme.splice k (fun _ ↦ ⊥) p) (gridPoint k 0)
          (S.sheetRow k ε σ κ j₀ x) := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p
  refine ⟨fun x ↦ orbitDecoder k t (gridPoint k 0) (S.sheetRow k ε σ κ j₀ x),
    ((isLawful_sheetRow (hS := hS) hε hκ hκr j₀).isLawfulBelow _).map_of_apply_eq_bot
      (fun x ↦ x.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint k 0) (gridPoint_ne_bot k 0))
      fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot k 0), fun d hd ↦ ?_,
    fun _ ↦ rfl⟩
  -- The extension at the old cell `d` is the decoder applied to its code.
  change orbitDecoder k t (gridPoint k 0) (S.sheetRow k ε σ κ j₀ (Fin.castAdd _ d)) = p d
  rw [sheetRow_castAdd, hj₀, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e)]
  exact CellScheme.splice_of_le hd

/-- **Extension through the new cells at a short positive cap**, by a template.  Let `p` be lawful
below `(univ, k)` in `S`, `j` a new cell, and `h` self-visible and short at `k` with `⊥ < h`,
such that `p` agrees with the entry of `j` capped at `h` at the cells of grade at most `k`.  Let
`j₀` be a new cell whose entry is the orbit code `b` of the splice of `p`, in the sheet of `j` or
with `h` at most the cap of `j`.  Then some labelling lawful below `(univ, k)` in the sheet layer
reads `p` at the old cells of grade at most `k` and agrees with the sheet row of `j` capped at `h`
at every cell below `(univ, k)`.  It is the sheet row of `j₀` read by the orbit decoder at `h`:
relative room makes `b` agree with the entry of `j` capped at `h`, the agreement heights and caps
follow, and `Scheme.min_sheetRow_eq` gives the agreement of the two rows. -/
theorem exists_extension_sheetLayer (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ) {p : Fin S.card → Label.{u}}
    {j : Fin M} {h : Label.{u}}
    (hh : IsSelfVisible k h) (hs : IsShort k h) (hbot : ⊥ < h)
    (hag : ∀ d, S.toCellScheme.grade d ≤ k → min (p d) h = min (ε j d) h) {j₀ : Fin M}
    (hj₀ : ε j₀ = orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p))
    (hσ : σ j₀ = σ j ∨ h ≤ κ (ε j)) :
    ∃ r : (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k) → Label.{u},
      (S.sheetLayer k ε σ κ hS).rows.IsLawfulBelow (univ, k) r ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ k),
          r ⟨Fin.castAdd _ d, castAdd_mem_below_sheetLayer hd⟩ = p d) ∧
          ∀ x, min (r x) h = min (S.sheetRow k ε σ κ j x) h := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p with ht_def
  have htle (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) : t d = p d :=
    CellScheme.splice_of_le hd
  have htgt (d : Fin S.card) (hd : ¬ S.toCellScheme.grade d ≤ k) : t d = ⊥ :=
    CellScheme.splice_of_lt (not_le.mp hd)
  set b := orbitCode k t
  set a := ε j
  have hb : b ∈ S.catalogue k := hj₀ ▸ hε j₀
  have ha : a ∈ S.catalogue k := hε j
  obtain ⟨-, haup, haa⟩ := mem_catalogue.mp ha
  -- The splice agrees with `a` capped at `h` at every cell.
  have hagt (d : Fin S.card) : min (t d) h = min (a d) h := by
    by_cases hd : S.toCellScheme.grade d ≤ k
    · rw [htle d hd]
      exact hag d hd
    · rw [htgt d hd, haup d (not_le.mp hd)]
  -- Relative room, and its transfer to the agreement heights and the caps.
  have hba (d : Fin S.card) : min (b d) h = min (a d) h := min_orbitCode_eq hh hs haa hagt d
  have hht (c : Fin S.card → Label.{u}) :
      min (agreementHeight (S.fieldGrid k) b c) h = min (agreementHeight (S.fieldGrid k) a c) h :=
    min_agreementHeight_eq_of_isShort hh hs
      (fun d ↦ ⟨codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue hb d),
        codeGrid_mono (by omega) (mem_codeGrid_of_mem_catalogue ha d)⟩) hba c
  have hrowh (x : Fin (S.card + M)) :
      min (S.sheetRow k ε σ κ j₀ x) h = min (S.sheetRow k ε σ κ j x) h :=
    min_sheetRow_eq (fun d ↦ by rw [hj₀]; exact hba d) (fun c ↦ by rw [hj₀]; exact hht c)
      (by rw [hj₀]; exact hκr _ hb _ ha h hh hs hba) hσ x
  -- The decoder reads the old cells literally and keeps the cap at the cross heights.
  have hread (d : Fin S.card) : orbitDecoder k t h (b d) = t d :=
    orbitDecoder_orbitCode (fun e ↦ (hba e).trans (hagt e).symm) d
  have hcapr (x : Fin (S.card + M)) :
      min (orbitDecoder k t h (S.sheetRow k ε σ κ j₀ x)) h = min (S.sheetRow k ε σ κ j x) h := by
    induction x using Fin.addCases with
    | left d =>
      rw [sheetRow_castAdd, sheetRow_castAdd, hj₀, hread]
      exact hagt d
    | right l =>
      rw [min_orbitDecoder_eq (by
          rw [sheetRow_natAdd]
          exact isSelfVisible_of_mem_grid (crossHeight_mem_fieldGrid hκ j₀ l))]
      exact hrowh _
  refine ⟨fun x ↦ orbitDecoder k t h (S.sheetRow k ε σ κ j₀ x),
    ((isLawful_sheetRow (hS := hS) hε hκ hκr j₀).isLawfulBelow _).map_of_min_eq
      ((isLawful_sheetRow (hS := hS) hε hκ hκr j).isLawfulBelow _) (fun x ↦ x.2.2)
      (isWitness_orbitDecoder hh hbot.ne') hbot.ne' fun x ↦ hcapr x.1, fun d hd ↦ ?_,
    fun x ↦ hcapr x.1⟩
  -- The extension at the old cell `d` is the decoder applied to its code.
  change orbitDecoder k t h (S.sheetRow k ε σ κ j₀ (Fin.castAdd _ d)) = p d
  rw [sheetRow_castAdd, hj₀, hread, htle d hd]

/-! ### Extension from the boundary -/

variable {U V : Finset (Fin n) × ℕ}

/-- **The boundary labelling is lawful below `(univ, k)` in `S`**, as for the field layer. -/
theorem isLawfulBelow_castAdd_of_boundary_sheetLayer
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hcover : ∀ d, S.toCellScheme.grade d ≤ k →
      S.toCellScheme.gradedIndex d ≤ U ∨ S.toCellScheme.gradedIndex d ≤ V)
    {w : Fin (S.sheetLayer k ε σ κ hS).card → Label.{u}}
    (hwU : (S.sheetLayer k ε σ κ hS).rows.IsLawfulBelow U (fun d ↦ w d))
    (hwV : (S.sheetLayer k ε σ κ hS).rows.IsLawfulBelow V (fun d ↦ w d)) :
    S.rows.IsLawfulBelow (univ, k) fun d ↦ w (Fin.castAdd _ d) :=
  CellScheme.Rows.IsLawfulBelow.glue (w := fun e ↦ w (Fin.castAdd _ e))
    ((isLawfulBelow_appendFullCells_iff hU).mp hwU)
    ((isLawfulBelow_appendFullCells_iff hV).mp hwV) fun d hd ↦ hcover d hd.2

/-- A boundary cell below `(univ, k)` is an old cell of grade at most `k`. -/
theorem exists_castAdd_eq_of_boundary_sheetLayer (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U)
    (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    {d : (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k)}
    (hd : (d : Fin (S.sheetLayer k ε σ κ hS).card) ∈
        (S.sheetLayer k ε σ κ hS).toCellScheme.below U ∨
      (d : Fin (S.sheetLayer k ε σ κ hS).card) ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below V) :
    ∃ e, ∃ he : S.toCellScheme.grade e ≤ k,
      d = ⟨Fin.castAdd _ e, castAdd_mem_below_sheetLayer he⟩ := by
  obtain ⟨e, he⟩ := hd.elim (exists_castAdd_eq_sheetLayer hU) (exists_castAdd_eq_sheetLayer hV)
  have hge : S.toCellScheme.grade e ≤ k := by
    have := d.2.2
    rw [← he] at this
    exact (appendFullCellsScheme_grade_castAdd S k _ e).symm.trans_le this
  exact ⟨e, hge, Subtype.ext he.symm⟩

/-- **Extension from the boundary at the cap `⊥`**, when every orbit code of a labelling lawful
below `(univ, k)` is the entry of a new cell. -/
theorem extendsFromBoundary_bot_sheetLayer (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ)
    (htemp : ∀ b ∈ S.catalogue k, ∃ j₀, ε j₀ = b)
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hcover : ∀ d, S.toCellScheme.grade d ≤ k →
      S.toCellScheme.gradedIndex d ≤ U ∨ S.toCellScheme.gradedIndex d ≤ V) :
    (S.sheetLayer k ε σ κ hS).rows.ExtendsFromBoundary U V (univ, k) ⊥ fun _ ↦ ⊥ := by
  intro w hwU hwV _
  have hp := isLawfulBelow_castAdd_of_boundary_sheetLayer hU hV hcover hwU hwV
  obtain ⟨j₀, hj₀⟩ := htemp _
    (orbitCode_splice_bot_mem_catalogue (p := fun d ↦ w (Fin.castAdd _ d)) hp)
  obtain ⟨r, hr, hre, -⟩ := exists_isLawfulBelow_sheetLayer (hS := hS) (σ := σ) hε hκ hκr hj₀
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨e, he, rfl⟩ := exists_castAdd_eq_of_boundary_sheetLayer hU hV hd
  exact hre e he

/-- **Extension from the boundary through a sheet layer at a short positive cap, from a fill below
it**, along the row of a new cell `j`, given for every fill a template in the sheet of `j` or a cap
at most that of `j` (as `Scheme.extendsFromBoundary_fieldLayer_of_fill`). -/
theorem extendsFromBoundary_sheetLayer_of_fill (hε : ∀ i, ε i ∈ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ)
    (hU : ¬ ((univ : Finset (Fin n)), k) ≤ U) (hV : ¬ ((univ : Finset (Fin n)), k) ≤ V)
    (hUk : U.2 ≤ k) (hVk : V.2 ≤ k)
    {h : Label.{u}} (hh : IsSelfVisible k h) (hs : IsShort k h) (hbot : ⊥ < h)
    {u : Fin (S.sheetLayer k ε σ κ hS).card}
    (hu : (S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex u = (univ, k))
    (hfill : ∀ a ∈ S.catalogue k, ∀ w : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow U (fun e ↦ w e) → S.rows.IsLawfulBelow V (fun e ↦ w e) →
      (∀ e, e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V →
        min (w e) h = min (a e) h) →
      ∃ g : Fin S.card → Label.{u}, S.rows.IsLawfulBelow (univ, k) (fun e ↦ g e) ∧
        (∀ e, e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V → g e = w e) ∧
        ∀ e ∈ S.toCellScheme.below (univ, k), min (g e) h = min (a e) h)
    (htemp : ∀ j, Fin.natAdd S.card j = u → ∀ g : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow (univ, k) (fun e ↦ g e) →
      (∀ e ∈ S.toCellScheme.below (univ, k), min (g e) h = min (ε j e) h) →
      ∃ j₀, ε j₀ = orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g) ∧
        (σ j₀ = σ j ∨ h ≤ κ (ε j))) :
    (S.sheetLayer k ε σ κ hS).rows.ExtendsFromBoundary U V (univ, k) h
      ((S.sheetLayer k ε σ κ hS).rows.rowBelow u hu) := by
  intro w hwU hwV hwS
  obtain ⟨j, rfl⟩ := exists_natAdd_eq_sheetLayer hu
  set a := ε j
  have ha : a ∈ S.catalogue k := hε j
  have hrowBelow (d : (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k)) :
      (S.sheetLayer k ε σ κ hS).rows.rowBelow (Fin.natAdd _ j) hu d =
        S.sheetRow k ε σ κ j d.1 :=
    sheetLayer_row_natAdd (hS := hS) j _
  have hw₁U : S.rows.IsLawfulBelow U fun e ↦ w (Fin.castAdd _ e) :=
    (isLawfulBelow_appendFullCells_iff (S := S) (k := k) (h := hS) (v := w) hU).mp hwU
  have hw₁V : S.rows.IsLawfulBelow V fun e ↦ w (Fin.castAdd _ e) :=
    (isLawfulBelow_appendFullCells_iff (S := S) (k := k) (h := hS) (v := w) hV).mp hwV
  have hmem {X : Finset (Fin n) × ℕ} (e : Fin S.card) :
      Fin.castAdd M e ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below X ↔
        e ∈ S.toCellScheme.below X := by
    rw [CellScheme.mem_below, CellScheme.mem_below, appendFullCellsScheme_gradedIndex_castAdd]
  have hag (e : Fin S.card)
      (he : e ∈ S.toCellScheme.below U ∨ e ∈ S.toCellScheme.below V) :
      min (w (Fin.castAdd _ e)) h = min (a e) h := by
    have hle : S.toCellScheme.grade e ≤ k :=
      he.elim (fun h' ↦ h'.2.trans hUk) fun h' ↦ h'.2.trans hVk
    have := hwS ⟨_, castAdd_mem_below_sheetLayer (hS := hS) hle⟩
      (he.imp (hmem e).mpr (hmem e).mpr)
    rwa [hrowBelow, sheetRow_castAdd] at this
  obtain ⟨g, hg, hgw, hga⟩ := hfill a ha (fun e ↦ w (Fin.castAdd _ e)) hw₁U hw₁V hag
  obtain ⟨j₀, hj₀, hσ⟩ := htemp j rfl g hg hga
  obtain ⟨r, hr, hrg, hrS⟩ := exists_extension_sheetLayer (hS := hS) hε hκ hκr hh hs hbot
    (fun d hd ↦ hga d ⟨subset_univ _, hd⟩) hj₀ hσ
  refine ⟨r, hr, fun d hd ↦ ?_, fun d ↦ by rw [hrowBelow]; exact hrS d⟩
  obtain ⟨e, he, rfl⟩ := exists_castAdd_eq_of_boundary_sheetLayer (hS := hS) hU hV hd
  rw [hrg e he]
  exact hgw e (hd.imp (hmem e).mp (hmem e).mp)

/-! ### Leaves and marked cells -/

variable (S k) in
/-- The members of a set `Mk` of labellings of the old cells, in the order of `Finset.equivFin`. -/
noncomputable def markEntry (Mk : Finset (Fin S.card → Label.{u})) (m : Fin Mk.card) :
    Fin S.card → Label.{u} :=
  (Mk.equivFin.symm m).1

/-- A mark entry lies in its set. -/
theorem markEntry_mem (Mk : Finset (Fin S.card → Label.{u})) (m : Fin Mk.card) :
    S.markEntry Mk m ∈ Mk :=
  (Mk.equivFin.symm m).2

/-- Every member of `Mk` is a mark entry. -/
theorem exists_markEntry_eq {Mk : Finset (Fin S.card → Label.{u})} {e : Fin S.card → Label.{u}}
    (he : e ∈ Mk) : ∃ m, S.markEntry Mk m = e :=
  ⟨Mk.equivFin ⟨e, he⟩, by simp [markEntry]⟩

variable (S k) in
/-- The entries of the leaf-and-marked layer: the catalogue entries (the leaves), then the members
of `Mk` (the marked cells). -/
noncomputable def markedEntry (Mk : Finset (Fin S.card → Label.{u})) :
    Fin ((S.catalogue k).card + Mk.card) → Fin S.card → Label.{u} :=
  Fin.append (S.catalogueEntry k) (S.markEntry Mk)

/-- The sheets of the leaf-and-marked layer: `false` at the leaves, `true` at the marked cells. -/
def markedSheet (C m : ℕ) : Fin (C + m) → Bool :=
  Fin.append (fun _ ↦ false) fun _ ↦ true

@[simp] theorem markedEntry_castAdd (Mk : Finset (Fin S.card → Label.{u}))
    (i : Fin (S.catalogue k).card) :
    S.markedEntry k Mk (Fin.castAdd Mk.card i) = S.catalogueEntry k i :=
  Fin.append_left _ _ i

@[simp] theorem markedEntry_natAdd (Mk : Finset (Fin S.card → Label.{u})) (m : Fin Mk.card) :
    S.markedEntry k Mk (Fin.natAdd (S.catalogue k).card m) = S.markEntry Mk m :=
  Fin.append_right _ _ m

@[simp] theorem markedSheet_castAdd {C m : ℕ} (i : Fin C) :
    markedSheet C m (Fin.castAdd m i) = false :=
  Fin.append_left _ _ i

@[simp] theorem markedSheet_natAdd {C m : ℕ} (i : Fin m) :
    markedSheet C m (Fin.natAdd C i) = true :=
  Fin.append_right _ _ i

/-- The entries of the leaf-and-marked layer lie in the catalogue when `Mk` does. -/
theorem markedEntry_mem {Mk : Finset (Fin S.card → Label.{u})} (hMk : Mk ⊆ S.catalogue k)
    (i : Fin ((S.catalogue k).card + Mk.card)) : S.markedEntry k Mk i ∈ S.catalogue k := by
  induction i using Fin.addCases with
  | left i => rw [markedEntry_castAdd]; exact catalogueEntry_mem i
  | right m => rw [markedEntry_natAdd]; exact hMk (markEntry_mem Mk m)

variable (S k) in
/-- **The leaf-and-marked layer** at grade `k`: a leaf for every entry of the canonical catalogue
and a marked cell for every member of `Mk`, the cross readings of leaves and marked cells capped by
`κ`. -/
noncomputable abbrev markedLayer (Mk : Finset (Fin S.card → Label.{u}))
    (κ : (Fin S.card → Label.{u}) → Label.{u})
    (hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d) : Scheme.{u} n :=
  S.sheetLayer k (S.markedEntry k Mk) (markedSheet _ _) κ hS

/-- **Every marked cell reads the old cells by its member of `Mk`.** -/
theorem markedLayer_row_mark_castAdd {Mk : Finset (Fin S.card → Label.{u})} (m : Fin Mk.card)
    (d : Fin S.card) :
    S.sheetRow k (S.markedEntry k Mk) (markedSheet _ _) κ (Fin.natAdd _ m) (Fin.castAdd _ d) =
      S.markEntry Mk m d := by
  rw [sheetRow_castAdd, markedEntry_natAdd]

/-- **A predicate on the reading of the old cells holds at every marked cell** when it holds on
`Mk`. -/
theorem markedLayer_mark_reads {Mk : Finset (Fin S.card → Label.{u})}
    {P : (Fin S.card → Label.{u}) → Prop} (hP : ∀ e ∈ Mk, P e) (m : Fin Mk.card) :
    P fun d ↦
      S.sheetRow k (S.markedEntry k Mk) (markedSheet _ _) κ (Fin.natAdd _ m) (Fin.castAdd _ d) := by
  simp only [markedLayer_row_mark_castAdd]
  exact hP _ (markEntry_mem Mk m)

/-- Every catalogue entry is the entry of a leaf. -/
theorem exists_leaf_eq {Mk : Finset (Fin S.card → Label.{u})} {b : Fin S.card → Label.{u}}
    (hb : b ∈ S.catalogue k) :
    ∃ j₀, S.markedEntry k Mk j₀ = b ∧ markedSheet _ Mk.card j₀ = false := by
  obtain ⟨i, rfl⟩ := exists_catalogueEntry_eq hb
  exact ⟨Fin.castAdd _ i, markedEntry_castAdd Mk i, markedSheet_castAdd i⟩

/-- Every member of `Mk` is the entry of a marked cell. -/
theorem exists_mark_eq {Mk : Finset (Fin S.card → Label.{u})} {b : Fin S.card → Label.{u}}
    (hb : b ∈ Mk) :
    ∃ j₀, S.markedEntry k Mk j₀ = b ∧ markedSheet (S.catalogue k).card Mk.card j₀ = true := by
  obtain ⟨m, rfl⟩ := exists_markEntry_eq hb
  exact ⟨Fin.natAdd _ m, markedEntry_natAdd Mk m, markedSheet_natAdd m⟩

/-- **Marked closure**: a catalogue entry that agrees with a member `e` of `Mk` capped at a short
positive cap above the cap of `e` lies in `Mk`.  It is what a lift along a marked cell above its
cap asks; at the caps at most the cap the leaves serve. -/
def MarkedClosed (S : Scheme.{u} n) (k : ℕ) (Mk : Finset (Fin S.card → Label.{u}))
    (κ : (Fin S.card → Label.{u}) → Label.{u}) : Prop :=
  ∀ e ∈ Mk, ∀ b ∈ S.catalogue k, ∀ h : Label.{u}, IsSelfVisible k h → IsShort k h → ⊥ < h →
    ¬ h ≤ κ e → (∀ d, min (b d) h = min (e d) h) → b ∈ Mk

/-- **Templates in the leaf-and-marked layer.**  For a lift along the new cell `j` at a short
positive cap `h` of a labelling `g` lawful below `(univ, k)` that agrees with the entry of `j`
capped at `h`, the orbit code of the splice of `g` is the entry of a new cell in the sheet of `j`
or `h` is at most the cap of `j`: a leaf along a leaf or at a cap at most the cap, and a marked
cell by marked closure otherwise. -/
theorem exists_template_markedLayer {Mk : Finset (Fin S.card → Label.{u})}
    (hMk : Mk ⊆ S.catalogue k) (hcl : MarkedClosed S k Mk κ) {h : Label.{u}}
    (hh : IsSelfVisible k h) (hs : IsShort k h) (hbot : ⊥ < h)
    (j : Fin ((S.catalogue k).card + Mk.card)) {g : Fin S.card → Label.{u}}
    (hg : S.rows.IsLawfulBelow (univ, k) fun e ↦ g e)
    (hga : ∀ e ∈ S.toCellScheme.below (univ, k), min (g e) h = min (S.markedEntry k Mk j e) h) :
    ∃ j₀, S.markedEntry k Mk j₀ = orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) g) ∧
      (markedSheet _ _ j₀ = markedSheet _ _ j ∨ h ≤ κ (S.markedEntry k Mk j)) := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) g
  have hb : orbitCode k t ∈ S.catalogue k := orbitCode_splice_bot_mem_catalogue hg
  induction j using Fin.addCases with
  | left i =>
    obtain ⟨j₀, hj₀, hσ⟩ := exists_leaf_eq (Mk := Mk) hb
    exact ⟨j₀, hj₀, .inl (by rw [hσ, markedSheet_castAdd])⟩
  | right m =>
    by_cases hκm : h ≤ κ (S.markedEntry k Mk (Fin.natAdd _ m))
    · obtain ⟨j₀, hj₀, -⟩ := exists_leaf_eq (Mk := Mk) hb
      exact ⟨j₀, hj₀, .inr hκm⟩
    -- Above the cap, the orbit code lies in `Mk` by marked closure.
    set e := S.markedEntry k Mk (Fin.natAdd _ m) with he_def
    have he : e ∈ Mk := by rw [he_def, markedEntry_natAdd]; exact markEntry_mem Mk m
    obtain ⟨-, heup, hee⟩ := mem_catalogue.mp (hMk he)
    have hagt (d : Fin S.card) : min (t d) h = min (e d) h := by
      by_cases hd : S.toCellScheme.grade d ≤ k
      · have htd : t d = g d := CellScheme.splice_of_le hd
        rw [htd]
        exact hga d ⟨subset_univ _, hd⟩
      · have htd : t d = ⊥ := CellScheme.splice_of_lt (not_le.mp hd)
        rw [htd, heup d (not_le.mp hd)]
    have hba (d : Fin S.card) : min (orbitCode k t d) h = min (e d) h :=
      min_orbitCode_eq hh hs hee hagt d
    obtain ⟨j₀, hj₀, hσ⟩ := exists_mark_eq (k := k) (hcl e he _ hb h hh hs hbot hκm hba)
    exact ⟨j₀, hj₀, .inl (by rw [hσ, markedSheet_natAdd])⟩

end VaughtConjecture.Scheme

/-! ### A separating fill in a sheet layer -/

namespace VaughtConjecture.Scheme

open Finset Label

variable {n k M : ℕ} {S : Scheme.{u} n} {ε : Fin M → Fin S.card → Label.{u}}
  {σ : Fin M → Bool} {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **A separating fill forces a top reading the marker above `x` in a sheet layer.**  Let `q` be a
lawful section of a sheet layer, `j` a new cell labelled `⊤` whose entry has `ε j r ≤ ε j x`, with
`r` an old cell of grade `k` labelled `⊤`, `x` one of grade at most `k`, and `ε j r ≠ ⊥`.
Given a fill `p` of the old cells agreeing with `ε j` capped at `ε j r` at the cells of grade at
most `k`, with `p x < p r`, and a template for the lift along `j` at that cap, some new cell `j''`
labelled `⊤` has `ε j'' x < ε j'' r`. -/
theorem exists_top_sheetRow_lt (hε : ∀ i, ε i ∈ S.catalogue k) (hκ : ∀ e, κ e ∈ S.fieldGrid k)
    (hκr : CapRespects S k κ) {q : Fin (S.sheetLayer k ε σ κ hS).card → Label.{u}}
    (hq : (S.sheetLayer k ε σ κ hS).rows.IsLawful q) {j : Fin M} {x r : Fin S.card}
    (hgr : S.toCellScheme.grade r = k) (hgx : S.toCellScheme.grade x ≤ k)
    (hqj : q (Fin.natAdd S.card j) = ⊤) (hqr : q (Fin.castAdd M r) = ⊤)
    (hread : ε j r ≤ ε j x) (hτ : ⊥ < ε j r) {p : Fin S.card → Label.{u}}
    (hag : ∀ d, S.toCellScheme.grade d ≤ k → min (p d) (ε j r) = min (ε j d) (ε j r))
    (hlt : p x < p r) {j₀ : Fin M}
    (hj₀ : ε j₀ = orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p))
    (hσ : σ j₀ = σ j ∨ ε j r ≤ κ (ε j)) :
    ∃ j'', q (Fin.natAdd S.card j'') = ⊤ ∧ ε j'' x < ε j'' r := by
  set τ := ε j r
  have hh : IsSelfVisible k τ := by
    have h := (mem_catalogue.mp (hε j)).1.orderly r
    rwa [hgr] at h
  have hs : IsShort k τ := isShort_of_mem_codeGrid (mem_codeGrid_of_mem_catalogue (hε j) r)
  obtain ⟨w₀, hw₀, hw₀p, hw₀S⟩ := exists_extension_sheetLayer (hS := hS) hε hκ hκr hh hs hτ hag
    hj₀ hσ
  have hb : (S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card j) =
      ((univ : Finset (Fin n)), k) :=
    appendFullCellsScheme_gradedIndex_natAdd S k _ j
  have hmem (y : Fin (S.sheetLayer k ε σ κ hS).card)
      (hy : y ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below
        ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card j))) :
      y ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k) := hb ▸ hy
  have hxb : Fin.castAdd M x ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below
      ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card j)) := by
    rw [hb]
    exact castAdd_mem_below_sheetLayer hgx
  have hrb : Fin.castAdd M r ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below
      ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card j)) := by
    rw [hb]
    exact castAdd_mem_below_sheetLayer hgr.le
  set w := CellScheme.Rows.extendBot ((univ : Finset (Fin n)), k) w₀
  have hwy (y) (hy : y ∈ (S.sheetLayer k ε σ κ hS).toCellScheme.below (univ, k)) :
      w y = w₀ ⟨y, hy⟩ := CellScheme.Rows.extendBot_of_mem w₀ hy
  have hw : (S.sheetLayer k ε σ κ hS).rows.IsLawfulBelow
      ((S.sheetLayer k ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card j))
      fun d ↦ w d := by
    rw [hb]
    exact CellScheme.Rows.isLawfulBelow_extendBot.mpr hw₀
  have hrowj (y) (hy) : (S.sheetLayer k ε σ κ hS).rows.row (Fin.natAdd S.card j) ⟨y, hy⟩ =
      S.sheetRow k ε σ κ j y := sheetLayer_row_natAdd j _
  obtain ⟨v, hxv, hrv, hv, hqv, hlt'⟩ := hq.exists_top_row_lt hxb hrb
    (by rw [appendFullCellsScheme_grade_castAdd, appendFullCellsScheme_grade_natAdd, hgr])
    (by rw [appendFullCellsScheme_grade_castAdd, appendFullCellsScheme_grade_castAdd, hgr]
        exact hgx)
    hqj hqr (by rw [hrowj, hrowj, sheetRow_castAdd, sheetRow_castAdd]; exact hread) hw
    (fun y hy ↦ by
      rw [hrowj, hrowj, sheetRow_castAdd, hwy y (hmem y hy)]
      exact hw₀S _)
    (by
      rw [hwy _ (hmem _ hxb), hwy _ (hmem _ hrb), hw₀p x hgx, hw₀p r hgr.le]
      exact hlt)
  obtain ⟨j'', rfl⟩ := exists_natAdd_eq_sheetLayer (hb ▸ hv : _ = ((univ : Finset (Fin n)), k))
  refine ⟨j'', hqv, ?_⟩
  rwa [sheetLayer_row_natAdd, sheetLayer_row_natAdd, sheetRow_castAdd, sheetRow_castAdd] at hlt'

end VaughtConjecture.Scheme

/-! ### A marked cell read as `⊥` at every leaf -/

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

variable {n k : ℕ} {S : Scheme.{u} n} {Mk : Finset (Fin S.card → Label.{u})}
  {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **A marked cell whose row is `⊥` at every leaf has cap `⊥`.**  The leaf with the entry of the
marked cell is read at the cross height `min (agreement height) (cap)`, and the agreement height of
an entry with itself is the top point `gridPoint k (2 * S.card + 2)` of the field grid, above every
cap in the field grid. -/
theorem markedLayer_cap_eq_bot_of_row_leaf (hMk : Mk ⊆ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (m : Fin Mk.card)
    (hleaf : ∀ (i : Fin (S.catalogue k).card) (t), (S.markedLayer k Mk κ hS).rows.row
      (Fin.natAdd S.card (Fin.natAdd _ m)) t = ⊥ ∨
        t.1 ≠ Fin.natAdd S.card (Fin.castAdd Mk.card i)) :
    κ (S.markEntry Mk m) = ⊥ := by
  obtain ⟨j₀, hj₀, hσ⟩ := exists_leaf_eq (Mk := Mk) (hMk (markEntry_mem Mk m))
  obtain ⟨i, rfl⟩ : ∃ i, Fin.castAdd Mk.card i = j₀ := by
    induction j₀ using Fin.addCases with
    | left i => exact ⟨i, rfl⟩
    | right m' => rw [markedSheet_natAdd] at hσ; exact absurd hσ (by decide)
  have hmem : Fin.natAdd S.card (Fin.castAdd Mk.card i) ∈
      (S.markedLayer k Mk κ hS).toCellScheme.below
        ((S.markedLayer k Mk κ hS).toCellScheme.gradedIndex
          (Fin.natAdd S.card (Fin.natAdd _ m))) := by
    rw [CellScheme.mem_below, appendFullCellsScheme_gradedIndex_natAdd,
      appendFullCellsScheme_gradedIndex_natAdd]
  rcases hleaf i ⟨_, hmem⟩ with h | h
  · rw [sheetLayer_row_natAdd, sheetRow_natAdd, crossHeight_of_ne (by simp), hj₀,
      markedEntry_natAdd, agreementHeight_self (gridPoint_mem_grid le_rfl)
        fun x hx ↦ le_gridPoint_of_mem_grid hx,
      min_eq_right (le_gridPoint_of_mem_grid (hκ _))] at h
    exact h
  · exact absurd rfl h

/-- **A marked cell that reads only marked cells has cap `⊥`**: its row is `⊥` at every leaf
(`Scheme.markedLayer_cap_eq_bot_of_row_leaf`). -/
theorem markedLayer_cap_eq_bot_of_readsOnly (hMk : Mk ⊆ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (m : Fin Mk.card) {T : Set (Fin (S.markedLayer k Mk κ hS).card)}
    (honly : (S.markedLayer k Mk κ hS).rows.ReadsOnly (Fin.natAdd S.card (Fin.natAdd _ m)) T)
    (hT : ∀ i : Fin (S.catalogue k).card, Fin.natAdd S.card (Fin.castAdd Mk.card i) ∉ T) :
    κ (S.markEntry Mk m) = ⊥ := by
  refine markedLayer_cap_eq_bot_of_row_leaf (hS := hS) hMk hκ m fun i t ↦ ?_
  by_cases ht : t.1 = Fin.natAdd S.card (Fin.castAdd Mk.card i)
  · left
    have hgi : (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex t.1 =
        (S.markedLayer k Mk κ hS).toCellScheme.gradedIndex
          (Fin.natAdd S.card (Fin.natAdd _ m)) := by
      rw [ht, appendFullCellsScheme_gradedIndex_natAdd, appendFullCellsScheme_gradedIndex_natAdd]
    have hne : t.1 ≠ Fin.natAdd S.card (Fin.natAdd _ m) := by
      rw [ht]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    have h := honly t.1 hgi hne (ht ▸ hT i)
    exact (S.markedLayer k Mk κ hS).rows.row_congr rfl rfl |>.trans h
  · exact .inr ht

/-- **A marked cell of cap `⊥` is `⊥` in a lawful extension of every labelling**: every labelling
`p` lawful below `(univ, k)` in `S` extends, unchanged at the old cells of grade at most `k`, to a
labelling lawful below `(univ, k)` in the leaf-and-marked layer that is `⊥` at the marked cell.  It
is the extension at `⊥` through the leaf of the orbit code of the splice of `p`. -/
theorem exists_isLawfulBelow_markedLayer_eq_bot (hMk : Mk ⊆ S.catalogue k)
    (hκ : ∀ e, κ e ∈ S.fieldGrid k) (hκr : CapRespects S k κ) (m : Fin Mk.card)
    (hm : κ (S.markEntry Mk m) = ⊥) {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) :
    ∃ r : (S.markedLayer k Mk κ hS).toCellScheme.below (univ, k) → Label.{u},
      (S.markedLayer k Mk κ hS).rows.IsLawfulBelow (univ, k) r ∧
        (∀ d (hd : S.toCellScheme.grade d ≤ k),
          r ⟨Fin.castAdd _ d, castAdd_mem_below_sheetLayer hd⟩ = p d) ∧
        r ⟨Fin.natAdd S.card (Fin.natAdd _ m), natAdd_mem_below_sheetLayer _⟩ = ⊥ := by
  set b := orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p)
  have hb : b ∈ S.catalogue k := orbitCode_splice_bot_mem_catalogue hp
  obtain ⟨j₀, hj₀, hσ⟩ := exists_leaf_eq (Mk := Mk) hb
  obtain ⟨r, hr, hrp, hrx⟩ := exists_isLawfulBelow_sheetLayer (hS := hS)
    (markedEntry_mem hMk) hκ hκr (σ := markedSheet _ _) hj₀
  refine ⟨r, hr, hrp, ?_⟩
  rw [hrx, sheetRow_natAdd, crossHeight_of_ne (by rw [hσ, markedSheet_natAdd]; decide), hj₀,
    markedEntry_natAdd]
  -- the cross height of the leaf and the marked cell is `⊥`
  set e := S.markEntry Mk m
  have he : e ∈ S.catalogue k := hMk (markEntry_mem Mk m)
  obtain ⟨hA, hAag⟩ := agreementHeight_spec (bot_mem_grid k (2 * S.card + 2)) b e
  have hcross : min (agreementHeight (S.fieldGrid k) b e) (κ b) = ⊥ := by
    rcases eq_or_ne (agreementHeight (S.fieldGrid k) b e) ⊥ with h0 | h0
    · rw [h0]
      exact min_eq_left bot_le
    have hcap := hκr b hb e he _ (isSelfVisible_of_mem_grid hA) (isShort_of_mem_grid hA) hAag
    rw [hm, min_bot_left, min_comm] at hcap
    exact hcap
  rw [hcross]
  exact orbitDecoder_bot

end VaughtConjecture.Scheme

end

-- VaughtConjecture.Extension.OrderedLayerStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.CompletionBelowFullGrade
-- import VaughtConjecture.Extension.Gluing
-- import VaughtConjecture.Extension.CanonicalCode
-- import VaughtConjecture.Extension.FieldLayer

/-!
# The ordered-layer step on five points

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`: the
ordered-layer step as a named hypothesis on an arbitrary seed, and the completion from it);
semantic contract, items 2–4.

Let `I` be a seed on five points (`m = 3`), with coatoms `C = {0, 1, 2, 3}` (`coatomC`) and
`D = {0, 1, 2, 4}` (`coatomD`).

**The layer scheme** (`layerScheme I ρ`).  Given *layer rows* `ρ k : Finset (Fin 5) × ℕ → Label`
for `k = 1, 2, 3, 4`, the layer scheme is the amalgam of `I` (its cells are the *old cells*,
`oldCell`) followed by one *new cell* at each graded face `(univ, k)` of full scope, `k = 1, …, 4`
(`newCell`), appended in that order; the row of the new cell at `(univ, k)` reads each cell below
it through its graded index, by `ρ k` (`row_newCell`).  The rows are read off graded indices: the
cells of one graded index are read at one value.  For the three seeds with compiled results
(`seed4`, `seed5`, `seedL`) the amalgam has one cell at each graded index, so this is no
restriction there.  The thin scheme of `VaughtConjecture.Extension.ThinScheme` is the layer scheme
of the rows `thinRow k ∘ thinKind`, by definition.

**The ordered-layer step** (`Seed.OrderedLayerStep I ρ`, a named hypothesis on the seed and the
rows).  Its fields are exactly what is not automatic in the layer scheme:

* the coding of the rows (`row_lt`): every value at a cell below the new cell is below `ω ^ 2`;
* the consistency of the new rows (`isLawfulBelow_row`): the labelling read off the graded indices
  by `ρ k` is lawful below `(univ, k)`;
* the capped lifts from the two coatoms into the full scope (`cappedLift_left`,
  `cappedLift_right`): from `(C, k)` and from `(D, k)` to `(univ, k)`, for `k = 1, …, 4`; these
  are the only lifts that need capping: every other lift of the layer scheme is a lift of the
  amalgam or a composite with one of them (`isBountiful_layerScheme`);
* a lawful labelling of the layer scheme extending the glued labelling of the amalgam
  (`exists_isLawful`).

**The completion** (`Seed.OrderedLayerStep.completion`): the ordered-layer step gives a completion
below the full grade of `I`; well-formedness, coding of the old rows, consistency of the old rows,
completeness below the full grade, and bountifulness from the capped lifts are proved here for
every seed.  Conversely, the ordered-layer step is exactly legality below the full grade of the
layer scheme together with a lawful extension of the glued labelling
(`Seed.orderedLayerStep_iff`), so the hypothesis is the exact content of a completion of this
shape: one new cell per graded face of full scope, rows read off graded indices.  The step is a
restriction of the completion of the seed, and the converse fails: the legal seed
`CrossedCouplingCounterexample.seedHG` has a completion below the full grade and no ordered-layer
step (`CrossedCouplingCounterexample.not_forall_hasOrderedLayerStep_of_nonempty`, module
`VaughtConjecture.Extension.CrossedCouplingCompletion`).  Several new cells at one graded face of
full scope, with rows read off cells, are the multi-layer step
(`VaughtConjecture.Extension.MultiLayerStep`).

**At `m = 3`** (`Seed.HasOrderedLayerStep`): a seed on five points with an ordered-layer step for
some rows has a completion below the full grade
(`Seed.HasOrderedLayerStep.nonempty_completionBelowFullGrade`).  The universal form
`∀ I, I.HasOrderedLayerStep` is refuted: the legal seed `CrossedCouplingCounterexample.seedHG` has
no ordered-layer step (`CrossedCouplingCounterexample.not_forall_hasOrderedLayerStep`, module
`VaughtConjecture.Extension.CrossedCouplingCounterexample`); no theorem is stated under the
universal form.  The ordered-layer step holds for the
seeds `seed4`, `seed5`, `seedL`, its mirror `seedLM`, and `seedLL`
(`VaughtConjecture.Extension.OrderedLayerExamples`, `ThinCompletionMirrorExamples`,
`ThinCompletionTLTL`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The completion has the shape of [Kni26, Definition 4.3.14] (the old cells kept, the new cells of
full scope), with one new cell per graded face of full scope; its rows are not those of that
definition, and neither printed proof of [Kni26, Lemma 4.3.16] or [Kni26, Lemma 4.3.20] is used.
-/

universe u

namespace VaughtConjecture.OrderedLayer

open Finset Label CellScheme

/-- **The top row**: the row of the new cell at `(univ, 4)` that reads only the cells of grade `4`,
at `ω + 4`. -/
noncomputable def topRow (X : Finset (Fin 5) × ℕ) : Label.{u} :=
  if X.2 = 4 then gridPoint 4 1 else ⊥

/-- **Layer rows** on five points: for each grade `k`, the row of the new cell at `(univ, k)`,
read off the graded indices of the cells below it. -/
abbrev LayerRows := ℕ → Finset (Fin 5) × ℕ → Label.{u}

/-- No cell of `S` lies above a pair `(univ, k)` with `j ≤ k`. -/
def NoneAbove (S : Scheme.{u} 5) (j : ℕ) : Prop :=
  ∀ k, j ≤ k → ∀ d, ¬ ((univ : Finset (Fin 5)), k) ≤ S.toCellScheme.gradedIndex d

/-- **Adding the new cell at `(univ, j)`**, whose row reads the graded indices by `r`. -/
noncomputable abbrev addLayerCell (S : Scheme.{u} 5) (j : ℕ)
    (r : Finset (Fin 5) × ℕ → Label.{u}) (h : NoneAbove S j) : Scheme.{u} 5 :=
  S.appendFullCell j (fun d ↦ r ((S.appendFullCellScheme j).gradedIndex d)) (h j le_rfl)

/-- After adding the new cell at `(univ, j)`, no cell lies above `(univ, k)` for `j < k`. -/
theorem noneAbove_addLayerCell {S : Scheme.{u} 5} {j : ℕ} {r : Finset (Fin 5) × ℕ → Label.{u}}
    (h : NoneAbove S j) : NoneAbove (addLayerCell S j r h) (j + 1) := by
  intro k hk d
  induction d using Fin.lastCases with
  | last =>
    rw [Scheme.appendFullCell_toCellScheme, Scheme.appendFullCellScheme_gradedIndex_last]
    exact fun h' ↦ by have := h'.2; simp only at this; omega
  | cast d =>
    rw [Scheme.appendFullCell_toCellScheme, Scheme.appendFullCellScheme_gradedIndex_castSucc]
    exact h k (by omega) d

/-- After appending cells at `(univ, j)`, no cell lies above `(univ, k)` for `j < k`. -/
theorem noneAbove_appendFullCells {S : Scheme.{u} 5} {j M : ℕ}
    {r : Fin M → Fin (S.card + M) → Label.{u}} (h : NoneAbove S j) :
    NoneAbove (S.appendFullCells j M r (h j le_rfl)) (j + 1) := by
  intro k hk d
  induction d using Fin.addCases with
  | left d =>
    -- The cell scheme of the appended scheme is `appendFullCellsScheme`.
    change ¬ _ ≤ (S.appendFullCellsScheme j M).gradedIndex _
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact h k (by omega) d
  | right i =>
    -- The cell scheme of the appended scheme is `appendFullCellsScheme`.
    change ¬ _ ≤ (S.appendFullCellsScheme j M).gradedIndex _
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact fun h' ↦ by have := h'.2; simp only at this; omega

variable {α : Ordinal.{u}} (I : Seed.{u} α 3) (ρ : LayerRows.{u})

/-- No cell of the amalgam has full scope. -/
theorem noneAbove_amalgam : NoneAbove I.amalgam.toScheme 1 :=
  fun k _ d ↦ I.not_univ_le k d

/-- The layer scheme with the new cells at `(univ, 1)` and `(univ, 2)`. -/
private noncomputable abbrev layerScheme₂ : Scheme.{u} 5 :=
  addLayerCell (addLayerCell I.amalgam.toScheme 1 (ρ 1) (noneAbove_amalgam I)) 2 (ρ 2)
    (noneAbove_addLayerCell _)

/-- **The layer scheme** of a seed `I` on five points with layer rows `ρ`: its amalgam, followed by
one new cell at each `(univ, k)`, `k = 1, 2, 3, 4`, whose row reads the graded indices by
`ρ k`. -/
noncomputable abbrev layerScheme : Scheme.{u} 5 :=
  addLayerCell (addLayerCell (layerScheme₂ I ρ) 3 (ρ 3) (noneAbove_addLayerCell _)) 4 (ρ 4)
    (noneAbove_addLayerCell _)

/-- The old cells: the cells of the amalgam. -/
noncomputable def oldCell (d : Fin I.amalgam.card) : Fin (layerScheme I ρ).card :=
  d.castSucc.castSucc.castSucc.castSucc

/-- The new cell at `(univ, k)`, for `k = 1, 2, 3, 4`. -/
noncomputable def newCell : ℕ → Fin (layerScheme I ρ).card
  | 1 => (Fin.last _).castSucc.castSucc.castSucc
  | 2 => (Fin.last _).castSucc.castSucc
  | 3 => (Fin.last _).castSucc
  | _ => Fin.last _

variable {I ρ}

/-- The old cells keep their graded indices. -/
@[simp] theorem gradedIndex_oldCell (d : Fin I.amalgam.card) :
    (layerScheme I ρ).toCellScheme.gradedIndex (oldCell I ρ d) =
      I.amalgam.toCellScheme.gradedIndex d := by
  simp [oldCell]

/-- The new cell at `(univ, k)` has graded index `(univ, k)`. -/
theorem gradedIndex_newCell {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ k) = (univ, k) := by
  rcases k with _ | _ | _ | _ | _ | k
  all_goals try omega
  all_goals simp only [newCell, Scheme.appendFullCellScheme_gradedIndex_castSucc]
  all_goals exact Scheme.appendFullCellScheme_gradedIndex_last _ _

/-- The row of the cell appended by `addLayerCell` reads the graded indices by `r`. -/
theorem row_last_addLayerCell {S : Scheme.{u} 5} {j : ℕ} {r : Finset (Fin 5) × ℕ → Label.{u}}
    {h : NoneAbove S j}
    (t : (addLayerCell S j r h).toCellScheme.below
      ((addLayerCell S j r h).toCellScheme.gradedIndex (Fin.last _))) :
    (addLayerCell S j r h).rows.row (Fin.last _) t =
      r ((addLayerCell S j r h).toCellScheme.gradedIndex t.1) :=
  Scheme.appendFullCell_row_last t

/-- A row read off the graded indices stays so after adding a new cell. -/
theorem row_castSucc_addLayerCell {S : Scheme.{u} 5} {j : ℕ}
    {r : Finset (Fin 5) × ℕ → Label.{u}} {hS : NoneAbove S j}
    {s : Fin S.card} {σ : Finset (Fin 5) × ℕ → Label.{u}}
    (hs : ∀ t, S.rows.row s t = σ (S.toCellScheme.gradedIndex t.1))
    (t : (addLayerCell S j r hS).toCellScheme.below
      ((addLayerCell S j r hS).toCellScheme.gradedIndex s.castSucc)) :
    (addLayerCell S j r hS).rows.row s.castSucc t =
      σ ((addLayerCell S j r hS).toCellScheme.gradedIndex t.1) :=
  Scheme.row_castSucc_eq hs t

/-- **The row of the new cell at `(univ, k)` reads the graded indices by `ρ k`.** -/
theorem row_newCell {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (t : (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ k))) :
    (layerScheme I ρ).rows.row (newCell I ρ k) t =
      ρ k ((layerScheme I ρ).toCellScheme.gradedIndex t.1) := by
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · exact row_castSucc_addLayerCell (σ := ρ 1) (row_castSucc_addLayerCell (σ := ρ 1)
      (row_castSucc_addLayerCell (σ := ρ 1) row_last_addLayerCell)) t
  · exact row_castSucc_addLayerCell (σ := ρ 2)
      (row_castSucc_addLayerCell (σ := ρ 2) row_last_addLayerCell) t
  · exact row_castSucc_addLayerCell (σ := ρ 3) row_last_addLayerCell t
  · exact row_last_addLayerCell t

/-- The row of the new cell at `(univ, k)`, as a function. -/
theorem row_newCell_eq {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (layerScheme I ρ).rows.row (newCell I ρ k) =
      fun t ↦ ρ k ((layerScheme I ρ).toCellScheme.gradedIndex t.1) :=
  funext (row_newCell hk1 hk4)

/-! ### The old cells -/

/-- The old cells of a scheme form a lower embedding into the scheme with a new cell. -/
theorem isLowerEmbedding_addLayerCell (S : Scheme.{u} 5) (j : ℕ)
    (r : Finset (Fin 5) × ℕ → Label.{u}) (h : NoneAbove S j) :
    S.toCellScheme.IsLowerEmbedding (addLayerCell S j r h).toCellScheme Fin.castSucc :=
  Scheme.isLowerEmbedding_castSucc _ _ _

/-- The rows pull back along the old cells. -/
theorem comap_rows_addLayerCell (S : Scheme.{u} 5) (j : ℕ) (r : Finset (Fin 5) × ℕ → Label.{u})
    (h : NoneAbove S j) :
    (addLayerCell S j r h).rows.comap (isLowerEmbedding_addLayerCell S j r h) = S.rows :=
  Scheme.comap_rows_castSucc

variable (I ρ) in
/-- **The old cells form a lower embedding** of the amalgam into the layer scheme. -/
theorem isLowerEmbedding_oldCell :
    I.amalgam.toCellScheme.IsLowerEmbedding (layerScheme I ρ).toCellScheme (oldCell I ρ) :=
  (isLowerEmbedding_addLayerCell _ 4 _ (noneAbove_addLayerCell _)).comp
    ((isLowerEmbedding_addLayerCell _ 3 _ (noneAbove_addLayerCell _)).comp
      ((isLowerEmbedding_addLayerCell _ 2 _ (noneAbove_addLayerCell _)).comp
        (isLowerEmbedding_addLayerCell _ 1 _ (noneAbove_amalgam I))))

/-- **The rows of the layer scheme pull back to those of the amalgam** along the old cells. -/
theorem comap_rows_oldCell :
    (layerScheme I ρ).rows.comap (isLowerEmbedding_oldCell I ρ) = I.amalgam.rows := by
  -- Unfold the embedding of the old cells into the composite of the four one-cell embeddings.
  change (layerScheme I ρ).rows.comap
    ((isLowerEmbedding_addLayerCell _ 4 _ (noneAbove_addLayerCell _)).comp
      ((isLowerEmbedding_addLayerCell _ 3 _ (noneAbove_addLayerCell _)).comp
        ((isLowerEmbedding_addLayerCell _ 2 _ (noneAbove_addLayerCell _)).comp
          (isLowerEmbedding_addLayerCell _ 1 _ (noneAbove_amalgam I))))) = _
  rw [← CellScheme.Rows.comap_comap, comap_rows_addLayerCell, ← CellScheme.Rows.comap_comap,
    comap_rows_addLayerCell, ← CellScheme.Rows.comap_comap, comap_rows_addLayerCell,
    comap_rows_addLayerCell]
  all_goals first
    | exact isLowerEmbedding_addLayerCell _ _ _ _
    | exact (isLowerEmbedding_addLayerCell _ _ _ _).comp (isLowerEmbedding_addLayerCell _ _ _ _)
    | exact (isLowerEmbedding_addLayerCell _ _ _ _).comp
        ((isLowerEmbedding_addLayerCell _ _ _ _).comp (isLowerEmbedding_addLayerCell _ _ _ _))

/-- The old cells keep their scopes. -/
@[simp] theorem scope_oldCell (d : Fin I.amalgam.card) :
    (layerScheme I ρ).toCellScheme.scope (oldCell I ρ d) = I.amalgam.toCellScheme.scope d :=
  congrArg Prod.fst (gradedIndex_oldCell d)

/-- The old cells keep their grades. -/
@[simp] theorem grade_oldCell (d : Fin I.amalgam.card) :
    (layerScheme I ρ).toCellScheme.grade (oldCell I ρ d) = I.amalgam.toCellScheme.grade d :=
  congrArg Prod.snd (gradedIndex_oldCell d)

/-- The new cells have full scope. -/
theorem scope_newCell {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (layerScheme I ρ).toCellScheme.scope (newCell I ρ k) = univ :=
  congrArg Prod.fst (gradedIndex_newCell hk1 hk4)

/-- The new cell at `(univ, k)` has grade `k`. -/
theorem grade_newCell {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (layerScheme I ρ).toCellScheme.grade (newCell I ρ k) = k :=
  congrArg Prod.snd (gradedIndex_newCell hk1 hk4)

/-- **Every cell of the layer scheme is old or one of the four new cells.** -/
theorem cell_cases (z : Fin (layerScheme I ρ).card) :
    (∃ d, z = oldCell I ρ d) ∨ z = newCell I ρ 1 ∨ z = newCell I ρ 2 ∨ z = newCell I ρ 3 ∨
      z = newCell I ρ 4 := by
  -- The layer scheme has the cells of the amalgam and four more, so `Fin.lastCases` applies.
  change Fin (I.amalgam.card + 1 + 1 + 1 + 1) at z
  induction z using Fin.lastCases with
  | last => exact .inr (.inr (.inr (.inr rfl)))
  | cast z =>
    induction z using Fin.lastCases with
    | last => exact .inr (.inr (.inr (.inl rfl)))
    | cast z =>
      induction z using Fin.lastCases with
      | last => exact .inr (.inr (.inl rfl))
      | cast z =>
        induction z using Fin.lastCases with
        | last => exact .inr (.inl rfl)
        | cast d => exact .inl ⟨d, rfl⟩

/-- The scope of an old cell is not the ground set. -/
theorem scope_oldCell_ne (d : Fin I.amalgam.card) :
    (layerScheme I ρ).toCellScheme.scope (oldCell I ρ d) ≠ univ := by
  rw [scope_oldCell]; exact I.scope_ne_univ d

/-- A cell of scope other than the ground set is old. -/
theorem exists_eq_oldCell {z : Fin (layerScheme I ρ).card}
    (hz : (layerScheme I ρ).toCellScheme.scope z ≠ univ) : ∃ d, z = oldCell I ρ d := by
  rcases cell_cases z with h | rfl | rfl | rfl | rfl
  · exact h
  all_goals exact absurd (scope_newCell (by omega) (by omega)) hz

/-- A cell of full scope is one of the new cells. -/
theorem eq_newCell_of_scope {z : Fin (layerScheme I ρ).card}
    (hz : (layerScheme I ρ).toCellScheme.scope z = univ) :
    ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ z = newCell I ρ j := by
  rcases cell_cases z with ⟨d, rfl⟩ | rfl | rfl | rfl | rfl
  · exact absurd hz (scope_oldCell_ne d)
  · exact ⟨1, le_rfl, by omega, rfl⟩
  · exact ⟨2, by omega, by omega, rfl⟩
  · exact ⟨3, by omega, by omega, rfl⟩
  · exact ⟨4, by omega, le_rfl, rfl⟩

/-- The only cell at `(univ, k)` is the new cell. -/
theorem eq_newCell {z : Fin (layerScheme I ρ).card} {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hz : (layerScheme I ρ).toCellScheme.gradedIndex z = (univ, k)) : z = newCell I ρ k := by
  rcases cell_cases z with ⟨d, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [gradedIndex_oldCell] at hz
    exact absurd (congrArg Prod.fst hz) (I.scope_ne_univ d)
  all_goals
    rw [gradedIndex_newCell (by omega) (by omega)] at hz
    obtain ⟨-, hk⟩ := Prod.mk.inj hz
    subst hk
    rfl

/-- Every cell has grade at most `4`. -/
theorem grade_le_four (z : Fin (layerScheme I ρ).card) :
    (layerScheme I ρ).toCellScheme.grade z ≤ 4 := by
  rcases cell_cases z with ⟨d, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [grade_oldCell]; exact Nat.lt_succ_iff.mp (I.grade_lt d)
  all_goals rw [grade_newCell (by omega) (by omega)]
  all_goals omega

/-- Every cell is below `(univ, 4)`. -/
theorem mem_below_univ_four (z : Fin (layerScheme I ρ).card) :
    z ∈ (layerScheme I ρ).toCellScheme.below ((univ : Finset (Fin 5)), 4) :=
  ⟨subset_univ _, grade_le_four z⟩

/-- Below a pair of scope other than the ground set, the cells are the old cells. -/
theorem image_oldCell_below {X : Finset (Fin 5) × ℕ} (hX : X.1 ≠ univ) :
    oldCell I ρ '' I.amalgam.toCellScheme.below X = (layerScheme I ρ).toCellScheme.below X := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [CellScheme.mem_below, gradedIndex_oldCell]
    exact hd
  · intro hz
    obtain ⟨d, rfl⟩ := exists_eq_oldCell (I := I) (ρ := ρ) (z := z) fun h ↦
      hX (univ_subset_iff.mp (h ▸ hz.1))
    refine ⟨d, ?_, rfl⟩
    rw [CellScheme.mem_below, ← gradedIndex_oldCell]
    exact hz

/-- **Below a pair of scope other than the ground set, lawfulness in the layer scheme is
lawfulness in the amalgam**, along the old cells. -/
theorem isLawfulBelow_oldCell_iff {X : Finset (Fin 5) × ℕ} (hX : X.1 ≠ univ)
    {w : Fin (layerScheme I ρ).card → Label.{u}} :
    (layerScheme I ρ).rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (oldCell I ρ d)) := by
  have h := Rows.isLawfulBelow_comap_iff (R := (layerScheme I ρ).rows)
    (isLowerEmbedding_oldCell I ρ) (image_oldCell_below hX) (r := fun z ↦ w z)
  rw [comap_rows_oldCell] at h
  exact h.symm

/-- The rows of the old cells are those of the amalgam. -/
theorem row_oldCell (s d : Fin I.amalgam.card)
    (h : oldCell I ρ d ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (oldCell I ρ s)))
    (h' : d ∈ I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex s)) :
    (layerScheme I ρ).rows.row (oldCell I ρ s) ⟨oldCell I ρ d, h⟩ =
      I.amalgam.rows.row s ⟨d, h'⟩ :=
  congrArg (fun R : I.amalgam.toCellScheme.Rows ↦ R.row s ⟨d, h'⟩)
    (comap_rows_oldCell (I := I) (ρ := ρ))

/-- A cell below an old cell is old. -/
theorem exists_oldCell_of_mem_below {s : Fin I.amalgam.card} {z : Fin (layerScheme I ρ).card}
    (hz : z ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (oldCell I ρ s))) :
    ∃ d, z = oldCell I ρ d ∧
      d ∈ I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex s) := by
  obtain ⟨d, rfl⟩ := (isLowerEmbedding_oldCell I ρ).mem_range s z hz
  exact ⟨d, rfl, ((isLowerEmbedding_oldCell I ρ).le_iff d s).mp hz⟩

/-- An old cell is below a pair when its graded index is. -/
theorem oldCell_mem_below {d : Fin I.amalgam.card} {X : Finset (Fin 5) × ℕ}
    (h : I.amalgam.toCellScheme.gradedIndex d ≤ X) :
    oldCell I ρ d ∈ (layerScheme I ρ).toCellScheme.below X := by
  rw [CellScheme.mem_below, gradedIndex_oldCell]; exact h

/-- A new cell is below `(univ, k)` for `j ≤ k`. -/
theorem newCell_mem_below {j k : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (hjk : j ≤ k) :
    newCell I ρ j ∈ (layerScheme I ρ).toCellScheme.below ((univ : Finset (Fin 5)), k) := by
  rw [CellScheme.mem_below, gradedIndex_newCell hj1 hj4]; exact ⟨subset_rfl, hjk⟩

/-- A cell below the new cell at `(univ, k)` has grade at most `k`. -/
theorem grade_le_of_mem_below_newCell {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (t : (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ k))) :
    (layerScheme I ρ).toCellScheme.grade t.1 ≤ k := by
  have h : (layerScheme I ρ).toCellScheme.gradedIndex t.1 ≤ ((univ : Finset (Fin 5)), k) :=
    gradedIndex_newCell hk1 hk4 ▸ t.2
  exact h.2

/-- The new cell at `(univ, k)` is below itself. -/
theorem newCell_mem_below_self {k : ℕ} :
    newCell I ρ k ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ k)) :=
  (layerScheme I ρ).toCellScheme.mem_below_gradedIndex _

/-- An old cell below the new cell at `(univ, k)`, of grade at most `k`. -/
theorem oldCell_mem_below_newCell {d : Fin I.amalgam.card} {k : ℕ} (hk1 : 1 ≤ k)
    (hk4 : k ≤ 4) (hd : I.amalgam.toCellScheme.grade d ≤ k) :
    oldCell I ρ d ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ k)) := by
  rw [gradedIndex_newCell hk1 hk4]
  exact oldCell_mem_below ⟨subset_univ _, hd⟩

/-! ### The two coatoms -/

/-- The first coatom `C = {0, 1, 2, 3}`. -/
abbrev coatomC : Finset (Fin 5) := univ.erase (Fin.last 4)

/-- The second coatom `D = {0, 1, 2, 4}`. -/
abbrev coatomD : Finset (Fin 5) := univ.erase (Fin.castSucc (Fin.last 3))

/-- The first coatom is the image of the first coatom embedding. -/
theorem coatomC_eq : coatomC = univ.map (Coatom.left 3) := Coatom.univ_map_left.symm

/-- The second coatom is the image of the second coatom embedding. -/
theorem coatomD_eq : coatomD = univ.map (Coatom.right 3) := Coatom.univ_map_right.symm

variable (I) in
/-- The first coatom is a face of the amalgam. -/
theorem coatomC_mem_faces : coatomC ∈ I.amalgam.toCellScheme.faces :=
  coatomC_eq ▸ ((StageType.restrictFace_eq_some_iff _ _).mp I.restrictFace_left).1

variable (I) in
/-- The second coatom is a face of the amalgam. -/
theorem coatomD_mem_faces : coatomD ∈ I.amalgam.toCellScheme.faces :=
  coatomD_eq ▸ ((StageType.restrictFace_eq_some_iff _ _).mp I.restrictFace_right).1

/-- An old cell below `(univ, k)` lies below one of the two coatoms at the grade `k`. -/
theorem mem_below_coatom_of_ne {z : Fin (layerScheme I ρ).card} {k : ℕ}
    (hz : z ∈ (layerScheme I ρ).toCellScheme.below ((univ : Finset (Fin 5)), k))
    (hne : (layerScheme I ρ).toCellScheme.scope z ≠ univ) :
    z ∈ (layerScheme I ρ).toCellScheme.below (coatomC, k) ∨
      z ∈ (layerScheme I ρ).toCellScheme.below (coatomD, k) := by
  obtain ⟨d, rfl⟩ := exists_eq_oldCell hne
  rw [CellScheme.mem_below, gradedIndex_oldCell] at hz
  rcases I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d)
    (I.scope_ne_univ d) with h | h
  · exact .inl (oldCell_mem_below ⟨h, hz.2⟩)
  · exact .inr (oldCell_mem_below ⟨h, hz.2⟩)

/-- A cell below `(C, k)` misses the point `4`. -/
theorem four_notMem_of_mem_below {z : Fin (layerScheme I ρ).card} {k : ℕ}
    (hz : z ∈ (layerScheme I ρ).toCellScheme.below (coatomC, k)) :
    (4 : Fin 5) ∉ ((layerScheme I ρ).toCellScheme.gradedIndex z).1 := fun h ↦
  (notMem_erase (Fin.last 4) univ) (hz.1 h)

/-- A cell below `(D, k)` misses the point `3`. -/
theorem three_notMem_of_mem_below {z : Fin (layerScheme I ρ).card} {k : ℕ}
    (hz : z ∈ (layerScheme I ρ).toCellScheme.below (coatomD, k)) :
    (3 : Fin 5) ∉ ((layerScheme I ρ).toCellScheme.gradedIndex z).1 := fun h ↦
  (notMem_erase (Fin.castSucc (Fin.last 3)) univ) (hz.1 h)

/-! ### Legality below the full grade -/

/-- The faces of the layer scheme are those of the amalgam. -/
theorem faces_layerScheme :
    (layerScheme I ρ).toCellScheme.faces = I.amalgam.toCellScheme.faces := rfl

/-- **Pairs below a coatom**: the capped lifts of the amalgam, transported along the old
cells. -/
theorem cappedLift_old {X Y : Finset (Fin 5) × ℕ}
    (hX : X ∈ (layerScheme I ρ).toCellScheme.gradedFaces)
    (hY : Y ∈ (layerScheme I ρ).toCellScheme.gradedFaces) (hY1 : Y.1 ≠ univ) (h : X ≤ Y) :
    (layerScheme I ρ).rows.CappedLift h := by
  have hX1 : X.1 ≠ univ := fun hX ↦ hY1 (univ_subset_iff.mp (hX ▸ h.1))
  refine Rows.CappedLift.of_comap (isLowerEmbedding_oldCell I ρ) (image_oldCell_below hX1)
    (image_oldCell_below hY1) le_rfl (h' := h) ?_
  rw [comap_rows_oldCell]
  exact I.isBountiful hX hY h

/-- **The layer scheme is bountiful** once the rows lift capped from each coatom into the full
scope at each grade `1 ≤ k ≤ 4`.  By `Rows.isBountiful_iff_forall_cappedLift_fst` it is enough to
lift from `X` to the pair on the face of `Y` at the grade of `X`.  Below a coatom the lifts are
those of the amalgam; to the full scope, a lift from `(B, k)` goes first within the amalgam to the
coatom containing `B`, and then by the given lift. -/
theorem isBountiful_layerScheme
    (hC : ∀ k, 1 ≤ k → k ≤ 4 → (layerScheme I ρ).rows.CappedLift (X := (coatomC, k))
      (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩)
    (hD : ∀ k, 1 ≤ k → k ≤ 4 → (layerScheme I ρ).rows.CappedLift (X := (coatomD, k))
      (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩) :
    (layerScheme I ρ).rows.IsBountiful := by
  refine Rows.isBountiful_iff_forall_cappedLift_fst.mpr fun X Y hX hY h ↦ ?_
  by_cases hY1 : Y.1 = univ
  · obtain ⟨Y1, k⟩ := Y
    simp only at hY1
    subst hY1
    obtain ⟨X1, j⟩ := X
    by_cases hX1 : X1 = univ
    · subst hX1; exact Rows.cappedLift_refl _
    have hj1 : 1 ≤ j := hX.2.1
    have hside : X1 ⊆ coatomC ∨ X1 ⊆ coatomD := I.subset_or_subset X1 hX.1 hX1
    have hj4 : j ≤ 4 := hX.2.2.trans (by
      rcases hside with hs | hs
      · exact (card_le_card hs).trans (by decide)
      · exact (card_le_card hs).trans (by decide))
    rcases hside with hs | hs
    · have hB : (coatomC, j) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
        ⟨coatomC_mem_faces I, hj1, hj4.trans (show (4 : ℕ) ≤ #coatomC by decide)⟩
      exact (cappedLift_old hX hB (show coatomC ≠ univ by decide) (X := (X1, j))
        ⟨hs, le_rfl⟩).trans (hC j hj1 hj4)
    · have hB : (coatomD, j) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
        ⟨coatomD_mem_faces I, hj1, hj4.trans (show (4 : ℕ) ≤ #coatomD by decide)⟩
      exact (cappedLift_old hX hB (show coatomD ≠ univ by decide) (X := (X1, j))
        ⟨hs, le_rfl⟩).trans (hD j hj1 hj4)
  · exact cappedLift_old (Y := (Y.1, X.2)) hX
      ⟨hY.1, hX.2.1, hX.2.2.trans (card_le_card h.1)⟩ hY1 _

/-- Adding a new cell keeps well-formedness. -/
theorem isWellFormed_addLayerCell {S : Scheme.{u} 5} {j : ℕ}
    {r : Finset (Fin 5) × ℕ → Label.{u}} {h : NoneAbove S j}
    (hS : S.IsWellFormed) (hj : 0 < j) (hj5 : j ≤ 5) : (addLayerCell S j r h).IsWellFormed :=
  Scheme.isWellFormed_appendFullCell hS hj hj5

variable (I ρ) in
/-- **The layer scheme is well formed.** -/
theorem isWellFormed_layerScheme : (layerScheme I ρ).IsWellFormed :=
  isWellFormed_addLayerCell (isWellFormed_addLayerCell (isWellFormed_addLayerCell
    (isWellFormed_addLayerCell I.amalgam.isWellFormed (by omega) (by omega)) (by omega)
      (by omega)) (by omega) (by omega)) (by omega) (by omega)

/-- **The layer scheme is coded** when each layer row is coded at the cells below its new cell:
the old rows are those of the amalgam. -/
theorem isCoded_layerScheme
    (hρ : ∀ k, 1 ≤ k → k ≤ 4 → ∀ z ∈ (layerScheme I ρ).toCellScheme.below
      ((univ : Finset (Fin 5)), k), ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z) <
        ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})) :
    (layerScheme I ρ).IsCoded := by
  intro s t
  rcases cell_cases s with ⟨a, rfl⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨d, hd, hda⟩ := exists_oldCell_of_mem_below t.2
    rw [(layerScheme I ρ).rows.row_congr rfl (t' := ⟨oldCell I ρ d, hd ▸ t.2⟩) hd,
      row_oldCell a d _ hda]
    exact I.amalgam.isCoded _ _
  all_goals
    rw [row_newCell (by omega) (by omega)]
    refine hρ _ (by omega) (by omega) _ ?_
    rw [← gradedIndex_newCell (I := I) (ρ := ρ) (by omega) (by omega)]
    exact t.2

/-- **The rows of the layer scheme are consistent** when the labelling read off the graded indices
by `ρ k` is lawful below `(univ, k)`, for each `k = 1, …, 4`. -/
theorem isConsistent_layerScheme
    (hρ : ∀ k, 1 ≤ k → k ≤ 4 → (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), k)
      fun z ↦ ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z)) :
    (layerScheme I ρ).rows.IsConsistent := by
  intro s
  rcases cell_cases s with ⟨a, rfl⟩ | rfl | rfl | rfl | rfl
  · have hφ := isLowerEmbedding_oldCell I ρ
    refine (Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex a)).mp ?_
    rw [comap_rows_oldCell]
    convert I.isConsistent a using 1
    funext t
    exact congrArg (fun R : I.amalgam.toCellScheme.Rows ↦ R.row a t) comap_rows_oldCell
  all_goals
    rw [row_newCell_eq (by omega) (by omega), gradedIndex_newCell (by omega) (by omega)]
    exact hρ _ (by omega) (by omega)

/-- **The layer scheme is complete below the full grade.** -/
theorem exists_gradedIndex_eq_layerScheme {X : Finset (Fin 5) × ℕ}
    (hX : X ∈ (layerScheme I ρ).toCellScheme.gradedFaces) (hX5 : X.2 < 5) :
    ∃ z, (layerScheme I ρ).toCellScheme.gradedIndex z = X := by
  by_cases hX1 : X.1 = univ
  · obtain ⟨X1, k⟩ := X
    simp only at hX1 hX5
    subst hX1
    exact ⟨newCell I ρ k, gradedIndex_newCell hX.2.1 (by omega)⟩
  · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq X hX hX1
    exact ⟨oldCell I ρ d, (gradedIndex_oldCell d).trans hd⟩

/-! ### Lifts at the grades below `3` from lifts at the grade `3` -/

/-- **From lifts at the grade `3` to capped lifts at a grade `k ≤ 3`.**  A prescription below
`(B, k)` and an ambient below `(univ, k)` are extended by `⊥` above the grade `k`; a lift at the
grade `3` of the extensions, restricted below `(univ, k)`, is the capped lift.  So the lifts at
the grades `k ≤ 3` need only be given for labellings that vanish above the grade `k`, at caps
self-visible at `k`. -/
theorem cappedLift_of_lift_three {B : Finset (Fin 5)} {k : ℕ} (hk3 : k ≤ 3)
    (H : ∀ c : Label.{u}, IsSelfVisible k c → ∀ p q : Fin (layerScheme I ρ).card → Label.{u},
      (layerScheme I ρ).rows.IsLawfulBelow (B, 3) (fun z ↦ p z) →
      (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) (fun z ↦ q z) →
      (∀ z, k < (layerScheme I ρ).toCellScheme.grade z → p z = ⊥) →
      (∀ z, k < (layerScheme I ρ).toCellScheme.grade z → q z = ⊥) →
      (∀ z ∈ (layerScheme I ρ).toCellScheme.below (B, 3), min (q z) c = min (p z) c) →
      ∃ x : Fin (layerScheme I ρ).card → Label.{u},
        (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) (fun z ↦ x z) ∧
        (∀ z ∈ (layerScheme I ρ).toCellScheme.below ((univ : Finset (Fin 5)), 3),
          min (x z) c = min (q z) c) ∧
        ∀ z ∈ (layerScheme I ρ).toCellScheme.below (B, 3), x z = p z) :
    (layerScheme I ρ).rows.CappedLift (X := (B, k)) (Y := ((univ : Finset (Fin 5)), k))
      ⟨subset_univ _, le_rfl⟩ := by
  refine (Rows.cappedLift_iff_forall_exists _).mpr fun c hc p q hp hq hpq ↦ ?_
  let p' : Fin (layerScheme I ρ).card → Label.{u} := fun z ↦
    if (layerScheme I ρ).toCellScheme.grade z ≤ k then Rows.extendBot (B, k) p z else ⊥
  let q' : Fin (layerScheme I ρ).card → Label.{u} := fun z ↦
    if (layerScheme I ρ).toCellScheme.grade z ≤ k then
      Rows.extendBot ((univ : Finset (Fin 5)), k) q z else ⊥
  have hp' (z) : p' z = if (layerScheme I ρ).toCellScheme.grade z ≤ k then
      Rows.extendBot (B, k) p z else ⊥ := rfl
  have hq' (z) : q' z = if (layerScheme I ρ).toCellScheme.grade z ≤ k then
      Rows.extendBot ((univ : Finset (Fin 5)), k) q z else ⊥ := rfl
  have hpl : (layerScheme I ρ).rows.IsLawfulBelow (B, 3) (fun z ↦ p' z) :=
    Rows.isLawfulBelow_extendAbove (Rows.isLawfulBelow_extendBot.mpr hp)
  have hql : (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) (fun z ↦ q' z) :=
    Rows.isLawfulBelow_extendAbove (Rows.isLawfulBelow_extendBot.mpr hq)
  have hpq' : ∀ z ∈ (layerScheme I ρ).toCellScheme.below (B, 3), min (q' z) c = min (p' z) c := by
    intro z hz
    rw [hp', hq']
    split_ifs with h
    · rw [Rows.extendBot_of_mem p (⟨hz.1, h⟩ : z ∈ (layerScheme I ρ).toCellScheme.below (B, k)),
        Rows.extendBot_of_mem q (⟨subset_univ _, h⟩ :
          z ∈ (layerScheme I ρ).toCellScheme.below ((univ : Finset (Fin 5)), k))]
      exact hpq ⟨z, ⟨hz.1, h⟩⟩
    · rfl
  obtain ⟨x, hx, hxq, hxp⟩ := H c hc p' q' hpl hql
    (fun z hz ↦ by rw [hp', ite_eq_right (by omega)])
    (fun z hz ↦ by rw [hq', ite_eq_right (by omega)]) hpq'
  refine ⟨fun z ↦ x z, hx.mono (X := ((univ : Finset (Fin 5)), k)) ⟨subset_rfl, hk3⟩,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · have hz : (layerScheme I ρ).toCellScheme.grade z.1 ≤ k := z.2.2
    rw [hxq z.1 ⟨subset_univ _, hz.trans hk3⟩, hq', ite_eq_left hz,
      Rows.extendBot_of_mem q z.2]
  · have hz : (layerScheme I ρ).toCellScheme.grade z.1 ≤ k := z.2.2
    -- The restriction of `x` below `(univ, k)`, at `z`.
    change x z.1 = p z
    rw [hxp z.1 ⟨z.2.1, hz.trans hk3⟩, hp', ite_eq_left hz, Rows.extendBot_of_mem p z.2]

/-- The old cells, in their order. -/
noncomputable def embedOld : Fin I.amalgam.card ↪o Fin (layerScheme I ρ).card :=
  OrderEmbedding.ofStrictMono (oldCell I ρ) fun _ _ h ↦ by
    unfold oldCell; simpa [Fin.castSucc_lt_castSucc_iff] using h

end VaughtConjecture.OrderedLayer

namespace VaughtConjecture.Seed

open Finset Label CellScheme OrderedLayer

variable {α : Ordinal.{u}} (I : Seed.{u} α 3) (ρ : LayerRows.{u})

/-- **The ordered-layer step** of a seed on five points with layer rows `ρ`: the conditions under
which the layer scheme (`OrderedLayer.layerScheme`: the amalgam with one new cell at each graded
face `(univ, k)` of full scope, whose row reads the graded indices by `ρ k`) is legal below the
full grade and carries a lawful extension of the glued labelling.

* `row_lt`: the layer rows are coded at the cells below their new cells;
* `isLawfulBelow_row`: the labelling read off the graded indices by `ρ k` is lawful below
  `(univ, k)` (the consistency of the new rows);
* `cappedLift_left`, `cappedLift_right`: the capped lifts from `(C, k)` and `(D, k)` into
  `(univ, k)`, `1 ≤ k ≤ 4`, the only lifts that need capping;
* `exists_isLawful`: a lawful labelling of the layer scheme equal to the glued labelling on the
  old cells. -/
structure OrderedLayerStep : Prop where
  /-- The layer rows are coded: every value at a cell below the new cell lies below `ω ^ 2`. -/
  row_lt : ∀ k, 1 ≤ k → k ≤ 4 → ∀ z ∈ (layerScheme I ρ).toCellScheme.below
    ((univ : Finset (Fin 5)), k), ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z) <
      ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})
  /-- The row of the new cell at `(univ, k)` is lawful below `(univ, k)`. -/
  isLawfulBelow_row : ∀ k, 1 ≤ k → k ≤ 4 →
    (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), k)
      fun z ↦ ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z)
  /-- The capped lift from `(C, k)` to `(univ, k)`. -/
  cappedLift_left : ∀ k, 1 ≤ k → k ≤ 4 → (layerScheme I ρ).rows.CappedLift (X := (coatomC, k))
    (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩
  /-- The capped lift from `(D, k)` to `(univ, k)`. -/
  cappedLift_right : ∀ k, 1 ≤ k → k ≤ 4 → (layerScheme I ρ).rows.CappedLift (X := (coatomD, k))
    (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩
  /-- A lawful labelling of the layer scheme extends the glued labelling of the amalgam. -/
  exists_isLawful : ∃ w : Fin (layerScheme I ρ).card → Label.{u},
    (layerScheme I ρ).rows.IsLawful w ∧ ∀ d, w (oldCell I ρ d) = I.amalgam.label d

variable {I ρ}

/-- **The layer scheme is legal below the full grade** under the ordered-layer step. -/
theorem OrderedLayerStep.isLegalBelowFullGrade (h : I.OrderedLayerStep ρ) :
    (layerScheme I ρ).IsLegalBelowFullGrade where
  isWellFormed := isWellFormed_layerScheme I ρ
  isCoded := isCoded_layerScheme h.row_lt
  isConsistent := isConsistent_layerScheme h.isLawfulBelow_row
  isBountiful := isBountiful_layerScheme h.cappedLift_left h.cappedLift_right
  grade_lt z := Nat.lt_succ_of_le (grade_le_four z)
  exists_gradedIndex_eq _ hX hX5 := exists_gradedIndex_eq_layerScheme hX hX5

/-- **The completion from the ordered-layer step**: the layer scheme, with a lawful labelling
extending the glued one. -/
noncomputable def OrderedLayerStep.completion (h : I.OrderedLayerStep ρ) :
    CompletionBelowFullGrade I where
  scheme := layerScheme I ρ
  embed := embedOld
  isLowerEmbedding := isLowerEmbedding_oldCell I ρ
  scope_embed := scope_oldCell
  comap_rows := comap_rows_oldCell
  mem_range_embed z hz := by
    obtain ⟨d, rfl⟩ := exists_eq_oldCell hz
    exact ⟨d, rfl⟩
  faces_eq := faces_layerScheme
  isLegalBelowFullGrade := h.isLegalBelowFullGrade
  label := h.exists_isLawful.choose
  isLawful := h.exists_isLawful.choose_spec.1
  label_embed := h.exists_isLawful.choose_spec.2

/-- The scheme of the completion from the ordered-layer step is the layer scheme. -/
theorem OrderedLayerStep.completion_scheme (h : I.OrderedLayerStep ρ) :
    h.completion.scheme = layerScheme I ρ := rfl

/-- The old cells of the completion from the ordered-layer step are the old cells of the layer
scheme. -/
theorem OrderedLayerStep.completion_embed (h : I.OrderedLayerStep ρ) (d : Fin I.amalgam.card) :
    h.completion.embed d = oldCell I ρ d := rfl

/-- **The ordered-layer step gives a completion below the full grade.** -/
theorem OrderedLayerStep.nonempty_completionBelowFullGrade (h : I.OrderedLayerStep ρ) :
    Nonempty (CompletionBelowFullGrade I) :=
  ⟨h.completion⟩

/-- **The ordered-layer step is exactly legality of the layer scheme with a lawful extension**:
the hypothesis is the exact content of a completion with one new cell per graded face of full
scope, whose rows are read off graded indices. -/
theorem orderedLayerStep_iff : I.OrderedLayerStep ρ ↔
    (layerScheme I ρ).IsLegalBelowFullGrade ∧ ∃ w : Fin (layerScheme I ρ).card → Label.{u},
      (layerScheme I ρ).rows.IsLawful w ∧ ∀ d, w (oldCell I ρ d) = I.amalgam.label d := by
  refine ⟨fun h ↦ ⟨h.isLegalBelowFullGrade, h.exists_isLawful⟩, fun ⟨hL, hw⟩ ↦ ⟨?_, ?_, ?_, ?_, hw⟩⟩
  · intro k hk1 hk4 z hz
    rw [← gradedIndex_newCell (I := I) (ρ := ρ) hk1 hk4] at hz
    have := hL.isCoded (newCell I ρ k) ⟨z, hz⟩
    rwa [row_newCell hk1 hk4] at this
  · intro k hk1 hk4
    have := hL.isConsistent (newCell I ρ k)
    rw [row_newCell_eq hk1 hk4, gradedIndex_newCell hk1 hk4] at this
    exact this
  · intro k hk1 hk4
    have hX : ((coatomC, k) : Finset (Fin 5) × ℕ) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
      ⟨coatomC_mem_faces I, hk1, hk4.trans (show (4 : ℕ) ≤ #coatomC by decide)⟩
    have hY : ((univ : Finset (Fin 5)), k) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
      ⟨(isWellFormed_layerScheme I ρ).univ_mem_faces, hk1, by simp; omega⟩
    exact hL.isBountiful hX hY _
  · intro k hk1 hk4
    have hX : ((coatomD, k) : Finset (Fin 5) × ℕ) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
      ⟨coatomD_mem_faces I, hk1, hk4.trans (show (4 : ℕ) ≤ #coatomD by decide)⟩
    have hY : ((univ : Finset (Fin 5)), k) ∈ (layerScheme I ρ).toCellScheme.gradedFaces :=
      ⟨(isWellFormed_layerScheme I ρ).univ_mem_faces, hk1, by simp; omega⟩
    exact hL.isBountiful hX hY _

variable (I ρ) in
/-- **The ordered-layer step below the top grade**: the fields of `OrderedLayerStep` at the grades
`k ≤ 3`.  For a seed whose two coatom types are the apex added to `⊥` labels
(`Seed.HasBottomApexes`), with the top row at the grade `4` (`OrderedLayer.topRow`), it gives the
ordered-layer step (`Seed.OrderedLayerStepBelowTop.orderedLayerStep`,
`VaughtConjecture.Extension.OrderedLayerTop`). -/
structure OrderedLayerStepBelowTop : Prop where
  /-- The layer rows at the grades `k ≤ 3` are coded at the cells below their new cells. -/
  row_lt : ∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ (layerScheme I ρ).toCellScheme.below
    ((univ : Finset (Fin 5)), k), ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z) <
      ((Ordinal.omega0 ^ 2 : Ordinal.{u}) : Label.{u})
  /-- The row of the new cell at `(univ, k)`, `k ≤ 3`, is lawful below `(univ, k)`. -/
  isLawfulBelow_row : ∀ k, 1 ≤ k → k ≤ 3 →
    (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), k)
      fun z ↦ ρ k ((layerScheme I ρ).toCellScheme.gradedIndex z)
  /-- The capped lift from `(C, k)` to `(univ, k)`, `k ≤ 3`. -/
  cappedLift_left : ∀ k, 1 ≤ k → k ≤ 3 → (layerScheme I ρ).rows.CappedLift (X := (coatomC, k))
    (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩
  /-- The capped lift from `(D, k)` to `(univ, k)`, `k ≤ 3`. -/
  cappedLift_right : ∀ k, 1 ≤ k → k ≤ 3 → (layerScheme I ρ).rows.CappedLift (X := (coatomD, k))
    (Y := ((univ : Finset (Fin 5)), k)) ⟨subset_univ _, le_rfl⟩

variable (I) in
/-- A seed on five points **has an ordered-layer step** when it has one for some layer rows. -/
def HasOrderedLayerStep : Prop := ∃ ρ : LayerRows.{u}, I.OrderedLayerStep ρ

/-- **The completion at `m = 3` from the ordered-layer step**: a seed with an ordered-layer step
has a completion below the full grade. -/
theorem HasOrderedLayerStep.nonempty_completionBelowFullGrade (h : I.HasOrderedLayerStep) :
    Nonempty (CompletionBelowFullGrade I) :=
  h.choose_spec.nonempty_completionBelowFullGrade

end VaughtConjecture.Seed

end

-- VaughtConjecture.Extension.OrderedLayerTop
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.OrderedLayerStep
-- import VaughtConjecture.Label.StepWitness

/-!
# The top grade of the ordered-layer step

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`: the
grade `4` of the ordered-layer step, for the seeds whose coatom types are the apex added to `⊥`
labels); semantic contract, items 2–4.

Let `I` be a seed on five points.  It has **bottom apexes** (`Seed.HasBottomApexes`) when its
amalgam carries `⊤` at the cells of grade `4` and `⊥` elsewhere, the row of every cell of grade
`4` is `⊥` exactly at the cells of grade below `4`, and two cells of grade `4` with one scope are
equal.  This holds when both coatom types are the apex added to a type with every label `⊥`
(`Seed.hasBottomApexes_of_addApex`): the types `T4`, `T5` and `TL` of the compiled special cases
are of that form, so the seeds `seed4`, `seed5` and `seedL` have bottom apexes.

**The top grade is automatic** (`Seed.OrderedLayerStepBelowTop.orderedLayerStep`).  For a seed with
bottom apexes and layer rows whose row at `(univ, 4)` is the top row (`OrderedLayer.topRow`: the
cells of grade `4` at `ω + 4`, every other cell at `⊥`), the ordered-layer step follows from its
fields at the grades `k ≤ 3` (`Seed.OrderedLayerStepBelowTop`):

* the top row is coded and consistent: it is the labelling of `ω + 4` at the cells of grade `4`
  alone, lawful through the top shifter, since every row of a cell of grade `4` is `⊥` exactly
  below the grade `4` (`isLawfulBelow_omegaLabel`); this holds in every scheme on five points of
  grades at most `4` whose cells of grade `4` have such rows (`isLawfulBelow_omega_of_rows`), for
  example in a multi-layer scheme (`Seed.canonicalMultiStep_of_productBelowTop`);
* the capped lift from a coatom at the grade `4` into `(univ, 4)` comes from the lift at the grade
  `3` (`cappedLift_four`): a lawful labelling below `(univ, 4)` is constant on the cells of grade
  `4` (`eq_newCell_four`) and, if not `⊥` there, `⊥` below the grade `4`
  (`eq_bot_of_newCell_four`); if the prescription is `⊥` at its apex, lift its restriction below the
  grade `3` and extend by `⊥`; otherwise it is `⊥` below its apex, and the lift is the labelling of
  its apex label alone.  The argument holds in every scheme over the amalgam with these facts at
  the grade `4` (`cappedLift_four_of_oldCells`), for example in a multi-layer scheme
  (`CrossedCouplingCounterexample.cappedLift_four_HG`);
* the lawful extension of the glued labelling is the labelling of `⊤` at the cells of grade `4`
  alone.

So for the seeds with bottom apexes the exact remaining content of the ordered-layer step is
`Seed.OrderedLayerStepBelowTop`, at the grades `1`, `2` and `3`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

/-! ### Seeds with bottom apexes -/

namespace Seed

variable {α : Ordinal.{u}}

/-- A seed on five points **has bottom apexes**: its amalgam carries `⊤` at the cells of grade `4`
and `⊥` elsewhere, the row of a cell of grade `4` is `⊥` exactly at the cells of grade below `4`,
and two cells of grade `4` with one scope are equal. -/
structure HasBottomApexes (I : Seed.{u} α 3) : Prop where
  /-- The glued labels: `⊤` at the cells of grade `4`, `⊥` elsewhere. -/
  label_eq (d : Fin I.amalgam.card) :
    I.amalgam.label d = if I.amalgam.toCellScheme.grade d = 4 then ⊤ else ⊥
  /-- The row of a cell of grade `4` is `⊥` exactly at the cells of grade below `4`. -/
  row_apex {s : Fin I.amalgam.card} (hs : I.amalgam.toCellScheme.grade s = 4)
    (i : I.amalgam.toCellScheme.below (I.amalgam.toCellScheme.gradedIndex s)) :
    I.amalgam.rows.row s i = ⊥ ↔ I.amalgam.toCellScheme.grade i ≠ 4
  /-- Two cells of grade `4` with one scope are equal. -/
  eq_of_grade_four {z z' : Fin I.amalgam.card} (hz : I.amalgam.toCellScheme.grade z = 4)
    (hz' : I.amalgam.toCellScheme.grade z' = 4)
    (h : I.amalgam.toCellScheme.scope z = I.amalgam.toCellScheme.scope z') : z = z'

/-- **A seed whose two coatom types are the apex added to `⊥` labels has bottom apexes.** -/
theorem hasBottomApexes_of_addApex {I : Seed.{u} α 3} {tL tR : StageType.{u} α 4}
    (hL : tL.IsLegalBelowFullGrade) (hR : tR.IsLegalBelowFullGrade)
    (hbL : ∀ d, tL.label d = ⊥) (hbR : ∀ d, tR.label d = ⊥)
    (hIL : I.left = tL.addApex hL (by omega)) (hIR : I.right = tR.addApex hR (by omega)) :
    I.HasBottomApexes where
  label_eq d := by
    rcases I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d)
      (I.scope_ne_univ d) with h | h
    · exact StageType.label_of_restrictFace (hIL ▸ I.restrictFace_left)
        (fun a l ↦ l = if a = 4 then ⊤ else ⊥) (StageType.label_addApex hL (by omega) hbL)
        ((coe_subset.mpr (Coatom.univ_map_left ▸ h)).trans (coe_map_subset_range _ _))
    · exact StageType.label_of_restrictFace (hIR ▸ I.restrictFace_right)
        (fun a l ↦ l = if a = 4 then ⊤ else ⊥) (StageType.label_addApex hR (by omega) hbR)
        ((coe_subset.mpr (Coatom.univ_map_right ▸ h)).trans (coe_map_subset_range _ _))
  row_apex {s} hs i := by
    rcases I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem s)
      (I.scope_ne_univ s) with h | h
    · exact StageType.row_of_restrictFace (hIL ▸ I.restrictFace_left)
        (fun a b r ↦ a = 4 → (r = ⊥ ↔ b ≠ 4))
        (fun s i hs ↦ StageType.row_addApex hL (by omega) hbL s hs i)
        ((coe_subset.mpr (Coatom.univ_map_left ▸ h)).trans (coe_map_subset_range _ _)) i hs
    · exact StageType.row_of_restrictFace (hIR ▸ I.restrictFace_right)
        (fun a b r ↦ a = 4 → (r = ⊥ ↔ b ≠ 4))
        (fun s i hs ↦ StageType.row_addApex hR (by omega) hbR s hs i)
        ((coe_subset.mpr (Coatom.univ_map_right ▸ h)).trans (coe_map_subset_range _ _)) i hs
  eq_of_grade_four {z z'} hz hz' h := by
    have hgi : I.amalgam.toCellScheme.gradedIndex z = I.amalgam.toCellScheme.gradedIndex z' :=
      Prod.ext h (hz.trans hz'.symm)
    rcases I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem z)
      (I.scope_ne_univ z) with hC | hD
    · exact StageType.eq_of_gradedIndex_eq_of_restrictFace_of_grade
        (hIL ▸ I.restrictFace_left)
        (fun i i' hii' hi ↦ (StageType.eq_of_grade_addApex hL _ hi).trans
          (StageType.eq_of_grade_addApex hL _ ((congrArg Prod.snd hii').symm.trans hi)).symm)
        ((coe_subset.mpr (Coatom.univ_map_left ▸ hC)).trans (coe_map_subset_range _ _))
        ((coe_subset.mpr (Coatom.univ_map_left ▸ h ▸ hC)).trans (coe_map_subset_range _ _)) hz hgi
    · exact StageType.eq_of_gradedIndex_eq_of_restrictFace_of_grade
        (hIR ▸ I.restrictFace_right)
        (fun i i' hii' hi ↦ (StageType.eq_of_grade_addApex hR _ hi).trans
          (StageType.eq_of_grade_addApex hR _ ((congrArg Prod.snd hii').symm.trans hi)).symm)
        ((coe_subset.mpr (Coatom.univ_map_right ▸ hD)).trans (coe_map_subset_range _ _))
        ((coe_subset.mpr (Coatom.univ_map_right ▸ h ▸ hD)).trans (coe_map_subset_range _ _)) hz hgi

end Seed

/-! ### The grade `4` of the layer scheme -/

namespace OrderedLayer

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} {ρ : LayerRows.{u}}

variable (I ρ) in
/-- The **labelling of `Ω` alone**: `Ω` at the cells of grade `4`, `⊥` elsewhere. -/
noncomputable def omegaLabel (Ω : Label.{u}) (z : Fin (layerScheme I ρ).card) : Label.{u} :=
  if (layerScheme I ρ).toCellScheme.grade z = 4 then Ω else ⊥

variable (hρ4 : ∀ X, ρ 4 X = topRow X)
include hρ4

/-- The row of the new cell at `(univ, 4)` is `⊥` exactly below the grade `4`. -/
theorem row_newCell_four_eq_bot_iff
    (d : (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ 4))) :
    (layerScheme I ρ).rows.row (newCell I ρ 4) d = ⊥ ↔
      (layerScheme I ρ).toCellScheme.grade d.1 ≠ 4 := by
  rw [row_newCell (by omega) le_rfl, hρ4, topRow]
  split_ifs with h
  · exact ⟨fun h' ↦ absurd h' (gridPoint_ne_bot 4 1), fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- **At the grade `4`, a lawful labelling is constant on the cells of grade `4`**: locality and
availability at the new cell at `(univ, 4)`, whose row reads the cells of grade `4` at one value. -/
theorem eq_newCell_four {w : Fin (layerScheme I ρ).card → Label.{u}}
    (hw : (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) fun z ↦ w z)
    {z : Fin (layerScheme I ρ).card} (hz : (layerScheme I ρ).toCellScheme.grade z = 4) :
    w z = w (newCell I ρ 4) := by
  obtain ⟨-, hl, ha⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  have hz' : z ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ 4)) := by
    rw [gradedIndex_newCell (by omega) le_rfl]; exact mem_below_univ_four z
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hle⟩ := ha z (newCell I ρ 4) (mem_below_univ_four _)
      (by rw [scope_newCell (by omega) le_rfl]; exact subset_univ _)
      (by rw [hz, grade_newCell (by omega) le_rfl])
    rwa [eq_newCell (by omega) le_rfl (hu.trans (gradedIndex_newCell (by omega) le_rfl))] at hle
  · have hself : newCell I ρ 4 ∈ (layerScheme I ρ).toCellScheme.below
        ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ 4)) :=
      (layerScheme I ρ).toCellScheme.mem_below_gradedIndex _
    have hr : (layerScheme I ρ).rows.row (newCell I ρ 4) ⟨newCell I ρ 4, hself⟩ ≤
        (layerScheme I ρ).rows.row (newCell I ρ 4) ⟨z, hz'⟩ := by
      rw [row_newCell (by omega) le_rfl, row_newCell (by omega) le_rfl, hρ4, hρ4, topRow,
        topRow]
      -- Read the graded indices of the two cells off the subtype.
      change (if ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ 4)).2 = 4 then _
        else _) ≤ (if (layerScheme I ρ).toCellScheme.grade z = 4 then _ else _)
      rw [gradedIndex_newCell (by omega) le_rfl, ite_eq_left rfl, ite_eq_left hz]
    have := (hl _ (mem_below_univ_four (newCell I ρ 4))).le_of_le hr
      (show (layerScheme I ρ).toCellScheme.grade z ≤
          (layerScheme I ρ).toCellScheme.grade (newCell I ρ 4) by
        rw [hz, grade_newCell (by omega) le_rfl])
    simp only [min_self] at this
    exact this.trans (min_le_left _ _)

/-- **At the grade `4`, a lawful labelling that is not `⊥` at the new cell at `(univ, 4)` is `⊥`
below the grade `4`**: the row of that cell is `⊥` there. -/
theorem eq_bot_of_newCell_four {w : Fin (layerScheme I ρ).card → Label.{u}}
    (hw : (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) fun z ↦ w z)
    (hΩ : w (newCell I ρ 4) ≠ ⊥) {z : Fin (layerScheme I ρ).card}
    (hz : (layerScheme I ρ).toCellScheme.grade z ≠ 4) : w z = ⊥ := by
  obtain ⟨-, hl, -⟩ := Rows.isLawfulBelow_iff_forall.mp hw
  have hz' : z ∈ (layerScheme I ρ).toCellScheme.below
      ((layerScheme I ρ).toCellScheme.gradedIndex (newCell I ρ 4)) := by
    rw [gradedIndex_newCell (by omega) le_rfl]; exact mem_below_univ_four z
  have := (hl _ (mem_below_univ_four (newCell I ρ 4))).eq_bot (d := ⟨z, hz'⟩)
    ((row_newCell_four_eq_bot_iff hρ4 ⟨z, hz'⟩).mpr hz)
  exact (min_eq_bot.mp this).resolve_right hΩ

variable (hI : I.HasBottomApexes)
include hI

/-- The row of a cell of grade `4` is `⊥` exactly below the grade `4`. -/
theorem row_eq_bot_iff_of_grade_four {s : Fin (layerScheme I ρ).card}
    (hs : (layerScheme I ρ).toCellScheme.grade s = 4)
    (d : (layerScheme I ρ).toCellScheme.below ((layerScheme I ρ).toCellScheme.gradedIndex s)) :
    (layerScheme I ρ).rows.row s d = ⊥ ↔ (layerScheme I ρ).toCellScheme.grade d.1 ≠ 4 := by
  by_cases hne : (layerScheme I ρ).toCellScheme.scope s = univ
  · obtain ⟨j, hj1, hj4, rfl⟩ := eq_newCell_of_scope hne
    obtain rfl : j = 4 := (grade_newCell hj1 hj4).symm.trans hs
    exact row_newCell_four_eq_bot_iff hρ4 d
  · obtain ⟨a, rfl⟩ := exists_eq_oldCell hne
    rw [grade_oldCell] at hs
    obtain ⟨e, he, hea⟩ := exists_oldCell_of_mem_below d.2
    have hrow : (layerScheme I ρ).rows.row (oldCell I ρ a) d =
        I.amalgam.rows.row a ⟨e, hea⟩ := by
      rw [← row_oldCell a e (he ▸ d.2) hea]
      exact (layerScheme I ρ).rows.row_congr rfl he
    rw [hrow, hI.row_apex hs, he, grade_oldCell]

omit hρ4 hI in
/-- **The labelling of `Ω` alone at the grade `4`** is lawful below `(univ, 4)` in a scheme on five
points whose grades are at most `4` and in which the row of every cell of grade `4` is `⊥` exactly
at the cells of grade other than `4`: at the cells of grade `4` the top shifter is a witness. -/
theorem isLawfulBelow_omega_of_rows {S : Scheme.{u} 5} (hgr : ∀ z, S.toCellScheme.grade z ≤ 4)
    (hrow : ∀ s, S.toCellScheme.grade s = 4 →
      ∀ t : S.toCellScheme.below (S.toCellScheme.gradedIndex s),
        S.rows.row s t = ⊥ ↔ S.toCellScheme.grade t.1 ≠ 4)
    {Ω : Label.{u}} (hΩ : IsSelfVisible 4 Ω) :
    S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4)
      fun z ↦ if S.toCellScheme.grade z = 4 then Ω else ⊥ := by
  refine (Rows.isLawfulBelow_iff_forall
    (w := fun z ↦ if S.toCellScheme.grade z = 4 then Ω else ⊥)).mpr
    ⟨fun d _ ↦ ?_, fun s _ ↦ ?_, fun s t _ hst hg ↦ ?_⟩
  · split_ifs with h
    · rw [h]; exact hΩ
    · exact isSelfVisible_bot _
  · by_cases hs : S.toCellScheme.grade s = 4
    · refine transformsTo_of_eq_bot_iff _
        (fun d : S.toCellScheme.below (S.toCellScheme.gradedIndex s) ↦ hgr d.1) hΩ _ _
        fun d ↦ ?_
      have key := hrow s hs d
      rw [ite_eq_left hs]
      by_cases hd4 : S.toCellScheme.grade d.1 = 4
      · rw [ite_eq_left hd4, min_self, ite_eq_right (fun h ↦ (key.mp h) hd4)]
      · rw [ite_eq_right hd4, min_bot_left, ite_eq_left (key.mpr hd4)]
    · simp only [ite_eq_right hs, min_bot_right]
      exact TransformsTo.bot _ _
  · exact ⟨t, rfl, by rw [hg]⟩

/-- **The labelling of `Ω` alone is lawful below `(univ, 4)`**, for `Ω` self-visible at `4`: the
row of every cell of grade `4` is `⊥` exactly below the grade `4`
(`isLawfulBelow_omega_of_rows`). -/
theorem isLawfulBelow_omegaLabel {Ω : Label.{u}} (hΩ : IsSelfVisible 4 Ω) :
    (layerScheme I ρ).rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4)
      fun z ↦ omegaLabel I ρ Ω z :=
  isLawfulBelow_omega_of_rows grade_le_four
    (fun _ hs ↦ row_eq_bot_iff_of_grade_four hρ4 hI hs) hΩ

/-! ### The capped lift at the grade `4` -/

omit hρ4 in
/-- **The capped lift from a coatom at the grade `4` to `(univ, 4)`, in a scheme over the
amalgam of a seed with bottom apexes**, from the capped lift at the grade `3`.  The scheme `S` on
five points has every grade at most `4`; its cells of scope other than the ground set are the
images `o d` of the cells `d` of the amalgam, with their graded indices, and the row of `o a`, for
`a` of grade `4`, is `⊥` exactly below the grade `4`.  At the grade `4`, a labelling lawful below
`(univ, 4)` takes at every cell of grade `4` its value at a cell `t`, and, if not `⊥` there, is
`⊥` below the grade `4`; and the labelling of `Ω` at the cells of grade `4` alone is lawful below
`(univ, 4)` for every `Ω` self-visible at `4`.

If the prescription is `⊥` at the apex, lift its restriction below the grade `3` (with the
ambient, or with `⊥` when the ambient is not `⊥` at the grade `4`, where the cap is then `⊥`) and
extend by `⊥`; otherwise the prescription is `⊥` below its apex, and the lift is the labelling of
its apex label alone. -/
theorem cappedLift_four_of_oldCells {S : Scheme.{u} 5} (o : Fin I.amalgam.card → Fin S.card)
    (hgi : ∀ d, S.toCellScheme.gradedIndex (o d) = I.amalgam.toCellScheme.gradedIndex d)
    (hold : ∀ z, S.toCellScheme.scope z ≠ univ → ∃ d, z = o d)
    (hrow : ∀ a, I.amalgam.toCellScheme.grade a = 4 →
      ∀ z : S.toCellScheme.below (S.toCellScheme.gradedIndex (o a)),
        S.rows.row (o a) z = ⊥ ↔ S.toCellScheme.grade z.1 ≠ 4)
    (hgr : ∀ z, S.toCellScheme.grade z ≤ 4) (t : Fin S.card)
    (heq : ∀ w : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) (fun z ↦ w z) →
      ∀ z, S.toCellScheme.grade z = 4 → w z = w t)
    (hbot : ∀ w : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) (fun z ↦ w z) → w t ≠ ⊥ →
      ∀ z, S.toCellScheme.grade z ≠ 4 → w z = ⊥)
    (hΩ : ∀ Ω : Label.{u}, IsSelfVisible 4 Ω →
      S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4)
        (fun z ↦ if S.toCellScheme.grade z = 4 then Ω else ⊥))
    {B : Finset (Fin 5)} (hB : B = coatomC ∨ B = coatomD)
    (h3 : S.rows.CappedLift (X := (B, 3)) (Y := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, le_rfl⟩) :
    S.rows.CappedLift (X := (B, 4)) (Y := ((univ : Finset (Fin 5)), 4))
      ⟨subset_univ _, le_rfl⟩ := by
  have hgo (d) : S.toCellScheme.grade (o d) = I.amalgam.toCellScheme.grade d :=
    congrArg Prod.snd (hgi d)
  have hso (d) : S.toCellScheme.scope (o d) = I.amalgam.toCellScheme.scope d :=
    congrArg Prod.fst (hgi d)
  have hmem (z) : z ∈ S.toCellScheme.below ((univ : Finset (Fin 5)), 4) :=
    ⟨subset_univ _, hgr z⟩
  -- Step 1: the apex `a` at `(B, 4)` is the only cell of grade `4` below `(B, 4)`.
  have hBne : B ≠ univ := by rcases hB with rfl | rfl <;> decide
  have hBcard : #B = 4 := by rcases hB with rfl | rfl <;> decide
  obtain ⟨a, ha⟩ : ∃ a : Fin I.amalgam.card, I.amalgam.toCellScheme.gradedIndex a = (B, 4) := by
    refine I.exists_gradedIndex_eq _ ⟨?_, by omega, by rw [hBcard]⟩ hBne
    rcases hB with rfl | rfl
    · exact coatomC_mem_faces I
    · exact coatomD_mem_faces I
  have hag : I.amalgam.toCellScheme.grade a = 4 := congrArg Prod.snd ha
  have hag' : S.toCellScheme.grade (o a) = 4 := by rw [hgo, hag]
  have haB : o a ∈ S.toCellScheme.below (B, 4) := by
    rw [CellScheme.mem_below, hgi]; exact ha.le
  have huniq : ∀ z ∈ S.toCellScheme.below (B, 4), S.toCellScheme.grade z = 4 → z = o a := by
    intro z hz hz4
    obtain ⟨d, rfl⟩ := hold z fun h ↦ hBne (univ_subset_iff.mp (h ▸ hz.1))
    have hs : I.amalgam.toCellScheme.scope d ⊆ B := by rw [← hso]; exact hz.1
    have hg : I.amalgam.toCellScheme.grade d = 4 := by rw [← hgo]; exact hz4
    have hcard : 4 ≤ #(I.amalgam.toCellScheme.scope d) :=
      hg ▸ I.amalgam.isWellFormed.isWellFormed.grade_le_card d
    refine congrArg o (hI.eq_of_grade_four hg hag ?_)
    rw [show I.amalgam.toCellScheme.scope a = B from congrArg Prod.fst ha]
    exact eq_of_subset_of_card_le hs (by rw [hBcard]; exact hcard)
  have hbelow : ∀ z ∈ S.toCellScheme.below (B, 4),
      z ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex (o a)) := fun z hz ↦ by
    rw [hgi, ha]; exact hz
  -- Step 2: extend the prescription `p` and the ambient `q` by `⊥` to all cells (`p'`, `q'`); it
  -- is enough to lift `p'` against `q'`.  The ambient is constant at the grade `4`.
  refine (Rows.cappedLift_iff_forall_exists _).mpr fun c hc p q hp hq hpq ↦ ?_
  let p' := Rows.extendBot (B, 4) p
  let q' := Rows.extendBot ((univ : Finset (Fin 5)), 4) q
  have hpl : S.rows.IsLawfulBelow (B, 4) (fun z ↦ p' z) := Rows.isLawfulBelow_extendBot.mpr hp
  have hql : S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) (fun z ↦ q' z) :=
    Rows.isLawfulBelow_extendBot.mpr hq
  have hp'z : ∀ z (hz : z ∈ S.toCellScheme.below (B, 4)), p' z = p ⟨z, hz⟩ :=
    fun _ hz ↦ Rows.extendBot_of_mem p hz
  have hq'z : ∀ z, q' z = q ⟨z, hmem z⟩ := fun z ↦ Rows.extendBot_of_mem q (hmem z)
  have hpq' : ∀ z ∈ S.toCellScheme.below (B, 4), min (q' z) c = min (p' z) c :=
    fun z hz ↦ by
      rw [hp'z z hz, hq'z z]
      exact hpq ⟨z, hz⟩
  have hqa : q' (o a) = q' t := heq _ hql _ hag'
  suffices h : ∃ x : Fin S.card → Label.{u},
      S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 4) (fun z ↦ x z) ∧
      (∀ z, min (x z) c = min (q' z) c) ∧ ∀ z ∈ S.toCellScheme.below (B, 4), x z = p' z by
    obtain ⟨x, hx, hxq, hxp⟩ := h
    refine ⟨fun z ↦ x z, hx, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [hxq, hq'z z.1]
    · -- The restriction of `x` below `(univ, 4)`, at `z`.
      change x z.1 = p z
      rw [hxp z.1 z.2, hp'z z.1 z.2]
  by_cases hω : p' (o a) = ⊥
  · -- Step 3: the prescription is `⊥` at the apex.  If the ambient is not `⊥` at the grade `4`,
    -- the cap is `⊥`; replace the ambient by `⊥` (`q₃`), lift below the grade `3` by `h3`, and
    -- extend by `⊥` above the grade `3`.
    have hc0 : q' t ≠ ⊥ → c = ⊥ := fun h ↦ by
      have := hpq' _ haB
      rw [hω, min_bot_left, hqa] at this
      exact (min_eq_bot.mp this).resolve_left h
    let q₃ : Fin S.card → Label.{u} := fun z ↦ if q' t = ⊥ then q' z else ⊥
    have hq₃ : S.rows.IsLawfulBelow ((univ : Finset (Fin 5)), 3) (fun z ↦ q₃ z) := by
      by_cases h : q' t = ⊥
      · have he : (fun z : S.toCellScheme.below ((univ : Finset (Fin 5)), 3) ↦ q₃ z) =
            fun z : S.toCellScheme.below ((univ : Finset (Fin 5)), 3) ↦ q' z :=
          funext fun z ↦ ite_eq_left h
        rw [he]
        exact hql.mono (X := ((univ : Finset (Fin 5)), 3)) ⟨subset_rfl, by omega⟩
      · have he : (fun z : S.toCellScheme.below ((univ : Finset (Fin 5)), 3) ↦ q₃ z) =
            fun _ ↦ ⊥ :=
          funext fun z ↦ ite_eq_right h
        rw [he]
        exact Rows.isLawfulBelow_const_bot _
    have hq₃c : ∀ z, min (q₃ z) c = min (q' z) c := fun z ↦ by
      by_cases h : q' t = ⊥
      · exact congrArg (min · c) (ite_eq_left h)
      · rw [hc0 h, min_bot_right, min_bot_right]
    obtain ⟨x₃, hx₃, hx₃q, hx₃p⟩ := (Rows.cappedLift_iff_forall_exists _).mp h3 c
      (hc.mono (by omega)) (fun z ↦ p' z) (fun z ↦ q₃ z)
      (hpl.mono (X := (B, 3)) ⟨subset_rfl, by omega⟩) hq₃
      (fun z ↦ (hq₃c z.1).trans (hpq' z.1 ⟨z.2.1, z.2.2.trans (by omega)⟩))
    refine ⟨fun z ↦ if S.toCellScheme.grade z ≤ 3 then
      Rows.extendBot ((univ : Finset (Fin 5)), 3) x₃ z else ⊥,
      Rows.isLawfulBelow_extendAbove (Rows.isLawfulBelow_extendBot.mpr hx₃), fun z ↦ ?_,
      fun z hz ↦ ?_⟩
    · dsimp only
      by_cases hz3 : S.toCellScheme.grade z ≤ 3
      · have hzm : z ∈ S.toCellScheme.below ((univ : Finset (Fin 5)), 3) :=
          ⟨subset_univ _, hz3⟩
        rw [ite_eq_left hz3, Rows.extendBot_of_mem x₃ hzm, hx₃q ⟨z, hzm⟩]
        exact hq₃c z
      · have hz4 : S.toCellScheme.grade z = 4 := by have := hgr z; omega
        rw [ite_eq_right hz3, heq _ hql _ hz4]
        by_cases h : q' t = ⊥
        · rw [h]
        · rw [hc0 h, min_bot_right, min_bot_right]
    · dsimp only
      by_cases hz3 : S.toCellScheme.grade z ≤ 3
      · rw [ite_eq_left hz3, Rows.extendBot_of_mem x₃ ⟨subset_univ _, hz3⟩]
        exact hx₃p ⟨z, ⟨hz.1, hz3⟩⟩
      · have hz4 : S.toCellScheme.grade z = 4 := by have := hgr z; omega
        rw [ite_eq_right hz3, huniq z hz hz4, hω]
  · -- Step 4: the prescription is not `⊥` at the apex, hence `⊥` below the grade `4` (the row of
    -- the apex); the lift is the labelling of its apex label `Ω` alone.  If `c ≠ ⊥`, the ambient
    -- is not `⊥` at the grade `4`, hence `⊥` below it, and agrees with `Ω` capped at `c` there.
    obtain ⟨ho, hl, -⟩ := Rows.isLawfulBelow_iff_forall.mp hpl
    have hωsv : IsSelfVisible 4 (p' (o a)) := hag' ▸ ho _ haB
    refine ⟨fun z ↦ if S.toCellScheme.grade z = 4 then p' (o a) else ⊥, hΩ _ hωsv,
      fun z ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hc0 : c = ⊥
      · rw [hc0, min_bot_right, min_bot_right]
      have hΩq : q' t ≠ ⊥ := by
        intro h
        have := hpq' _ haB
        rw [hqa, h, min_bot_left] at this
        exact (min_eq_bot.mp this.symm).elim hω hc0
      dsimp only
      split_ifs with hz4
      · rw [heq _ hql _ hz4, ← hqa]
        exact (hpq' _ haB).symm
      · rw [hbot _ hql hΩq _ hz4]
    · dsimp only
      split_ifs with hz4
      · rw [huniq z hz hz4]
      · have := (hl _ haB).eq_bot (d := ⟨z, hbelow z hz⟩)
          ((hrow a hag ⟨z, hbelow z hz⟩).mpr hz4)
        exact ((min_eq_bot.mp this).resolve_right hω).symm

/-- **The capped lift from a coatom at the grade `4` to `(univ, 4)`**, from the capped lift at the
grade `3` (`cappedLift_four_of_oldCells`, with the old cells, the new cell at `(univ, 4)` and the
top row).  If the prescription is `⊥` at the apex, lift its restriction below the grade `3` (with
the ambient, or with `⊥` when the ambient is not `⊥` at the grade `4`, where the cap is then `⊥`)
and extend by `⊥`; otherwise the prescription is `⊥` below its apex, and the lift is the labelling
of its apex label alone. -/
theorem cappedLift_four {B : Finset (Fin 5)} (hB : B = coatomC ∨ B = coatomD)
    (h3 : (layerScheme I ρ).rows.CappedLift (X := (B, 3)) (Y := ((univ : Finset (Fin 5)), 3))
      ⟨subset_univ _, le_rfl⟩) :
    (layerScheme I ρ).rows.CappedLift (X := (B, 4)) (Y := ((univ : Finset (Fin 5)), 4))
      ⟨subset_univ _, le_rfl⟩ :=
  cappedLift_four_of_oldCells hI (oldCell I ρ) gradedIndex_oldCell
    (fun _ hz ↦ exists_eq_oldCell hz)
    (fun a ha ↦ row_eq_bot_iff_of_grade_four hρ4 hI (by rw [grade_oldCell, ha]))
    grade_le_four (newCell I ρ 4) (fun _ hw _ hz ↦ eq_newCell_four hρ4 hw hz)
    (fun _ hw hΩ _ hz ↦ eq_bot_of_newCell_four hρ4 hw hΩ hz)
    (fun _ hΩ ↦ isLawfulBelow_omegaLabel hρ4 hI hΩ) hB h3

end OrderedLayer

/-! ### The ordered-layer step from the grades below the top -/

namespace Seed

open OrderedLayer

variable {α : Ordinal.{u}} {I : Seed.{u} α 3} {ρ : LayerRows.{u}}

/-- **The top grade is automatic.**  For a seed with bottom apexes and layer rows whose row at
`(univ, 4)` is the top row, the ordered-layer step follows from its fields at the grades `k ≤ 3`:
the top row is the labelling of `ω + 4` at the cells of grade `4` alone, the lifts at the grade `4`
come from those at the grade `3` (`OrderedLayer.cappedLift_four`), and the labelling of `⊤` at the
cells of grade `4` alone extends the glued labelling. -/
theorem OrderedLayerStepBelowTop.orderedLayerStep (hI : I.HasBottomApexes)
    (hρ4 : ∀ X, ρ 4 X = topRow X) (h : I.OrderedLayerStepBelowTop ρ) : I.OrderedLayerStep ρ := by
  -- The top row, read off the graded indices, is the labelling of `ω + 4` alone.
  have htop (z : Fin (layerScheme I ρ).card) :
      ρ 4 ((layerScheme I ρ).toCellScheme.gradedIndex z) = omegaLabel I ρ (gridPoint 4 1) z := by
    rw [hρ4, topRow, omegaLabel]; rfl
  refine ⟨fun k hk1 hk4 z hz ↦ ?_, fun k hk1 hk4 ↦ ?_, fun k hk1 hk4 ↦ ?_, fun k hk1 hk4 ↦ ?_,
    ⟨omegaLabel I ρ ⊤, (isLawfulBelow_omegaLabel hρ4 hI (isSelfVisible_top 4)).isLawful
      mem_below_univ_four, fun d ↦ ?_⟩⟩
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact h.row_lt k hk1 hk3 z hz
    · rw [hρ4, topRow]
      split_ifs
      · exact gridPoint_lt_omega0_sq 4 1
      · exact WithBot.bot_lt_coe _
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact h.isLawfulBelow_row k hk1 hk3
    · exact (Rows.isLawfulBelow_congr fun z _ ↦ (htop z).symm).mp
        (isLawfulBelow_omegaLabel hρ4 hI (isSelfVisible_gridPoint 4 1))
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact h.cappedLift_left k hk1 hk3
    · exact cappedLift_four hρ4 hI (.inl rfl) (h.cappedLift_left 3 (by omega) le_rfl)
  · rcases (show k ≤ 3 ∨ k = 4 by omega) with hk3 | rfl
    · exact h.cappedLift_right k hk1 hk3
    · exact cappedLift_four hρ4 hI (.inr rfl) (h.cappedLift_right 3 (by omega) le_rfl)
  · rw [omegaLabel, grade_oldCell, hI.label_eq]

/-- **The completion from the ordered-layer step below the top grade**, for a seed with bottom
apexes and the top row at `(univ, 4)`. -/
theorem OrderedLayerStepBelowTop.nonempty_completionBelowFullGrade (hI : I.HasBottomApexes)
    (hρ4 : ∀ X, ρ 4 X = topRow X) (h : I.OrderedLayerStepBelowTop ρ) :
    Nonempty (CompletionBelowFullGrade I) :=
  (h.orderedLayerStep hI hρ4).nonempty_completionBelowFullGrade

end Seed

end VaughtConjecture

end
