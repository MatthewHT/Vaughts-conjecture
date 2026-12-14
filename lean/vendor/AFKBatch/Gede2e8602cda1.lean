-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Gdd578a1b86c7f
import AFKBatch.Gc07a484e1bf61
import AFKBatch.G348036b02106f
import AFKBatch.G145c172bfe096
import AFKBatch.G2021fa9b6b506
import VaughtConjecture.Label.StepWitness
import AFKBatch.Gf4ea621f161c7
import Mathlib.Data.Set.Countable
import Mathlib.Order.SuccPred.Basic
import InfinitaryLogic.Scott.GradedMatching
import InfinitaryLogic.Descriptive.SatisfactionBorel
import InfinitaryLogic.Karp.CarrierTheorem
import InfinitaryLogic.Lomega1omega.OpenBoundsSemantics
import InfinitaryLogic.Lomega1omega.QuantifierRank
import InfinitaryLogic.Descriptive.StructureIsoSetoid
import VaughtConjecture.Label.Transform
import InfinitaryLogic.Descriptive.BFScatteredSentence
import InfinitaryLogic.OrdinalCountability
import InfinitaryLogic.Descriptive.CodeTransport
import InfinitaryLogic.Descriptive.ScottDefinability


-- VaughtConjecture.Extension.Tower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.SmallArities

/-!
# The tower of field layers, and the step from the grade `j` to `j + 1`

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.6 (the recursion on the grade; here its first part: the
tower, the lifting invariant, and the step from the grade `j` to `j + 1`, under the two-face lift
at the grades `2 ≤ j + 1 ≤ m`); semantic contract, items 2–4.

Let `I` be a seed on `m + 2` points.  Its two coatoms are `univ.erase x` for the two points
`x ∈ {Fin.last (m + 1), Fin.castSucc (Fin.last m)}`; they meet in the **common face**, on `m`
points, a face of the amalgam (`Seed.commonFace_mem_faces`).

**The tower** (`Seed.tower`).  The canonical field layer of a scheme `S` at a grade `k`
(`Scheme.fieldLayer`, `VaughtConjecture.Extension.FieldLayer`) appends to `S` one cell of full
scope and grade `k` for each lawful labelling of `S` that is bottom above the grade `k` and fixed by
the orbit code at `k`, its *catalogue entry*; the row of each new cell reads its entry on the cells
of `S` and agreement heights on the new cells.  The *tower of field layers* is the sequence of
schemes `T j`: `T 0` is the amalgam, and `T (j + 1)` is the canonical field layer of `T j` at the
grade `j + 1` (`Seed.tower_succ`, by `rfl`), its *layer* at the grade `j + 1`.  It is defined by
recursion together with the property that every cell of `T j` has grade at most `j` or scope other
than the ground set (`Seed.tower_grade_le_or`), which makes the next layer defined.  The cells of
the amalgam, carried along `Fin.castAdd` through each layer (`Seed.towerEmbed`), are the *old
cells*; the others, the *new cells*, have full scope.

* **Prefix equations.**  The old cells form a lower embedding keeping scopes and grades, every cell
  of proper scope is old, the rows pull back to those of the amalgam, and the faces are those of the
  amalgam (`Seed.isLowerEmbedding_tower`, `Seed.mem_range_towerEmbed`, `Seed.comap_rows_tower`,
  `Seed.faces_tower`).  So the amalgam is a source prefix of every `T j` at the pairs whose face is
  not the ground set (`Seed.isSourcePrefix_tower`), and `T j` is a source prefix of `T (j + 1)` at
  the pairs of grade at most `j` (`Seed.isSourcePrefix_tower_succ`); lawfulness and lifts there are
  those of the scheme before (`Seed.isLawfulBelow_tower_iff`, `Seed.cappedLift_tower_iff`,
  `Seed.cappedLift_tower_succ`).
* **Structural laws.**  Every `T j` is consistent and coded, well formed up to the grade `m + 2`,
  of grades below `m + 2` up to the grade `m + 1`; its graded faces of proper scope carry old cells,
  and its layer at the grade `j + 1` has a cell at `(univ, j + 1)`.
* **Extension at the cap `⊥`** (`Seed.exists_isLawfulBelow_tower`, `Seed.exists_isLawful_tower`).
  A labelling of the amalgam lawful below the two coatoms at the grade `j` extends, unchanged at the
  old cells, to one lawful below `(univ, j)` in `T j`: at each layer the extension below the
  previous grade and the old cells of the grade are glued (`CellScheme.Rows.IsLawfulBelow.glue₃`)
  and extended through the new cells.  A lawful section of the amalgam extends to every `T j`,
  keeping every old label literally, the labels `⊤` included.  At the grade `2`, the extension
  through `T 1`, glued with the old cells of grade `2` and spliced with `⊥` above, has a catalogue
  entry of the layer at the grade `2` as its orbit code (`Seed.exists_orbitCode_mem_catalogue_two`).
* **Literal faces** (`TowerExamples.towerType`, `TowerExamples.restrictFace_left_towerType`,
  `TowerExamples.restrictFace_right_towerType`).  At a stage that is zero or a limit, `T j` for
  `j ≤ m + 2`, with the labels of the amalgam extended through the tower and reduced to the stage,
  is a stage type whose faces along the two coatoms are the two coatom types of the seed, labels
  included.

**The lifting invariant** (`Seed.TowerInvariant j`): for both coatoms `C` and every `j' ≤ j`, the
rows of `T j` lift capped from `(C, j')` to `(univ, j')`, at every cap self-visible at `j'` and for
every lawful ambient.  It holds at the grade `0` (no cells) and at the grade `1` at every arity
(`Seed.towerInvariant_one`): there the one-grade lift uses the coatoms at the grade `1` and the
common face, whose lift into the other coatom is a lift of the amalgam
(`Seed.cappedLift_commonFace_tower`); no lower layer is read.

**The step** (`Seed.towerInvariant_succ`, `Seed.towerInvariant_top`).  For the one-grade lift from
`(C, j + 1)` to `(B, j + 1)`, a *boundary triple* is a triple of pairs `U, V ≤ (B, j + 1)` and
`O ≤ U, V` with `(C, j + 1) ≤ U`, such that every cell below both `U` and `V` lies below `O`,
together with capped lifts from `(C, j + 1)` to `U` and from `O` to `V`; its *boundary* is the set
of cells below `U` or `V`.  In both cases below, the lift at the lower grade, which the
restoration of the lower prescriptions uses, is the invariant from `(C, j)` to `(univ, j)`.

* **At the grades `j + 1 ≤ m`, under the two-face lift** (`Seed.towerInvariant_succ`), one
  boundary triple serves at `⊥` and at the positive caps
  (`CellScheme.Rows.cappedLift_of_boundary_short`): `U = (C, j + 1)`, `V = (D, j + 1)` for the
  other coatom `D`, and `O` the common face at the grade `min (j + 1) m`; the lift from `O` to `V`
  is a lift of the amalgam.  At `⊥` the extension from the boundary is the extension at `⊥` through
  the whole tower (`Seed.extendsFromBoundary_bot_tower`).  At a positive cap `h` short at `j + 1`,
  along the row of a new cell with catalogue entry `a`, the boundary labelling is extended through
  the new cells of the layers `1, …, j` by the two-face lift `2FL(j)` below, glued with the old
  cells of the grade `j + 1` over `(C, j + 1)`, `(univ, j)` and `(D, j + 1)`, and extended through
  the new cells of the layer `j + 1` at the short cap
  (`Seed.extendsFromBoundary_tower_of_twoFaceLift`).
* **The step to the top grade `m + 1`, with no hypothesis beyond the invariant at `m`**
  (`Seed.towerInvariant_top`): at `⊥` the same triple, and at the positive caps
  `U = (C, m + 1)`, `V = (univ, m)`, `O = (C, m)`, with the invariant as the lift from `O` to `V`
  (`CellScheme.Rows.cappedLift_of_boundaries_short`).  The common face, on `m` points, carries no
  cell of the grade `m + 1`, so the other coatom's cells of the grade `m + 1` are reached by a lift
  within that coatom from the grade `m` (`Seed.exists_lift_union_of_lt_grade`), and the extension
  from the boundary reads no new cell across the two faces (`Seed.extendsFromBoundary_tower_top`).

**The two-face lift** `2FL(j)` (`Seed.TwoFaceLift j`): along every catalogue entry `a` of the layer
at the grade `j + 1`, at every cap `h` self-visible and short at `j + 1` with `⊥ < h`, a labelling
of the amalgam lawful below both coatoms at the grade `j + 1` and agreeing with `a` capped at `h`
extends through the new cells of the layers `1, …, j`, unchanged at the old cells of grade at most
`j`, to one lawful below `(univ, j)` agreeing with `a` capped at `h`.  It chooses one labelling of
the lower layers that respects both faces and the cap at once.  The cap `h` is short at `j + 1` but
need not be short at the grades of the layers it crosses.

* The invariant up to the grade `m + 1` holds under `2FL(j)` at the grades `2 ≤ j + 1 ≤ m`
  (`Seed.towerInvariant_of_twoFaceLift`), and at the arities `m ≤ 1` with no hypothesis
  (`Seed.towerInvariant_of_le_one`, which does not use `Seed.TwoFaceLift`).  `2FL(0)` holds, below
  `(univ, 0)` there being no cells (`Seed.twoFaceLift_zero`); `2FL(1)` is the first instance the
  step assumes, and at the arity `2` the only one.  It holds at every arity (`Seed.twoFaceLift_one`,
  module `VaughtConjecture.Extension.TwoFaceLift`).
* `2FL(j)` is a hypothesis on the seed here, at the grades `2 ≤ j + 1 ≤ m`: it is not a field of
  `Seed` and is not derived from the bountifulness of the amalgam.  For `j ≥ 2` it is not a property
  of every seed: `2FL(2)` fails for a legal seed on five points
  (`TwoFaceLiftCounterexample.not_twoFaceLift_two`, module
  `VaughtConjecture.Extension.TwoFaceLiftCounterexample`), a non-existence of the extension, not a
  limitation of an encoding.  For that seed the old cells of the grade `3` are *dead* (`⊥` in every
  labelling lawful below a coatom, `Seed.DeadAt 2`), and the step from deadness
  (`Seed.towerInvariant_succ_of_dead`, module `VaughtConjecture.Extension.DeadCellStep`), which uses
  the boundary triples of the step to the top grade, gives the invariant without `2FL(2)`.  The
  hypothesis of the step, stated exactly, is the existential two-face lift
  (`Seed.TwoFaceLiftExists`, module `VaughtConjecture.Extension.TwoFaceLiftExists`), implied by
  `2FL(j)` (for `j ≤ m`) and by deadness together with the invariant at `j`, and holding for a legal
  seed where neither `2FL(j)` nor deadness does.  It fails at `j = 2` for another legal seed on five
  points (`TwoFaceLiftExistsCounterexample.not_twoFaceLiftExists_two_seedL`, module
  `VaughtConjecture.Extension.TwoFaceLiftExistsCounterexample`), so the tower does not complete
  every seed; a completion of that seed by another construction is not refuted.  Bountifulness and
  legality of the tower and the completion below the full grade are proved from the invariant at the
  top grade in the module `VaughtConjecture.Extension.TwoFaceLift`: with no hypothesis at the
  arities `m ≤ 2`, and for a seed satisfying `2FL(j)` at the grades `2 ≤ j < m` at every arity.
  `StageType.HasApexCoatomExtensions` and `StageType.HasCoatomExtensions` at the stages that are
  zero or a limit are compiled in this repository (theorem named) by the levels of rank-normalized
  profiles over `T 2` (`StageType.hasApexCoatomExtensions`, `StageType.hasCoatomExtensions`), not by
  the tower alone.

**The union fill is refuted as a universal statement.**  With `V = (univ, j)` at every grade, as at
the top grade, the step would fill the other coatom's cells of the grade `j + 1` over the union of
the common face at the grade `j + 1` and `(D, j)`.  That *union fill* fails for a legal
seed on four points at the grade `2` (module `VaughtConjecture.Extension.UnionFillCounterexample`):
a row of the other coatom can couple a cell of the common face at the grade `j + 1` to a cell of
lower grade off it.  This refutes the union fill as a universal statement about seeds, not the
completion below the full grade, and it does not make every conditional instance vacuous: the
union fill holds, for instance, whenever the common face carries no cell of the grade, which is the
case of the top grade above.

No hypothesis on the stage enters, and no completion is assumed: the lifts off the full face come
from the bountifulness of the amalgam through the source prefix.  The completion at the arities
`m ≤ 1` is built without the tower (module `VaughtConjecture.Extension.SmallArityOne`).

## Placement

Checkpoint 2.6 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").

## References

The amalgam is [Kni26, Definition 4.3.1], with its bountifulness [Kni26, Lemma 4.3.2]; the
completion has the shape of [Kni26, Definition 4.3.14], not its rows.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-! ### The tower -/

/-- A scheme on `m + 2` points whose cells all have grade at most `j` or scope other than the
ground set lies above no cell at `(univ, j + 1)`. -/
private theorem not_univ_succ_le_of_forall {S : Scheme.{u} (m + 2)} {j : ℕ}
    (hS : ∀ d, S.toCellScheme.grade d ≤ j ∨ S.toCellScheme.scope d ≠ univ) (d : Fin S.card) :
    ¬ ((univ : Finset (Fin (m + 2))), j + 1) ≤ S.toCellScheme.gradedIndex d := fun hd ↦
  (hS d).elim (fun h ↦ absurd hd.2 (by simp only [CellScheme.gradedIndex_snd]; omega))
    fun h ↦ h (univ_subset_iff.mp hd.1)

/-- The tower together with the property that makes the next layer defined: every cell of the
scheme at the grade `j` has grade at most `j` or scope other than the ground set. -/
noncomputable def towerAux : (j : ℕ) → {S : Scheme.{u} (m + 2) //
    ∀ d, S.toCellScheme.grade d ≤ j ∨ S.toCellScheme.scope d ≠ univ}
  | 0 => ⟨I.amalgam.toScheme, fun d ↦ .inr (I.scope_ne_univ d)⟩
  | j + 1 => ⟨(towerAux j).1.fieldLayer (j + 1) (not_univ_succ_le_of_forall (towerAux j).2),
      fun d ↦ by
        induction d using Fin.addCases with
        | left d =>
          rw [Scheme.appendFullCellsScheme_grade_castAdd,
            Scheme.appendFullCellsScheme_scope_castAdd]
          exact ((towerAux j).2 d).imp_left fun h ↦ h.trans (Nat.le_succ j)
        | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le⟩

/-- The **tower of field layers** of a seed: the scheme `T j` reached after the grade `j`.  It is
the amalgam at `j = 0`, and `T (j + 1)` is the canonical field layer of `T j` at the grade `j + 1`
(`Seed.tower_succ`). -/
noncomputable abbrev tower (j : ℕ) : Scheme.{u} (m + 2) := (I.towerAux j).1

/-- Every cell of the scheme reached after the grade `j` has grade at most `j` or scope other than
the ground set: the new cells of the layers up to `j` have grade at most `j`, the old cells have
proper scope. -/
theorem tower_grade_le_or (j : ℕ) (d : Fin (I.tower j).card) :
    (I.tower j).toCellScheme.grade d ≤ j ∨ (I.tower j).toCellScheme.scope d ≠ univ :=
  (I.towerAux j).2 d

/-- No cell of the scheme reached after the grade `j` lies above `(univ, j + 1)`. -/
theorem not_univ_succ_le_tower (j : ℕ) (d : Fin (I.tower j).card) :
    ¬ ((univ : Finset (Fin (m + 2))), j + 1) ≤ (I.tower j).toCellScheme.gradedIndex d :=
  not_univ_succ_le_of_forall (I.tower_grade_le_or j) d

/-- The tower starts at the amalgam. -/
theorem tower_zero : I.tower 0 = I.amalgam.toScheme := rfl

/-- **The tower equation**: the scheme reached after the grade `j + 1` is the canonical field
layer at the grade `j + 1` of the scheme reached after the grade `j`. -/
theorem tower_succ (j : ℕ) :
    I.tower (j + 1) = (I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j) := rfl

/-- The **old cells** in the scheme reached after the grade `j`: the cells of the amalgam, along
`Fin.castAdd` once for each layer. -/
noncomputable def towerEmbed : (j : ℕ) → Fin I.amalgam.card ↪o Fin (I.tower j).card
  | 0 => RelEmbedding.refl _
  | j + 1 => (towerEmbed j).trans (Fin.castAddOrderEmb ((I.tower j).catalogue (j + 1)).card)

/-- At the grade `0` the old cells are the cells of the amalgam. -/
@[simp] theorem towerEmbed_zero (d : Fin I.amalgam.card) : I.towerEmbed 0 d = d := rfl

/-- At each layer the old cells are carried along `Fin.castAdd`. -/
@[simp] theorem towerEmbed_succ (j : ℕ) (d : Fin I.amalgam.card) :
    I.towerEmbed (j + 1) d =
      Fin.castAdd ((I.tower j).catalogue (j + 1)).card (I.towerEmbed j d) := rfl

/-- **The old cells form a lower embedding** of the amalgam into the scheme reached after the
grade `j`. -/
theorem isLowerEmbedding_tower : (j : ℕ) →
    I.amalgam.toCellScheme.IsLowerEmbedding (I.tower j).toCellScheme (I.towerEmbed j)
  | 0 => IsLowerEmbedding.id _
  | j + 1 => (Scheme.isLowerEmbedding_fieldLayer (I.tower j) (j + 1)
      (I.not_univ_succ_le_tower j)).comp (isLowerEmbedding_tower j)

/-- The old cells keep their scopes. -/
@[simp] theorem scope_towerEmbed : (j : ℕ) → (d : Fin I.amalgam.card) →
    (I.tower j).toCellScheme.scope (I.towerEmbed j d) = I.amalgam.toCellScheme.scope d
  | 0, _ => rfl
  | j + 1, d => (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans (scope_towerEmbed j d)

/-- The old cells keep their grades. -/
@[simp] theorem grade_towerEmbed (j : ℕ) (d : Fin I.amalgam.card) :
    (I.tower j).toCellScheme.grade (I.towerEmbed j d) = I.amalgam.toCellScheme.grade d :=
  (I.isLowerEmbedding_tower j).grade_eq d

/-- The old cells keep their graded indices. -/
@[simp] theorem gradedIndex_towerEmbed (j : ℕ) (d : Fin I.amalgam.card) :
    (I.tower j).toCellScheme.gradedIndex (I.towerEmbed j d) =
      I.amalgam.toCellScheme.gradedIndex d :=
  Prod.ext (I.scope_towerEmbed j d) (I.grade_towerEmbed j d)

/-- **Every cell of scope other than the ground set is old.** -/
theorem mem_range_towerEmbed : (j : ℕ) → (z : Fin (I.tower j).card) →
    (I.tower j).toCellScheme.scope z ≠ univ → z ∈ Set.range (I.towerEmbed j)
  | 0, z, _ => ⟨z, rfl⟩
  | j + 1, z, hz => by
    -- `I.tower (j + 1)` is the field layer of `I.tower j` (`Seed.tower_succ`, by `rfl`); `rw` does
    -- not apply under the dependent card, so the type is restated by `change`.
    change Fin ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).card at z
    induction z using Fin.addCases with
    | left z =>
      obtain ⟨d, rfl⟩ := mem_range_towerEmbed j z
        ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).symm.trans_ne hz)
      exact ⟨d, rfl⟩
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz

/-- The faces of every scheme of the tower are those of the amalgam. -/
theorem faces_tower : (j : ℕ) → (I.tower j).toCellScheme.faces = I.amalgam.toCellScheme.faces
  | 0 => rfl
  | j + 1 => faces_tower j

/-- **The amalgam is a source prefix of every scheme of the tower** at every pair whose face is not
the ground set. -/
theorem isSourcePrefix_tower {j : ℕ} {Y : Finset (Fin (m + 2)) × ℕ} (hY : Y.1 ≠ univ) :
    I.amalgam.toCellScheme.IsSourcePrefix (I.tower j).toCellScheme (I.towerEmbed j) Y :=
  ⟨I.isLowerEmbedding_tower j, I.scope_towerEmbed j, fun d hd ↦ I.mem_range_towerEmbed j d
    fun he ↦ hY (univ_subset_iff.mp (he ▸ (hd.1 : (I.tower j).toCellScheme.scope d ⊆ Y.1)))⟩

/-- **Each scheme of the tower is a source prefix of the next** at every pair of grade at most
the grade of the scheme. -/
theorem isSourcePrefix_tower_succ {j j' : ℕ} (hj' : j' ≤ j) :
    (I.tower j).toCellScheme.IsSourcePrefix (I.tower (j + 1)).toCellScheme
      (Fin.castAdd ((I.tower j).catalogue (j + 1)).card) (univ, j') :=
  Scheme.isSourcePrefix_fieldLayer _ _ (I.not_univ_succ_le_tower j) fun h ↦
    absurd h.2 (by simp only; omega)

/-- **The rows of every scheme of the tower pull back to those of the amalgam** along the old
cells. -/
theorem comap_rows_tower : (j : ℕ) →
    (I.tower j).rows.comap (I.isLowerEmbedding_tower j) = I.amalgam.rows
  | 0 => rfl
  | j + 1 => by
    -- `I.tower (j + 1)` is the field layer of `I.tower j` (`Seed.tower_succ`, by `rfl`).
    change (((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).rows.comap
      (Scheme.isLowerEmbedding_fieldLayer _ _ _)).comap (I.isLowerEmbedding_tower j) = _
    rw [Scheme.comap_rows_fieldLayer, comap_rows_tower j]

/-- **The rows of the next scheme pull back to those of the scheme reached before**, along the
cells of the layers below. -/
theorem comap_rows_tower_succ (j : ℕ) :
    (I.tower (j + 1)).rows.comap (Scheme.isLowerEmbedding_fieldLayer (I.tower j) (j + 1)
      (I.not_univ_succ_le_tower j)) = (I.tower j).rows :=
  Scheme.comap_rows_fieldLayer (hS := I.not_univ_succ_le_tower j)

/-- **Lawfulness below a pair whose face is not the ground set** is lawfulness in the amalgam, on
the old cells. -/
theorem isLawfulBelow_tower_iff {j : ℕ} {X : Finset (Fin (m + 2)) × ℕ} (hX : X.1 ≠ univ)
    {g : Fin (I.tower j).card → Label.{u}} :
    (I.tower j).rows.IsLawfulBelow X (fun x ↦ g x) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ g (I.towerEmbed j d)) := by
  have h := I.isSourcePrefix_tower (j := j) hX
  have hc : (I.tower j).rows.comap h.isLowerEmbedding = I.amalgam.rows := I.comap_rows_tower j
  rw [← h.isLawfulBelow_iff le_rfl, hc]
  rfl

/-- **Lifts below a pair whose face is not the ground set** are those of the amalgam. -/
theorem cappedLift_tower_iff {j : ℕ} {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : Y.1 ≠ univ) : (I.tower j).rows.CappedLift hXY ↔ I.amalgam.rows.CappedLift hXY := by
  have h := I.isSourcePrefix_tower (j := j) hY
  have hc : (I.tower j).rows.comap h.isLowerEmbedding = I.amalgam.rows := I.comap_rows_tower j
  rw [← h.cappedLift_iff hXY le_rfl, hc]

/-- **Lifts carried to the next scheme**: between pairs of grade at most `j`, a capped lift of the
scheme reached after the grade `j` is a capped lift of the next one. -/
theorem cappedLift_tower_succ {j j' : ℕ} (hj' : j' ≤ j) {X : Finset (Fin (m + 2)) × ℕ}
    {hX : X ≤ (univ, j')} (hl : (I.tower j).rows.CappedLift hX) :
    (I.tower (j + 1)).rows.CappedLift hX := by
  have h := I.isSourcePrefix_tower_succ hj'
  have hc : (I.tower (j + 1)).rows.comap h.isLowerEmbedding = (I.tower j).rows :=
    I.comap_rows_tower_succ j
  rw [← h.cappedLift_iff hX le_rfl, hc]
  exact hl

/-! ### Structural laws -/

/-- Every scheme of the tower up to the grade `m + 2` is well formed. -/
theorem isWellFormed_tower : (j : ℕ) → j ≤ m + 2 → (I.tower j).IsWellFormed
  | 0, _ => I.amalgam.isWellFormed
  | j + 1, hj => Scheme.isWellFormed_fieldLayer (hS := I.not_univ_succ_le_tower j)
      (isWellFormed_tower j (by omega)) (Nat.succ_pos j) hj

/-- Every scheme of the tower is consistent. -/
theorem isConsistent_tower : (j : ℕ) → (I.tower j).rows.IsConsistent
  | 0 => I.isConsistent
  | j + 1 => Scheme.isConsistent_fieldLayer (hS := I.not_univ_succ_le_tower j)
      (isConsistent_tower j)

/-- Every scheme of the tower is coded. -/
theorem isCoded_tower : (j : ℕ) → (I.tower j).IsCoded
  | 0 => I.amalgam.isCoded
  | j + 1 => Scheme.isCoded_fieldLayer (hS := I.not_univ_succ_le_tower j) (isCoded_tower j)

/-- Up to the grade `m + 1`, every cell of the tower has grade below `m + 2`. -/
theorem grade_tower_lt {j : ℕ} (hj : j ≤ m + 1) (d : Fin (I.tower j).card) :
    (I.tower j).toCellScheme.grade d < m + 2 := by
  rcases I.tower_grade_le_or j d with h | h
  · omega
  · obtain ⟨e, rfl⟩ := I.mem_range_towerEmbed j d h
    rw [grade_towerEmbed]
    exact I.grade_lt e

/-- **The graded faces off the ground set carry old cells**: every graded face of the amalgam of
scope other than the ground set is the graded index of an old cell of every scheme of the tower. -/
theorem exists_gradedIndex_eq_tower (j : ℕ) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hne : X.1 ≠ univ) :
    ∃ d, (I.tower j).toCellScheme.gradedIndex d = X := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq X hX hne
  exact ⟨I.towerEmbed j d, (I.gradedIndex_towerEmbed j d).trans hd⟩

/-- **The new layer has a cell at `(univ, j + 1)`**: the cell of the orbit code of the bottom
labelling. -/
theorem exists_gradedIndex_eq_univ_tower (j : ℕ) :
    ∃ t, (I.tower (j + 1)).toCellScheme.gradedIndex t = (univ, j + 1) := by
  obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
    (S := I.tower j) (k := j + 1) (p := fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _))
  exact ⟨Fin.natAdd _ i, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i⟩

/-- An old cell of grade at most `j` lies below `(univ, j)`. -/
theorem towerEmbed_mem_below {j : ℕ} {d : Fin I.amalgam.card}
    (hd : I.amalgam.toCellScheme.grade d ≤ j) :
    I.towerEmbed j d ∈ (I.tower j).toCellScheme.below (univ, j) :=
  ⟨subset_univ _, (I.grade_towerEmbed j d).trans_le hd⟩

/-! ### Extension at the cap `⊥` through the tower -/

/-- **A lawful section of the amalgam extends through the tower**: unchanged at the old cells, to a
lawful section of every scheme of the tower (`Scheme.exists_isLawful_fieldLayer` at each layer).
It keeps every old label literally, the labels `⊤` and those above the grade of the layer
included. -/
theorem exists_isLawful_tower : (j : ℕ) → {p : Fin I.amalgam.card → Label.{u}} →
    I.amalgam.rows.IsLawful p →
    ∃ r, (I.tower j).rows.IsLawful r ∧ ∀ d, r (I.towerEmbed j d) = p d
  | 0, _, hp => ⟨_, hp, fun _ ↦ rfl⟩
  | j + 1, _, hp => by
    obtain ⟨r, hr, hrp⟩ := exists_isLawful_tower j hp
    obtain ⟨r', hr', hr'p⟩ := Scheme.exists_isLawful_fieldLayer (S := I.tower j) (k := j + 1)
      (hS := I.not_univ_succ_le_tower j) hr
    exact ⟨r', hr', fun d ↦ (hr'p _).trans (hrp d)⟩

/-- A face omitting a point is not the ground set. -/
theorem ne_univ_erase (x : Fin (m + 2)) : univ.erase x ≠ univ :=
  (erase_ssubset (mem_univ x)).ne

/-- An old cell lies below a pair exactly when the cell of the amalgam does. -/
theorem towerEmbed_mem_below_iff {j : ℕ} {X : Finset (Fin (m + 2)) × ℕ}
    {d : Fin I.amalgam.card} :
    I.towerEmbed j d ∈ (I.tower j).toCellScheme.below X ↔ d ∈ I.amalgam.toCellScheme.below X := by
  rw [CellScheme.mem_below, CellScheme.mem_below, gradedIndex_towerEmbed]

/-- **Extension at the cap `⊥` through the tower.**  Let `univ.erase x` and `univ.erase y` be two
faces such that the scope of every cell of the amalgam lies in one of them.  A labelling of the
amalgam lawful below `(univ.erase x, j)` and `(univ.erase y, j)` extends, unchanged at the old
cells of grade at most `j`, to a labelling lawful below `(univ, j)` in the scheme reached after the
grade `j`.  At each layer `ℓ ≤ j`, the extension below `(univ, ℓ - 1)` and the old cells of grade
`ℓ` are glued over `(univ, ℓ - 1)`, `(univ.erase x, ℓ)` and `(univ.erase y, ℓ)`
(`CellScheme.Rows.IsLawfulBelow.glue₃`), and the result is extended through the new cells
(`Scheme.exists_isLawfulBelow_fieldLayer`: the orbit code read by the orbit decoder at the least
grid point, the natural strip kept).  No ambient enters, so no lift across the other coatom is
used. -/
theorem exists_isLawfulBelow_tower {x y : Fin (m + 2)}
    (hcov : ∀ d, I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y) (j : ℕ) {w : Fin I.amalgam.card → Label.{u}}
    (hwx : I.amalgam.rows.IsLawfulBelow (univ.erase x, j) fun d ↦ w d)
    (hwy : I.amalgam.rows.IsLawfulBelow (univ.erase y, j) fun d ↦ w d) :
    ∃ r : (I.tower j).toCellScheme.below (univ, j) → Label.{u},
      (I.tower j).rows.IsLawfulBelow (univ, j) r ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ j),
        r ⟨I.towerEmbed j d, I.towerEmbed_mem_below hd⟩ = w d := by
  classical
  induction j generalizing w with
  | zero =>
    refine ⟨fun _ ↦ ⊥, Rows.isLawfulBelow_const_bot _, fun d hd ↦ absurd hd ?_⟩
    have := I.amalgam.isWellFormed.isWellFormed.grade_pos d
    omega
  | succ j ih =>
    obtain ⟨r₀, hr₀, hr₀w⟩ := ih (hwx.mono (X := (univ.erase x, j)) ⟨subset_rfl, Nat.le_succ j⟩)
      (hwy.mono (X := (univ.erase y, j)) ⟨subset_rfl, Nat.le_succ j⟩)
    -- The extension below `(univ, j)`, with the old cells of grade `j + 1` read from `w`.
    obtain ⟨g, hgr, hgw⟩ : ∃ g : Fin (I.tower j).card → Label.{u},
        (∀ e (he : e ∈ (I.tower j).toCellScheme.below (univ, j)), g e = r₀ ⟨e, he⟩) ∧
        ∀ d, g (I.towerEmbed j d) = w d := by
      refine ⟨fun e ↦ if he : e ∈ (I.tower j).toCellScheme.below (univ, j) then r₀ ⟨e, he⟩
        else Function.extend (I.towerEmbed j) w (fun _ ↦ ⊥) e, fun e he ↦ dite_eq_left he,
        fun d ↦ ?_⟩
      by_cases hd : I.amalgam.toCellScheme.grade d ≤ j
      · exact (dite_eq_left (I.towerEmbed_mem_below hd)).trans (hr₀w d hd)
      · exact (dite_eq_right fun h ↦ hd ((I.grade_towerEmbed j d).symm.trans_le h.2)).trans
          ((I.towerEmbed j).injective.extend_apply _ _ _)
    have hgx : (I.tower j).rows.IsLawfulBelow (univ.erase x, j + 1) fun e ↦ g e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase x)]
      simpa only [hgw] using hwx
    have hgy : (I.tower j).rows.IsLawfulBelow (univ.erase y, j + 1) fun e ↦ g e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase y)]
      simpa only [hgw] using hwy
    have hgj : (I.tower j).rows.IsLawfulBelow (univ, j) fun e ↦ g e := by
      convert hr₀ using 1
      exact funext fun e ↦ hgr e e.2
    have hg : (I.tower j).rows.IsLawfulBelow (univ, j + 1) fun e ↦ g e := by
      refine Rows.IsLawfulBelow.glue₃ hgx hgj hgy fun e he ↦ ?_
      by_cases hej : (I.tower j).toCellScheme.grade e ≤ j
      · exact .inr (.inl ⟨subset_univ _, hej⟩)
      · obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed j e ((I.tower_grade_le_or j e).resolve_left hej)
        have hd : I.amalgam.toCellScheme.grade d ≤ j + 1 :=
          (I.grade_towerEmbed j d).symm.trans_le he.2
        rcases hcov d with h | h
        · exact .inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
        · exact .inr (.inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))
    obtain ⟨r, hr, hrg⟩ := Scheme.exists_isLawfulBelow_fieldLayer (S := I.tower j) (k := j + 1)
      (hS := I.not_univ_succ_le_tower j) (p := g) hg
    exact ⟨r, hr, fun d hd ↦ (hrg (I.towerEmbed j d) ((I.grade_towerEmbed j d).trans_le hd)).trans
      (hgw d)⟩

/-- **A labelling lawful below both coatoms at the grade `2` agrees with a labelling of `T 1`
whose orbit code is a catalogue entry**: if `w` is lawful below `(univ.erase x, 2)` for both
points `x` omitted by the coatoms, then some labelling `t` of the cells of `T 1` has its orbit code
at `2` in the catalogue of the layer at the grade `2`, and `t` equals `w` at the old cells of grade
at most `2`. -/
theorem exists_orbitCode_mem_catalogue_two {w : Fin I.amalgam.card → Label.{u}}
    (hwC : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), 2) fun d ↦ w d)
    (hwD : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), 2)
      fun d ↦ w d) :
    ∃ t : Fin (I.tower 1).card → Label.{u}, orbitCode 2 t ∈ (I.tower 1).catalogue 2 ∧
      ∀ d, I.amalgam.toCellScheme.grade d ≤ 2 → t (I.towerEmbed 1 d) = w d := by
  -- `t` is the extension of `w` through `T 1` (`Seed.exists_isLawfulBelow_tower`), glued with the
  -- old cells of grade `2` and spliced with `⊥` above the grade `2`.
  classical
  have hcov (d : Fin I.amalgam.card) :
      I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.last (m + 1)) ∨
        I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.castSucc (Fin.last m)) :=
    I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d) (I.scope_ne_univ d)
  have hwC1 : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), 1) fun d ↦ w d :=
    hwC.mono (X := (univ.erase (Fin.last (m + 1)), 1)) ⟨subset_rfl, by omega⟩
  have hwD1 : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), 1)
      fun d ↦ w d :=
    hwD.mono (X := (univ.erase (Fin.castSucc (Fin.last m)), 1)) ⟨subset_rfl, by omega⟩
  obtain ⟨r₁, hr₁, hr₁w⟩ := I.exists_isLawfulBelow_tower (w := w) hcov 1 hwC1 hwD1
  set W : Fin (I.tower 1).card → Label.{u} := Function.extend (I.towerEmbed 1) w (fun _ ↦ ⊥)
  have hWe (d : Fin I.amalgam.card) : W (I.towerEmbed 1 d) = w d :=
    (I.towerEmbed 1).injective.extend_apply _ _ _
  set g : Fin (I.tower 1).card → Label.{u} := fun e ↦
    if he : e ∈ (I.tower 1).toCellScheme.below (univ, 1) then r₁ ⟨e, he⟩ else W e
  have hgold (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 2) :
      g (I.towerEmbed 1 d) = w d := by
    by_cases he : I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below (univ, 1)
    · simp only [g, dite_eq_left he]
      exact hr₁w d (I.towerEmbed_mem_below_iff.mp he).2
    · simp only [g, dite_eq_right he]
      exact hWe d
  have hgb (e : Fin (I.tower 1).card)
      (he : e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 2) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 2)) :
      g e = W e := by
    have hsc : (I.tower 1).toCellScheme.scope e ≠ univ := fun hu ↦ he.elim
      (fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1)))
      fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1))
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsc
    have hd : I.amalgam.toCellScheme.grade d ≤ 2 :=
      he.elim (fun h ↦ (I.towerEmbed_mem_below_iff.mp h).2)
        fun h ↦ (I.towerEmbed_mem_below_iff.mp h).2
    rw [hgold d hd, hWe]
  have hold (d : Fin I.amalgam.card)
      (he : I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below (univ, 2)) :
      I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 2) ∨
        I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below (univ, 1) ∨
        I.towerEmbed 1 d ∈
          (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 2) := by
    have hd : I.amalgam.toCellScheme.grade d ≤ 2 := (I.towerEmbed_mem_below_iff.mp he).2
    rcases hcov d with h | h
    · exact .inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
    · exact .inr (.inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))
  have hglaw : (I.tower 1).rows.IsLawfulBelow (univ, 2) fun e ↦ g e := by
    refine Rows.IsLawfulBelow.glue₃ (U := (univ.erase (Fin.last (m + 1)), 2)) (V := (univ, 1))
      (W := (univ.erase (Fin.castSucc (Fin.last m)), 2)) ?_ ?_ ?_ ?_
    · have : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), 2) fun e ↦ W e := by
        rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]
        simpa only [hWe] using hwC
      convert this using 1
      exact funext fun e ↦ hgb e (.inl e.2)
    · convert hr₁ using 1
      exact funext fun e ↦ by simp only [g, dite_eq_left e.2]
    · have : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), 2)
          fun e ↦ W e := by
        rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]
        simpa only [hWe] using hwD
      convert this using 1
      exact funext fun e ↦ hgb e (.inr e.2)
    · intro e he
      rcases I.tower_grade_le_or 1 e with h1 | hsc
      · by_cases hsu : (I.tower 1).toCellScheme.scope e = univ
        · exact .inr (.inl ⟨hsu ▸ subset_rfl, h1⟩)
        · obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsu
          exact hold d he
      · obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsc
        exact hold d he
  refine ⟨(I.tower 1).toCellScheme.splice 2 (fun _ ↦ ⊥) g,
    Scheme.orbitCode_splice_bot_mem_catalogue (S := I.tower 1) (k := 2) (p := g) hglaw,
    fun d hd ↦ ?_⟩
  rw [CellScheme.splice_of_le (by rw [Seed.grade_towerEmbed]; exact hd), hgold d hd]

/-! ### The two coatoms and the common face -/

/-- The two points omitted by the coatoms are distinct. -/
theorem last_ne_castSucc : (Fin.last (m + 1) : Fin (m + 2)) ≠ Fin.castSucc (Fin.last m) :=
  (Fin.castSucc_lt_last _).ne'

/-- Two distinct points omitted by the coatoms are the two points, in some order. -/
theorem pair_cases {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) :
    (x = Fin.last (m + 1) ∧ y = Fin.castSucc (Fin.last m)) ∨
      (x = Fin.castSucc (Fin.last m) ∧ y = Fin.last (m + 1)) := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd rfl hxy

/-- Each point omitted by a coatom has another one. -/
theorem exists_other {x : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2)))) :
    ∃ y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))), x ≠ y := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, mem_insert_of_mem (mem_singleton_self _), last_ne_castSucc⟩
  · exact ⟨_, mem_insert_self _ _, last_ne_castSucc.symm⟩

/-- **The common face of the two coatoms is a face of the amalgam**: it is the face of the first
coatom type along `Fin.castSuccEmb`, and that type is the face of the amalgam along
`Fin.castSuccEmb`. -/
theorem commonFace_mem_faces : (univ.erase (Fin.last (m + 1))).erase (Fin.castSucc (Fin.last m)) ∈
    I.amalgam.toCellScheme.faces := by
  have h := (StageType.restrictFace_trans _ _ _ I.restrictFace_left).symm.trans
    I.restrictFace_face_left
  have hmem := (StageType.isSome_restrictFace_iff _ _).mp (by rw [h]; rfl)
  convert hmem using 1
  ext z
  simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply, ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨z, by omega⟩, rfl⟩
  · rintro ⟨a, ha⟩
    have := a.isLt
    omega

/-- The common face of two coatoms, in either order. -/
private theorem erase_inter_erase {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) :
    univ.erase x ∩ univ.erase y =
      (univ.erase (Fin.last (m + 1))).erase (Fin.castSucc (Fin.last m)) := by
  rcases pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]
    exact and_comm
  · ext z
    simp only [mem_inter, mem_erase, mem_univ, and_true]

/-- A coatom is a face of the amalgam. -/
theorem erase_mem_faces {x : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2)))) :
    univ.erase x ∈ I.amalgam.toCellScheme.faces := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [I.erase_last_mem_faces, I.erase_castSucc_mem_faces]

/-- A coatom has `m + 1` points. -/
theorem card_erase (x : Fin (m + 2)) : #(univ.erase x) = m + 1 := by
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  rfl

/-- The common face has `m` points. -/
private theorem card_erase_inter_erase {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) : #(univ.erase x ∩ univ.erase y) = m := by
  rw [erase_inter_erase hx hy hxy, card_erase_of_mem (mem_erase.mpr ⟨last_ne_castSucc.symm,
    mem_univ _⟩), card_erase]
  rfl

/-- Every cell of the amalgam lies on one of the two coatoms. -/
theorem scope_subset_or {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) (d : Fin I.amalgam.card) :
    I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y := by
  have h := I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d)
    (I.scope_ne_univ d)
  rcases pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h.symm]

/-- **The lift from the common face to the other coatom**, a lift of the amalgam: from
`(univ.erase x ∩ univ.erase y, min j m)` to `(univ.erase y, j)` in every scheme of the tower up
to the grade `m + 1`, through the source prefix and the bountifulness of the amalgam; below the
empty face, or at the grade `0`, there are no cells. -/
theorem cappedLift_commonFace_tower {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (hj : j ≤ m + 1) :
    (I.tower j).rows.CappedLift (X := (univ.erase x ∩ univ.erase y, min j m))
      (Y := (univ.erase y, j)) ⟨inter_subset_right, min_le_left _ _⟩ := by
  by_cases h0 : min j m = 0
  · exact (I.isWellFormed_tower j (by omega)).isWellFormed.cappedLift _ (Or.inl h0) _
  refine (I.cappedLift_tower_iff _ (ne_univ_erase y)).mpr (I.isBountiful ⟨?_, ?_, ?_⟩
    ⟨I.erase_mem_faces hy, ?_, ?_⟩ _)
  · rw [erase_inter_erase hx hy hxy]
    exact I.commonFace_mem_faces
  · exact Nat.pos_of_ne_zero h0
  · exact (min_le_right _ _).trans (card_erase_inter_erase hx hy hxy).ge
  · -- The grade of the coatom pair.
    change 0 < j
    omega
  · simp only [card_erase]
    exact hj

/-- **Extension at the cap `⊥` from the two coatoms**: in every scheme of the tower, a labelling
lawful below the two coatoms at the grade `j` extends, unchanged on them, to one lawful below
`(univ, j)` (`Seed.exists_isLawfulBelow_tower`). -/
theorem extendsFromBoundary_bot_tower {x y : Fin (m + 2)}
    (hcov : ∀ d, I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y) (j : ℕ) :
    (I.tower j).rows.ExtendsFromBoundary (univ.erase x, j) (univ.erase y, j) (univ, j) ⊥
      fun _ ↦ ⊥ := by
  intro w hwx hwy _
  obtain ⟨r, hr, hrw⟩ := I.exists_isLawfulBelow_tower hcov j (w := fun d ↦ w (I.towerEmbed j d))
    ((I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase x)).mp hwx)
    ((I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase y)).mp hwy)
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨d, hdj⟩ := d
  have hsc : (I.tower j).toCellScheme.scope d ≠ univ := fun he ↦ hd.elim
    (fun h ↦ ne_univ_erase x (univ_subset_iff.mp (he.ge.trans h.1)))
    fun h ↦ ne_univ_erase y (univ_subset_iff.mp (he.ge.trans h.1))
  obtain ⟨e, rfl⟩ := I.mem_range_towerEmbed j d hsc
  exact hrw e ((I.grade_towerEmbed j e).symm.trans_le hdj.2)

/-- **The cells below both coatoms lie below the common face**: at every grade `i`, in every scheme
of the tower up to the grade `m + 2`, a cell below `(univ.erase x, i)` and `(univ.erase y, i)` lies
below the common face at the grade `min i m`, its grade being at most the size of its scope. -/
theorem mem_below_commonFace_tower {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {k i : ℕ} (hk : k ≤ m + 2) (d : Fin (I.tower k).card)
    (hdx : d ∈ (I.tower k).toCellScheme.below (univ.erase x, i))
    (hdy : d ∈ (I.tower k).toCellScheme.below (univ.erase y, i)) :
    d ∈ (I.tower k).toCellScheme.below (univ.erase x ∩ univ.erase y, min i m) := by
  have hsub := subset_inter hdx.1 hdy.1
  exact ⟨hsub, le_min hdx.2 (((I.isWellFormed_tower k hk).isWellFormed.grade_le_card d).trans
    ((card_le_card hsub).trans (card_erase_inter_erase hx hy hxy).le))⟩

/-- **The rows of the new cells are short and never `⊤`**: the row of a cell of graded index
`(univ, j + 1)` in the scheme reached after the grade `j + 1` is the field row of its catalogue
entry, short at `j + 1` (`Scheme.isShort_ne_top_row_fieldLayer`). -/
theorem isShort_ne_top_rowBelow_tower {j : ℕ} {u : Fin (I.tower (j + 1)).card}
    (hu : (I.tower (j + 1)).toCellScheme.gradedIndex u = (univ, j + 1))
    (d : (I.tower (j + 1)).toCellScheme.below (univ, j + 1)) :
    IsShort (j + 1) ((I.tower (j + 1)).rows.rowBelow u hu d) ∧
      (I.tower (j + 1)).rows.rowBelow u hu d ≠ ⊤ := by
  obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := I.tower j) (k := j + 1)
    (hS := I.not_univ_succ_le_tower j) hu
  exact Scheme.isShort_ne_top_row_fieldLayer (hS := I.not_univ_succ_le_tower j) i _

/-- **The cover of `(univ, j + 1)`**: in the scheme reached after the grade `j`, every cell below
`(univ, j + 1)` lies below one of the coatoms at the grade `j + 1` or below `(univ, j)`: the new
cells have grade at most `j`, and every old cell lies on a coatom. -/
theorem mem_below_cover_tower {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (e : Fin (I.tower j).card)
    (he : e ∈ (I.tower j).toCellScheme.below (univ, j + 1)) :
    e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
      e ∈ (I.tower j).toCellScheme.below (univ, j) ∨
        e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1) := by
  by_cases hej : (I.tower j).toCellScheme.grade e ≤ j
  · exact .inr (.inl ⟨subset_univ _, hej⟩)
  · obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed j e ((I.tower_grade_le_or j e).resolve_left hej)
    have hd : I.amalgam.toCellScheme.grade d ≤ j + 1 :=
      (I.grade_towerEmbed j d).symm.trans_le he.2
    rcases I.scope_subset_or hx hy hxy d with h | h
    · exact .inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
    · exact .inr (.inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))

/-! ### The invariant -/

/-- The **lifting invariant** of the tower at the grade `j`: for both coatoms `univ.erase x` and
every grade `j' ≤ j`, the scheme reached after the grade `j` lifts capped from
`(univ.erase x, j')` to `(univ, j')`, at every cap self-visible at `j'` and for every lawful
ambient.  The lift is unrestricted: the restoration of the lower prescriptions uses it at the
owner labels, and the step to the top grade `m + 1` uses it at caps that are short at `m + 1` but
not at `m`, along ambients that are not rows of cells. -/
def TowerInvariant (j : ℕ) : Prop :=
  ∀ x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))), ∀ j' ≤ j,
    (I.tower j).rows.CappedLift (X := (univ.erase x, j')) (Y := (univ, j'))
      ⟨erase_subset _ _, le_rfl⟩

/-- **The invariant at the grade `0`**: there are no cells of grade `0`. -/
theorem towerInvariant_zero : I.TowerInvariant 0 := by
  intro x _ j' hj'
  obtain rfl : j' = 0 := by omega
  exact (I.isWellFormed_tower 0 (by omega)).isWellFormed.cappedLift _ (Or.inl rfl) _

/-- **The lift at grade one: the amalgam boundary.**  For the coatoms `univ.erase x` and
`univ.erase y`, the one-grade lift `CellScheme.Rows.cappedLift_of_boundary` at `j = 0` applies to
the first layer, with `U = (univ.erase x, 1)`, `V = (univ.erase y, 1)` and `O` the common face at
the grade `min 1 m`: the lower lift is from a pair with no cells, the lift from `O` to `V` is a lift
of the amalgam (`Seed.cappedLift_commonFace_tower`), the boundary is every old cell of grade `1`,
and the field layer extends from it at `⊥` and at every positive cap, its old cells of grade at
most `1` all having grade `1`. -/
theorem cappedLift_tower_one {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) :
    (I.tower 1).rows.CappedLift (X := (univ.erase x, 1)) (Y := (univ, 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  have hwf := (I.isWellFormed_tower 1 (by omega)).isWellFormed
  have hnot (z : Fin (m + 2)) : ¬ ((univ : Finset (Fin (m + 2))), 1) ≤ (univ.erase z, 1) :=
    fun h ↦ ne_univ_erase z (univ_subset_iff.mp h.1)
  have hcover (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 1) :
      I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase x, 1) ∨
        I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase y, 1) :=
    (I.scope_subset_or hx hy hxy d).imp (fun h ↦ ⟨h, hd⟩) fun h ↦ ⟨h, hd⟩
  have hpos (d : Fin I.amalgam.card) : 1 ≤ I.amalgam.toCellScheme.grade d :=
    (I.amalgam.isWellFormed.isWellFormed.gradedIndex_mem d).2.1
  -- `I.tower 1` is the field layer of `I.tower 0` (`Seed.tower_succ`, by `rfl`).
  change ((I.tower 0).fieldLayer 1 (I.not_univ_succ_le_tower 0)).rows.CappedLift _
  refine Rows.cappedLift_of_boundary (C := univ.erase x) (B := univ) (j := 0)
    (U := (univ.erase x, 1)) (V := (univ.erase y, 1))
    (O := (univ.erase x ∩ univ.erase y, min 1 m)) (erase_subset _ _) ?_
    (hwf.cappedLift _ (Or.inl rfl) _) le_rfl ⟨inter_subset_left, min_le_left _ _⟩
    ⟨inter_subset_right, min_le_left _ _⟩ ⟨erase_subset _ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    (fun d hdU hdV ↦ I.mem_below_commonFace_tower hx hy hxy (k := 1) (by omega) d hdU hdV)
    (Rows.cappedLift_refl _) (I.cappedLift_commonFace_tower hx hy hxy (j := 1) (by omega))
    (Scheme.extendsFromBoundary_bot_fieldLayer (hnot x) (hnot y) hcover)
    (I.exists_gradedIndex_eq_univ_tower 0) fun u hu ↦
      ⟨Scheme.isConsistent_fieldLayer I.isConsistent u,
        fun d ↦ (I.isShort_ne_top_rowBelow_tower (j := 0) hu d).1,
        fun d ↦ (I.isShort_ne_top_rowBelow_tower (j := 0) hu d).2, fun h hh hbot ↦
        Scheme.extendsFromBoundary_fieldLayer (fun d hd ↦ le_antisymm hd (hpos d)) (hnot x)
          (hnot y) hcover hu hh hbot⟩
  exact I.exists_gradedIndex_eq_tower 1
    ⟨I.erase_mem_faces hx, one_pos, by rw [card_erase]; omega⟩ (ne_univ_erase x)

/-- **The invariant at the grade `1`**, at every arity: the amalgam boundary
(`Seed.cappedLift_tower_one`).  No lower layer is crossed at the grade `1`. -/
theorem towerInvariant_one : I.TowerInvariant 1 := by
  intro x hx j' hj'
  obtain ⟨y, hy, hxy⟩ := exists_other hx
  rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl
  · exact (I.isWellFormed_tower 1 (by omega)).isWellFormed.cappedLift _ (Or.inl rfl) _
  · exact I.cappedLift_tower_one hx hy hxy

/-! ### The lift from the union within the face -/

/-- **The lift from the union within the face.**  Let `E` have fewer than `j + 1` points.  Every
cell below `(E, j + 1)` then has grade at most `j`, so on the face `univ.erase y` the union of the
cells below `(E, j + 1)` and below `(univ.erase y, j)` lies below `(univ.erase y, j)`.  A labelling
lawful below `(univ.erase y, j)` that agrees there with `a`, lawful below `(univ.erase y, j + 1)`,
capped at a cap `h` self-visible at `j + 1`, extends, unchanged on that union, to one lawful below
`(univ.erase y, j + 1)` agreeing with `a` capped at `h`: the lift within the face from the grade
`j` to `j + 1` (`CellScheme.Rows.cappedLift_of_fst_eq`).  This is the case of the union fill that
holds for every seed (compare `VaughtConjecture.Extension.UnionFillCounterexample`, where the
common face carries a cell of the grade). -/
theorem exists_lift_union_of_lt_grade {y : Fin (m + 2)} {E : Finset (Fin (m + 2))} {j : ℕ}
    (hj : #E < j + 1) {h : Label.{u}} (hh : IsSelfVisible (j + 1) h)
    {a : Fin I.amalgam.card → Label.{u}}
    (ha : I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) (fun d ↦ a d))
    {w : Fin I.amalgam.card → Label.{u}}
    (hw : I.amalgam.rows.IsLawfulBelow (univ.erase y, j) (fun d ↦ w d))
    (hag : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase y, j), min (w d) h = min (a d) h) :
    ∃ v : I.amalgam.toCellScheme.below (univ.erase y, j + 1) → Label.{u},
      I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) v ∧
      (∀ d : I.amalgam.toCellScheme.below (univ.erase y, j + 1),
        (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (E, j + 1) ∨
          (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (univ.erase y, j) →
            v d = w d) ∧
      ∀ d, min (v d) h = min (a d) h := by
  have hDD : ((univ.erase y, j) : Finset (Fin (m + 2)) × ℕ) ≤ (univ.erase y, j + 1) :=
    ⟨subset_rfl, Nat.le_succ j⟩
  obtain ⟨v, hv, hva, hvw⟩ := (Rows.cappedLift_iff_forall_exists hDD).mp
    (Rows.cappedLift_of_fst_eq hDD rfl) h hh (fun d ↦ w d) (fun d ↦ a d) hw ha
    fun d ↦ (hag d.1 d.2).symm
  refine ⟨v, hv, fun d hd ↦ ?_, hva⟩
  have hdD : (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (univ.erase y, j) := by
    refine hd.elim (fun hE ↦ ⟨d.2.1, ?_⟩) id
    have h1 := I.amalgam.isWellFormed.isWellFormed.grade_le_card d
    have h2 : #(I.amalgam.toCellScheme.scope d) ≤ #E := card_le_card hE.1
    -- The second component of the graded index is the grade.
    change I.amalgam.toCellScheme.grade d ≤ j
    omega
  exact hvw ⟨d, hdD⟩

/-- **The lift from the union within the face, from the grade `m` on**: the common face of the two
coatoms, on `m` points, carries no cell of a grade `j + 1 > m`, and the lift from the union of the
common face at the grade `j + 1` and the other coatom at the grade `j` is a lift within the other
coatom (`Seed.exists_lift_union_of_lt_grade`). -/
theorem exists_lift_union_of_le {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (hj : m ≤ j) {h : Label.{u}} (hh : IsSelfVisible (j + 1) h)
    {a : Fin I.amalgam.card → Label.{u}}
    (ha : I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) (fun d ↦ a d))
    {w : Fin I.amalgam.card → Label.{u}}
    (hw : I.amalgam.rows.IsLawfulBelow (univ.erase y, j) (fun d ↦ w d))
    (hag : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase y, j), min (w d) h = min (a d) h) :
    ∃ v : I.amalgam.toCellScheme.below (univ.erase y, j + 1) → Label.{u},
      I.amalgam.rows.IsLawfulBelow (univ.erase y, j + 1) v ∧
      (∀ d : I.amalgam.toCellScheme.below (univ.erase y, j + 1),
        (d : Fin I.amalgam.card) ∈
            I.amalgam.toCellScheme.below (univ.erase x ∩ univ.erase y, j + 1) ∨
          (d : Fin I.amalgam.card) ∈ I.amalgam.toCellScheme.below (univ.erase y, j) →
            v d = w d) ∧
      ∀ d, min (v d) h = min (a d) h :=
  I.exists_lift_union_of_lt_grade (by rw [card_erase_inter_erase hx hy hxy]; omega) hh ha hw hag

/-! ### The two-face lift -/

/-- **The two-face lift `2FL(j)`** of the tower at the grade `j`: for every catalogue entry `a` of
the layer at the grade `j + 1` and every cap `h` self-visible and short at `j + 1` with `⊥ < h`,
every labelling `w` of the amalgam lawful below both coatoms at the grade `j + 1` that agrees with
`a` capped at `h` at the old cells of grade at most `j + 1` extends, unchanged at the old cells of
grade at most `j`, to a labelling lawful below `(univ, j)` in the scheme reached after the grade
`j` that agrees with `a` capped at `h` at every cell below `(univ, j)`.

It is the extension from the boundary that the step to the grade `j + 1` uses at the positive caps
(`Seed.extendsFromBoundary_tower_of_twoFaceLift`), read on the scheme before the layer, and
equivalent to that hypothesis of the step (`Seed.twoFaceLift_iff_extendsFromBoundary`):

* `a` ranges over the catalogue entries at the grade `j + 1`, not over all lawful labellings: the
  ambient at a positive cap is the row of a cell of the new layer, which reads its entry on the
  scheme before (`Scheme.fieldRow_castAdd`);
* `h` ranges over the caps self-visible and short at `j + 1` with `⊥ < h`, the source caps of the
  owner alignment; at the cap `⊥` no ambient enters, and the extension is
  `Seed.exists_isLawfulBelow_tower`.  The cap need not be short at the grades `1, …, j` of the
  layers below `(univ, j)`;
* `w` ranges over the labellings lawful below both coatoms at the grade `j + 1` that agree with `a`
  capped at `h`: in the step it is the aligned encoding of the prescription on one coatom glued
  with its lift into the other coatom, a lift of the amalgam.  The one-grade lift
  (`CellScheme.Rows.cappedLift_of_boundary_short`) asks for the extension along every row of the
  new layer, at every such cap, of every such labelling; the step itself meets only the rows of
  the new cells to which its owner alignments align, the source caps and the glued aligned
  encodings of those alignments.

Lawfulness of `w` at the grade `j + 1`, not only at `j`, is part of the hypothesis: the old cells of
the grade `j + 1` are not below `(univ, j)`, but they constrain `w` below it.

It is not the invariant at the grade `j + 1` in another form.  It concerns the scheme before the
layer at the grade `j + 1` and asserts nothing about the new cells of that grade; it prescribes both
coatoms at once, rather than lifting from one coatom with the other free; it is required only at
the caps short at `j + 1` and along catalogue entries, not at every self-visible cap and ambient;
and its labelling agrees with `a` only capped at `h`, with nothing asserted above `h` on the new
cells.  The invariant at `j + 1` follows from it together with the invariant at `j`, the
restoration of the lower prescriptions, the owner alignment, and the extension through the layer at
`j + 1` (`Seed.towerInvariant_succ`).  At the grade `j = 0`
it holds (`Seed.twoFaceLift_zero`); it is assumed by the step at the grades `2 ≤ j + 1 ≤ m`
(`Seed.towerInvariant_of_twoFaceLift`).  `2FL(1)` holds at every arity (`Seed.twoFaceLift_one`);
`2FL(2)` fails for a legal seed on five points (`TwoFaceLiftCounterexample.not_twoFaceLift_two`),
so for `j ≥ 2` it is a hypothesis on the seed, not a property of every seed. -/
def TwoFaceLift (j : ℕ) : Prop :=
  ∀ a ∈ (I.tower j).catalogue (j + 1),
  ∀ h : Label.{u}, IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
  ∀ w : Fin I.amalgam.card → Label.{u},
    I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), j + 1) (fun d ↦ w d) →
    I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), j + 1)
      (fun d ↦ w d) →
    (∀ d, I.amalgam.toCellScheme.grade d ≤ j + 1 →
      min (w d) h = min (a (I.towerEmbed j d)) h) →
    ∃ r : (I.tower j).toCellScheme.below (univ, j) → Label.{u},
      (I.tower j).rows.IsLawfulBelow (univ, j) r ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ j),
        r ⟨I.towerEmbed j d, I.towerEmbed_mem_below hd⟩ = w d) ∧
      ∀ e, min (r e) h = min (a e) h

/-- **`2FL(0)` holds**: below `(univ, 0)` there are no cells. -/
theorem twoFaceLift_zero : I.TwoFaceLift 0 := by
  intro a _ h _ _ _ w _ _ _
  have hno (e : Fin (I.tower 0).card) : e ∉ (I.tower 0).toCellScheme.below (univ, 0) := by
    intro he
    have h1 := (I.isWellFormed_tower 0 (by omega)).isWellFormed.grade_pos e
    have h2 : (I.tower 0).toCellScheme.grade e ≤ 0 := he.2
    omega
  refine ⟨fun _ ↦ ⊥, Rows.isLawfulBelow_const_bot _, fun d hd ↦ ?_, fun e ↦ absurd e.2 (hno _)⟩
  have := I.amalgam.isWellFormed.isWellFormed.grade_pos d
  omega

/-! ### The step from the grade `j` to `j + 1` -/

/-- **Extension from the boundary through the new layer.**  Let `U` and `V` be pairs of grade at
most `j + 1` not above `(univ, j + 1)`, and `h` self-visible and short at `j + 1` with `⊥ < h`.
Suppose that in the scheme reached after the grade `j`, along every catalogue entry `a` at the grade
`j + 1`, every labelling lawful below `U` and `V` that agrees with `a` capped at `h` on their cells
is, on those cells, some labelling lawful below `(univ, j + 1)` that agrees with `a` capped at `h`
below `(univ, j + 1)`.  Then the rows of the scheme reached after the grade `j + 1` extend from the
boundary of `U` and `V` at `h` along the row of every new cell of the grade `j + 1`: restrict to
the scheme before, complete there, and extend through the new cells
(`Scheme.exists_extension_fieldLayer`, at a short cap, where the orbit code has relative room). -/
theorem extendsFromBoundary_tower_of_forall {j : ℕ} {U V : Finset (Fin (m + 2)) × ℕ}
    (hU : ¬ ((univ : Finset (Fin (m + 2))), j + 1) ≤ U)
    (hV : ¬ ((univ : Finset (Fin (m + 2))), j + 1) ≤ V) (hUj : U.2 ≤ j + 1) (hVj : V.2 ≤ j + 1)
    {h : Label.{u}} (hh : IsSelfVisible (j + 1) h) (hs : IsShort (j + 1) h) (hbot : ⊥ < h)
    (hfill : ∀ a ∈ (I.tower j).catalogue (j + 1), ∀ w : Fin (I.tower j).card → Label.{u},
      (I.tower j).rows.IsLawfulBelow U (fun e ↦ w e) →
      (I.tower j).rows.IsLawfulBelow V (fun e ↦ w e) →
      (∀ e, e ∈ (I.tower j).toCellScheme.below U ∨ e ∈ (I.tower j).toCellScheme.below V →
        min (w e) h = min (a e) h) →
      ∃ g : Fin (I.tower j).card → Label.{u},
        (I.tower j).rows.IsLawfulBelow (univ, j + 1) (fun e ↦ g e) ∧
        (∀ e, e ∈ (I.tower j).toCellScheme.below U ∨ e ∈ (I.tower j).toCellScheme.below V →
          g e = w e) ∧
        ∀ e ∈ (I.tower j).toCellScheme.below (univ, j + 1), min (g e) h = min (a e) h)
    {u : Fin (I.tower (j + 1)).card}
    (hu : (I.tower (j + 1)).toCellScheme.gradedIndex u = (univ, j + 1)) :
    (I.tower (j + 1)).rows.ExtendsFromBoundary U V (univ, j + 1) h
      ((I.tower (j + 1)).rows.rowBelow u hu) := by
  intro w hwU hwV hwS
  obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := I.tower j) (k := j + 1)
    (hS := I.not_univ_succ_le_tower j) hu
  set a := (I.tower j).catalogueEntry (j + 1) i
  have ha := Scheme.catalogueEntry_mem (S := I.tower j) (k := j + 1) i
  have hrowBelow (d : (I.tower (j + 1)).toCellScheme.below (univ, j + 1)) :
      (I.tower (j + 1)).rows.rowBelow (Fin.natAdd _ i) hu d = (I.tower j).fieldRow (j + 1) a d.1 :=
    Scheme.fieldLayer_row_natAdd (hS := I.not_univ_succ_le_tower j) i _
  have hw₁U : (I.tower j).rows.IsLawfulBelow U fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := I.tower j) (k := j + 1)
      (r := fun i ↦ (I.tower j).fieldRow (j + 1) ((I.tower j).catalogueEntry (j + 1) i))
      (h := I.not_univ_succ_le_tower j) (v := w) hU).mp hwU
  have hw₁V : (I.tower j).rows.IsLawfulBelow V fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := I.tower j) (k := j + 1)
      (r := fun i ↦ (I.tower j).fieldRow (j + 1) ((I.tower j).catalogueEntry (j + 1) i))
      (h := I.not_univ_succ_le_tower j) (v := w) hV).mp hwV
  have hgi (e : Fin (I.tower j).card) :
      ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).toCellScheme.gradedIndex
        (Fin.castAdd _ e) = (I.tower j).toCellScheme.gradedIndex e :=
    Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e
  -- An old cell lies below a pair in the field layer exactly when it does in the scheme before.
  have hmem {X : Finset (Fin (m + 2)) × ℕ} (e : Fin (I.tower j).card) :
      Fin.castAdd ((I.tower j).catalogue (j + 1)).card e ∈
          (I.tower (j + 1)).toCellScheme.below X ↔ e ∈ (I.tower j).toCellScheme.below X := by
    -- `I.tower (j + 1)` is the field layer of `I.tower j` (`Seed.tower_succ`, by `rfl`).
    change ((I.tower j).fieldLayer (j + 1)
      (I.not_univ_succ_le_tower j)).toCellScheme.gradedIndex (Fin.castAdd _ e) ≤ X ↔ _
    rw [hgi]
    rfl
  have hag (e : Fin (I.tower j).card)
      (he : e ∈ (I.tower j).toCellScheme.below U ∨ e ∈ (I.tower j).toCellScheme.below V) :
      min (w (Fin.castAdd _ e)) h = min (a e) h := by
    have hle : (I.tower j).toCellScheme.grade e ≤ j + 1 :=
      he.elim (fun h' ↦ h'.2.trans hUj) fun h' ↦ h'.2.trans hVj
    have := hwS ⟨_, Scheme.castAdd_mem_below (hS := I.not_univ_succ_le_tower j) hle⟩
      (he.imp (hmem e).mpr (hmem e).mpr)
    rwa [hrowBelow, Scheme.fieldRow_castAdd] at this
  obtain ⟨g, hg, hgw, hga⟩ := hfill a ha (fun e ↦ w (Fin.castAdd _ e)) hw₁U hw₁V hag
  obtain ⟨r, hr, hrg, hrS⟩ := Scheme.exists_extension_fieldLayer (S := I.tower j) (k := j + 1)
    (hS := I.not_univ_succ_le_tower j) (p := g) hg ha hh hbot (.inl hs)
    fun d hd ↦ hga d ⟨subset_univ _, hd⟩
  refine ⟨r, hr, fun d hd ↦ ?_, fun d ↦ by rw [hrowBelow]; exact hrS d⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_castAdd_eq_of_boundary (S := I.tower j) (k := j + 1)
    (hS := I.not_univ_succ_le_tower j) hU hV hd
  rw [hrg e he]
  exact hgw e (hd.imp (hmem e).mp (hmem e).mp)

/-- **The boundary labelling at the top grade, completed on the scheme reached after the grade
`j`.**  Let `m ≤ j`, `C = univ.erase x` and `D = univ.erase y` the two coatoms, `w` a labelling of
the scheme reached after the grade `j` lawful below `(C, j + 1)` and `(univ, j)`, and `a` a lawful
section of it agreeing with `w` capped at `h` (self-visible at `j + 1`) on the cells below
`(C, j + 1)` or `(univ, j)`.  Some labelling lawful below `(univ, j + 1)` is `w` on those cells and
agrees with `a` capped at `h` at every cell below `(univ, j + 1)`.  Below `(D, j + 1)` there are
only old cells; there the boundary labelling is lifted within `D` from the grade `j`, read on the
amalgam (`Seed.exists_lift_union_of_le`: the common face carries no cell of the grade `j + 1`), and
the three pieces are glued (`CellScheme.Rows.IsLawfulBelow.glue₃`): every new cell has grade at most
`j`, and an old cell of grade `j + 1` lies on `C` or on `D`.  The new cells keep the cap of `w`; the
lift within `D` does not reach them. -/
theorem exists_isLawfulBelow_top {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (hj : m ≤ j)
    {w : Fin (I.tower j).card → Label.{u}}
    (hwU : (I.tower j).rows.IsLawfulBelow (univ.erase x, j + 1) fun d ↦ w d)
    (hwV : (I.tower j).rows.IsLawfulBelow (univ, j) fun d ↦ w d)
    {a : Fin (I.tower j).card → Label.{u}} (ha : (I.tower j).rows.IsLawful a) {h : Label.{u}}
    (hh : IsSelfVisible (j + 1) h)
    (hag : ∀ e, e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
      e ∈ (I.tower j).toCellScheme.below (univ, j) → min (w e) h = min (a e) h) :
    ∃ g : Fin (I.tower j).card → Label.{u},
      (I.tower j).rows.IsLawfulBelow (univ, j + 1) (fun d ↦ g d) ∧
      (∀ e, e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ, j) → g e = w e) ∧
      ∀ e ∈ (I.tower j).toCellScheme.below (univ, j + 1), min (g e) h = min (a e) h := by
  classical
  have hDne := ne_univ_erase y
  -- The lift within the other coatom, read on the amalgam.
  obtain ⟨v, hv, hvw, hva⟩ := I.exists_lift_union_of_le hx hy hxy hj hh
    (a := fun d ↦ a (I.towerEmbed j d))
    ((I.isLawfulBelow_tower_iff (g := a) hDne).mp (ha.isLawfulBelow _))
    (w := fun d ↦ w (I.towerEmbed j d))
    ((I.isLawfulBelow_tower_iff (g := w) hDne).mp
      (hwV.mono (X := (univ.erase y, j)) ⟨subset_univ _, le_rfl⟩))
    fun d hd ↦ hag _ (.inr (I.towerEmbed_mem_below_iff.mpr ⟨hd.1.trans (subset_univ _), hd.2⟩))
  -- The lift, carried to the scheme reached after the grade `j`.
  have P := I.isSourcePrefix_tower (j := j) (Y := (univ.erase y, j + 1)) hDne
  have hc : (I.tower j).rows.comap P.isLowerEmbedding = I.amalgam.rows := I.comap_rows_tower j
  obtain ⟨v', hv', hv'v⟩ := P.exists_isLawfulBelow le_rfl (s := v) (by rw [hc]; exact hv)
  have hv't (t : I.amalgam.toCellScheme.below (univ.erase y, j + 1)) :
      v' ⟨I.towerEmbed j t, I.towerEmbed_mem_below_iff.mpr t.2⟩ = v t :=
    hv'v t
  -- A cell below `(D, j + 1)` is old.
  have hold (e : Fin (I.tower j).card)
      (he : e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1)) :
      ∃ t : I.amalgam.toCellScheme.below (univ.erase y, j + 1), I.towerEmbed j t = e := by
    obtain ⟨t, rfl⟩ := I.mem_range_towerEmbed j e fun hsc ↦
      hDne (univ_subset_iff.mp (hsc.ge.trans he.1))
    exact ⟨⟨t, I.towerEmbed_mem_below_iff.mp he⟩, rfl⟩
  -- The glued labelling: `w` on the boundary, the lift elsewhere below `(D, j + 1)`.
  obtain ⟨g, hgb, hgo⟩ : ∃ g : Fin (I.tower j).card → Label.{u},
      (∀ e, e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ, j) → g e = w e) ∧
      ∀ e (he : e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1)),
        ¬ (e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
          e ∈ (I.tower j).toCellScheme.below (univ, j)) → g e = v' ⟨e, he⟩ :=
    ⟨fun e ↦ if e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ, j) then w e
      else Rows.extendBot (univ.erase y, j + 1) v' e,
      fun e hb ↦ ite_eq_left hb, fun e he hb ↦ (ite_eq_right hb).trans
        (Rows.extendBot_of_mem v' he)⟩
  have hgD (e : Fin (I.tower j).card)
      (he : e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1)) : g e = v' ⟨e, he⟩ := by
    by_cases hb : e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ, j)
    · rw [hgb e hb]
      obtain ⟨t, rfl⟩ := hold e he
      rw [hv't t]
      refine (hvw t ?_).symm
      rcases hb with hb | hb
      · exact .inl ⟨subset_inter (I.towerEmbed_mem_below_iff.mp hb).1 t.2.1, t.2.2⟩
      · exact .inr ⟨t.2.1, (I.towerEmbed_mem_below_iff.mp hb).2⟩
    · exact hgo e he hb
  refine ⟨g, Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, j + 1)) (V := (univ, j))
    (W := (univ.erase y, j + 1)) ?_ ?_ ?_ (I.mem_below_cover_tower hx hy hxy), hgb,
    fun e he ↦ ?_⟩
  · convert hwU using 1
    exact funext fun e ↦ hgb e (.inl e.2)
  · convert hwV using 1
    exact funext fun e ↦ hgb e (.inr e.2)
  · convert hv' using 1
    exact funext fun e ↦ hgD e e.2
  · rcases I.mem_below_cover_tower hx hy hxy e he with hb | hb | hb
    · rw [hgb e (.inl hb)]
      exact hag e (.inl hb)
    · rw [hgb e (.inr hb)]
      exact hag e (.inr hb)
    · rw [hgD e hb]
      obtain ⟨t, rfl⟩ := hold e hb
      rw [hv't t]
      exact hva t

/-- **Extension from the boundary at the top grade, at a short positive cap.**  For `m ≤ j`,
along the row of a new cell `u` of graded index `(univ, j + 1)`, at a cap `h` self-visible and
short at `j + 1` with `⊥ < h`, every labelling lawful below `(univ.erase x, j + 1)` and below
`(univ, j)` that agrees with the row of `u` capped at `h` on the boundary extends, unchanged there,
to a labelling lawful below `(univ, j + 1)` that agrees with the row of `u` capped at `h`
everywhere: the boundary labelling is completed below `(univ, j + 1)` in the scheme reached after
the grade `j` along the catalogue entry of `u` (`Seed.exists_isLawfulBelow_top`), then extended
through the new cells. -/
theorem extendsFromBoundary_tower_top {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (hj : m ≤ j) {u : Fin (I.tower (j + 1)).card}
    (hu : (I.tower (j + 1)).toCellScheme.gradedIndex u = (univ, j + 1)) {h : Label.{u}}
    (hh : IsSelfVisible (j + 1) h) (hs : IsShort (j + 1) h) (hbot : ⊥ < h) :
    (I.tower (j + 1)).rows.ExtendsFromBoundary (univ.erase x, j + 1) (univ, j) (univ, j + 1) h
      ((I.tower (j + 1)).rows.rowBelow u hu) :=
  I.extendsFromBoundary_tower_of_forall (fun h ↦ ne_univ_erase x (univ_subset_iff.mp h.1))
    (fun h ↦ absurd h.2 (by simp only; omega)) le_rfl (Nat.le_succ j) hh hs hbot
    (fun _ ha _ hwU hwV hag ↦ I.exists_isLawfulBelow_top hx hy hxy hj hwU hwV
      (Scheme.mem_catalogue.mp ha).1 hh hag) hu

/-- **The boundary labelling, completed on the scheme reached after the grade `j`, by the two-face
lift.**  Let `C = univ.erase x` and `D = univ.erase y` be the two coatoms, `a` a catalogue entry at
the grade `j + 1`, `h` self-visible and short at `j + 1` with `⊥ < h`, and `w` a labelling of the
scheme reached after the grade `j` lawful below `(C, j + 1)` and `(D, j + 1)` that agrees with `a`
capped at `h` on their cells.  Under `2FL(j)` some labelling lawful below `(univ, j + 1)` is `w` on
those cells and agrees with `a` capped at `h` at every cell below `(univ, j + 1)`: the two-face lift
below `(univ, j)`, glued with `w` over `(C, j + 1)`, `(univ, j)` and `(D, j + 1)`
(`CellScheme.Rows.IsLawfulBelow.glue₃`).  The old cells below `(univ, j)` lie on `C` or on `D`,
where the two-face lift is `w`. -/
theorem exists_isLawfulBelow_of_twoFaceLift {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (h2 : I.TwoFaceLift j) {a : Fin (I.tower j).card → Label.{u}}
    (ha : a ∈ (I.tower j).catalogue (j + 1)) {h : Label.{u}} (hh : IsSelfVisible (j + 1) h)
    (hs : IsShort (j + 1) h) (hbot : ⊥ < h) {w : Fin (I.tower j).card → Label.{u}}
    (hwx : (I.tower j).rows.IsLawfulBelow (univ.erase x, j + 1) fun e ↦ w e)
    (hwy : (I.tower j).rows.IsLawfulBelow (univ.erase y, j + 1) fun e ↦ w e)
    (hag : ∀ e, e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
      e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1) → min (w e) h = min (a e) h) :
    ∃ g : Fin (I.tower j).card → Label.{u},
      (I.tower j).rows.IsLawfulBelow (univ, j + 1) (fun e ↦ g e) ∧
      (∀ e, e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1) → g e = w e) ∧
      ∀ e ∈ (I.tower j).toCellScheme.below (univ, j + 1), min (g e) h = min (a e) h := by
  classical
  have hwx₀ := (I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase x)).mp hwx
  have hwy₀ := (I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase y)).mp hwy
  have hag₀ (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ j + 1) :
      min (w (I.towerEmbed j d)) h = min (a (I.towerEmbed j d)) h :=
    hag _ ((I.scope_subset_or hx hy hxy d).imp
      (fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, hd⟩)
      fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, hd⟩)
  -- The two-face lift, with the coatoms in the order of the seed.
  obtain ⟨r, hr, hrw, hra⟩ : ∃ r : (I.tower j).toCellScheme.below (univ, j) → Label.{u},
      (I.tower j).rows.IsLawfulBelow (univ, j) r ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ j),
        r ⟨I.towerEmbed j d, I.towerEmbed_mem_below hd⟩ = w (I.towerEmbed j d)) ∧
      ∀ e, min (r e) h = min (a e) h := by
    rcases pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 a ha h hh hs hbot (fun d ↦ w (I.towerEmbed j d)) hwx₀ hwy₀ hag₀
    · exact h2 a ha h hh hs hbot (fun d ↦ w (I.towerEmbed j d)) hwy₀ hwx₀ hag₀
  -- The glued labelling: the two-face lift below `(univ, j)`, `w` elsewhere.
  obtain ⟨g, hgr, hgw⟩ : ∃ g : Fin (I.tower j).card → Label.{u},
      (∀ e (he : e ∈ (I.tower j).toCellScheme.below (univ, j)), g e = r ⟨e, he⟩) ∧
      ∀ e, e ∉ (I.tower j).toCellScheme.below (univ, j) → g e = w e :=
    ⟨fun e ↦ if he : e ∈ (I.tower j).toCellScheme.below (univ, j) then r ⟨e, he⟩ else w e,
      fun e he ↦ dite_eq_left he, fun e he ↦ dite_eq_right he⟩
  have hgb (e : Fin (I.tower j).card)
      (he : e ∈ (I.tower j).toCellScheme.below (univ.erase x, j + 1) ∨
        e ∈ (I.tower j).toCellScheme.below (univ.erase y, j + 1)) : g e = w e := by
    by_cases hej : e ∈ (I.tower j).toCellScheme.below (univ, j)
    · rw [hgr e hej]
      have hsc : (I.tower j).toCellScheme.scope e ≠ univ := fun hu ↦ he.elim
        (fun h' ↦ ne_univ_erase x (univ_subset_iff.mp (hu.ge.trans h'.1)))
        fun h' ↦ ne_univ_erase y (univ_subset_iff.mp (hu.ge.trans h'.1))
      obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed j e hsc
      exact hrw d ((I.grade_towerEmbed j d).symm.trans_le hej.2)
    · exact hgw e hej
  refine ⟨g, Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, j + 1)) (V := (univ, j))
    (W := (univ.erase y, j + 1)) ?_ ?_ ?_ (I.mem_below_cover_tower hx hy hxy), hgb,
    fun e he ↦ ?_⟩
  · convert hwx using 1
    exact funext fun e ↦ hgb e (.inl e.2)
  · convert hr using 1
    exact funext fun e ↦ hgr e e.2
  · convert hwy using 1
    exact funext fun e ↦ hgb e (.inr e.2)
  · rcases I.mem_below_cover_tower hx hy hxy e he with hb | hb | hb
    · rw [hgb e (.inl hb)]
      exact hag e (.inl hb)
    · rw [hgr e hb]
      exact hra _
    · rw [hgb e (.inr hb)]
      exact hag e (.inr hb)

/-- **Extension from the boundary of the two coatoms, at a short positive cap, under `2FL(j)`.**
Along the row of a new cell `u` of graded index `(univ, j + 1)`, at a cap `h` self-visible and
short at `j + 1` with `⊥ < h`, every labelling lawful below `(univ.erase x, j + 1)` and below
`(univ.erase y, j + 1)` that agrees with the row of `u` capped at `h` on the boundary extends,
unchanged there, to a labelling lawful below `(univ, j + 1)` that agrees with the row of `u` capped
at `h` everywhere: restricted to the scheme reached after the grade `j` and to the amalgam, the
boundary labelling is extended through the new cells of the layers `1, …, j` by `2FL(j)` along the
catalogue entry of `u`, glued with its old cells of the grade `j + 1`
(`Seed.exists_isLawfulBelow_of_twoFaceLift`), and extended through the new cells of the layer
`j + 1` at the short cap (`Scheme.exists_extension_fieldLayer`). -/
theorem extendsFromBoundary_tower_of_twoFaceLift {x y : Fin (m + 2)}
    (hx : x ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hy : y ∈ ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {j : ℕ} (h2 : I.TwoFaceLift j) {u : Fin (I.tower (j + 1)).card}
    (hu : (I.tower (j + 1)).toCellScheme.gradedIndex u = (univ, j + 1)) {h : Label.{u}}
    (hh : IsSelfVisible (j + 1) h) (hs : IsShort (j + 1) h) (hbot : ⊥ < h) :
    (I.tower (j + 1)).rows.ExtendsFromBoundary (univ.erase x, j + 1) (univ.erase y, j + 1)
      (univ, j + 1) h ((I.tower (j + 1)).rows.rowBelow u hu) :=
  I.extendsFromBoundary_tower_of_forall (fun h ↦ ne_univ_erase x (univ_subset_iff.mp h.1))
    (fun h ↦ ne_univ_erase y (univ_subset_iff.mp h.1)) le_rfl le_rfl hh hs hbot
    (fun _ ha _ hwU hwV hag ↦ I.exists_isLawfulBelow_of_twoFaceLift hx hy hxy h2 ha hh hs hbot
      hwU hwV hag) hu

/-- **`2FL(j)` is the extension from the boundary used by the step.**  The two-face lift
`2FL(j)` holds if and only if, along the row of every new cell of graded index `(univ, j + 1)`, at
every cap `h` self-visible and short at `j + 1` with `⊥ < h`, every labelling lawful below the two
coatoms at the grade `j + 1` that agrees with the row capped at `h` on their cells extends,
unchanged there, to one lawful below `(univ, j + 1)` that agrees with the row capped at `h`
everywhere.  The right-hand side is the clause of the hypothesis on the rows that
`Seed.towerInvariant_succ` passes to `CellScheme.Rows.cappedLift_of_boundary_short` at the
positive caps.

So `2FL(j)` is exactly that hypothesis of the step, read on the scheme reached after the grade `j`:
it is broader than what the construction of the step meets only in the universal quantifiers over
the boundary labelling, the row and the short cap, which the generic one-grade lift forces.  The
forward direction is `Seed.extendsFromBoundary_tower_of_twoFaceLift`.  Conversely, a catalogue
entry is the row of a new cell (`Scheme.fieldLayer_row_natAdd`); a labelling of the amalgam is
carried to the scheme reached after the grade `j + 1` on the old cells, extended there, and the
extension restricted to the cells below `(univ, j)` through the source prefix.  Nothing is
asserted here about any implication between `2FL(j)` and the invariant at the grade `j + 1`. -/
theorem twoFaceLift_iff_extendsFromBoundary {j : ℕ} :
    I.TwoFaceLift j ↔
      ∀ (u : Fin (I.tower (j + 1)).card)
        (hu : (I.tower (j + 1)).toCellScheme.gradedIndex u = (univ, j + 1)) (h : Label.{u}),
        IsSelfVisible (j + 1) h → IsShort (j + 1) h → ⊥ < h →
        (I.tower (j + 1)).rows.ExtendsFromBoundary (univ.erase (Fin.last (m + 1)), j + 1)
          (univ.erase (Fin.castSucc (Fin.last m)), j + 1) (univ, j + 1) h
          ((I.tower (j + 1)).rows.rowBelow u hu) := by
  classical
  refine ⟨fun h2 u hu h hh hs hbot ↦ I.extendsFromBoundary_tower_of_twoFaceLift
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) last_ne_castSucc h2 hu hh hs
    hbot, fun hext ↦ ?_⟩
  intro a ha h hh hs hbot w hwx hwy hag
  obtain ⟨i, rfl⟩ := Scheme.exists_catalogueEntry_eq (S := I.tower j) (k := j + 1) ha
  have hu : (I.tower (j + 1)).toCellScheme.gradedIndex (Fin.natAdd _ i) = (univ, j + 1) :=
    Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i
  -- `w` carried to the scheme reached after the grade `j + 1` on the old cells, `⊥` elsewhere.
  set W : Fin (I.tower (j + 1)).card → Label.{u} :=
    Function.extend (I.towerEmbed (j + 1)) w (fun _ ↦ ⊥)
  have hWe (d : Fin I.amalgam.card) : W (I.towerEmbed (j + 1) d) = w d :=
    (I.towerEmbed (j + 1)).injective.extend_apply _ _ _
  have hWx : (I.tower (j + 1)).rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), j + 1)
      fun e ↦ W e := by
    rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]; simpa only [hWe] using hwx
  have hWy : (I.tower (j + 1)).rows.IsLawfulBelow
      (univ.erase (Fin.castSucc (Fin.last m)), j + 1) fun e ↦ W e := by
    rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]; simpa only [hWe] using hwy
  -- The row of the new cell `Fin.natAdd _ i` reads the catalogue entry on the old cells.
  have hrow (e : Fin (I.tower j).card)
      (he : Fin.castAdd ((I.tower j).catalogue (j + 1)).card e ∈
        (I.tower (j + 1)).toCellScheme.below (univ, j + 1)) :
      (I.tower (j + 1)).rows.rowBelow (Fin.natAdd _ i) hu ⟨_, he⟩ =
        (I.tower j).catalogueEntry (j + 1) i e :=
    (Scheme.fieldLayer_row_natAdd (hS := I.not_univ_succ_le_tower j) i _).trans
      (Scheme.fieldRow_castAdd _ _)
  obtain ⟨r, hr, hrW, hrS⟩ := hext (Fin.natAdd _ i) hu h hh hs hbot W hWx hWy fun d hd ↦ by
    obtain ⟨dd, hdd⟩ := d
    have hsc : (I.tower (j + 1)).toCellScheme.scope dd ≠ univ := fun he ↦ hd.elim
      (fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (he.ge.trans h'.1)))
      fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (he.ge.trans h'.1))
    obtain ⟨e, rfl⟩ := I.mem_range_towerEmbed (j + 1) dd hsc
    have hge : I.amalgam.toCellScheme.grade e ≤ j + 1 :=
      (I.grade_towerEmbed (j + 1) e).symm.trans_le hdd.2
    rw [hWe, hag e hge]
    exact (congrArg (min · h) (hrow (I.towerEmbed j e) hdd)).symm
  have hmem (e : (I.tower j).toCellScheme.below (univ, j)) :
      Fin.castAdd ((I.tower j).catalogue (j + 1)).card e.1 ∈
        (I.tower (j + 1)).toCellScheme.below (univ, j + 1) :=
    Scheme.castAdd_mem_below (hS := I.not_univ_succ_le_tower j) (e.2.2.trans (Nat.le_succ j))
  refine ⟨fun e ↦ r ⟨_, hmem e⟩, ?_, fun d hd ↦ ?_, fun e ↦ ?_⟩
  · -- Lawfulness below `(univ, j)`, carried back through the source prefix.
    have P := I.isSourcePrefix_tower_succ (j := j) le_rfl
    have hc : (I.tower (j + 1)).rows.comap P.isLowerEmbedding = (I.tower j).rows :=
      I.comap_rows_tower_succ j
    have hrj : (I.tower (j + 1)).rows.IsLawfulBelow (univ, j) fun t ↦
        Rows.extendBot (univ, j + 1) r t :=
      (Rows.isLawfulBelow_extendBot.mpr hr).mono (X := (univ, j)) ⟨subset_rfl, Nat.le_succ j⟩
    have := (P.isLawfulBelow_iff le_rfl).mpr hrj
    rw [hc] at this
    convert this using 1
    funext e
    exact (Rows.extendBot_of_mem r (hmem e)).symm
  · -- An old cell of grade at most `j` lies on one of the two coatoms.
    have hb := (I.scope_subset_or (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) last_ne_castSucc d).imp
      (fun hsc ↦ (I.towerEmbed_mem_below_iff (j := j + 1)
        (X := (univ.erase (Fin.last (m + 1)), j + 1))).mpr ⟨hsc, hd.trans (Nat.le_succ j)⟩)
      fun hsc ↦ (I.towerEmbed_mem_below_iff (j := j + 1)
        (X := (univ.erase (Fin.castSucc (Fin.last m)), j + 1))).mpr
          ⟨hsc, hd.trans (Nat.le_succ j)⟩
    exact (hrW ⟨_, hmem ⟨_, I.towerEmbed_mem_below hd⟩⟩ hb).trans (hWe d)
  · exact (hrS _).trans (congrArg (min · h) (hrow e.1 (hmem e)))

/-- **The step from the grade `j` to `j + 1`, under `2FL(j)`.**  For `j ≤ m`, if the invariant
holds at the grade `j` and the two-face lift `2FL(j)` holds, the invariant holds at the grade
`j + 1`.  The lifts at the grades `j' ≤ j` are carried to the next scheme through the source
prefix.  The lift from a coatom `C = univ.erase x` to `(univ, j + 1)` is
`CellScheme.Rows.cappedLift_of_boundary_short`, with the invariant from `(C, j)` to `(univ, j)` as
the lift at the lower grade (used by the restoration of the lower prescriptions) and one boundary
triple: `U = (C, j + 1)`, `V = (D, j + 1)` for the other coatom `D`, and `O` the common face at the
grade `min (j + 1) m`, the lift from `O` to `V` being a lift of the amalgam.  The extension from
the boundary is the extension at `⊥` through the whole tower (`Seed.extendsFromBoundary_bot_tower`)
at `⊥`, and `Seed.extendsFromBoundary_tower_of_twoFaceLift` at the short positive caps.  The
recursion uses it at the grades `2 ≤ j + 1 ≤ m` (`Seed.towerInvariant_of_twoFaceLift`); the step to
the top grade needs no hypothesis beyond the invariant at `m` (`Seed.towerInvariant_top`). -/
theorem towerInvariant_succ {j : ℕ} (hjm : j ≤ m) (hinv : I.TowerInvariant j)
    (h2 : I.TwoFaceLift j) : I.TowerInvariant (j + 1) := by
  intro x hx j' hj'
  rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
  · exact I.cappedLift_tower_succ (Nat.lt_succ_iff.mp hlt)
      (hinv x hx j' (Nat.lt_succ_iff.mp hlt))
  obtain ⟨y, hy, hxy⟩ := exists_other hx
  -- `I.tower (j + 1)` is the field layer of `I.tower j` (`Seed.tower_succ`, by `rfl`); the generic
  -- one-grade lift is stated for the field layer.
  change ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).rows.CappedLift
    (X := (univ.erase x, j + 1)) (Y := (univ, j + 1)) ⟨erase_subset _ _, le_rfl⟩
  refine Rows.cappedLift_of_boundary_short (C := univ.erase x) (B := univ) (j := j)
    (U := (univ.erase x, j + 1)) (V := (univ.erase y, j + 1))
    (O := (univ.erase x ∩ univ.erase y, min (j + 1) m)) (erase_subset _ _) ?_
    (I.cappedLift_tower_succ le_rfl (hinv x hx j le_rfl)) le_rfl
    ⟨inter_subset_left, min_le_left _ _⟩ ⟨inter_subset_right, min_le_left _ _⟩
    ⟨erase_subset _ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    (fun d hdU hdV ↦ I.mem_below_commonFace_tower hx hy hxy (k := j + 1) (by omega) d hdU hdV)
    (Rows.cappedLift_refl _) (I.cappedLift_commonFace_tower hx hy hxy (by omega))
    (I.extendsFromBoundary_bot_tower (I.scope_subset_or hx hy hxy) (j + 1))
    (I.exists_gradedIndex_eq_univ_tower j) fun u hu ↦
      ⟨I.isConsistent_tower (j + 1) u, fun d ↦ (I.isShort_ne_top_rowBelow_tower hu d).1,
        fun d ↦ (I.isShort_ne_top_rowBelow_tower hu d).2, fun h hh hs hbot ↦
        I.extendsFromBoundary_tower_of_twoFaceLift hx hy hxy h2 hu hh hs hbot⟩
  exact I.exists_gradedIndex_eq_tower (j + 1)
    ⟨I.erase_mem_faces hx, Nat.succ_pos j, by rw [card_erase]; omega⟩ (ne_univ_erase x)

/-- **The step to the top grade `m + 1`**, with no hypothesis beyond the invariant at the grade
`m`.  The lifts at the grades `j' ≤ m` are carried through the source prefix.  The lift from a
coatom `C = univ.erase x` to `(univ, m + 1)` is `CellScheme.Rows.cappedLift_of_boundaries_short`,
with the invariant from `(C, m)` to `(univ, m)` as the lift at the lower grade and two boundary
triples:

* at the cap `⊥`: `U = (C, m + 1)`, `V = (D, m + 1)` for the other coatom `D`, and `O` the common
  face at the grade `m`; the lift from `O` to `V` is a lift of the amalgam, and the extension from
  the boundary is the extension at `⊥` through the whole tower
  (`Seed.extendsFromBoundary_bot_tower`);
* at the positive caps: `U = (C, m + 1)`, `V = (univ, m)`, `O = (C, m)`; the lift from `O` to `V`
  is the invariant, used at every self-visible cap and along every lawful ambient, and the
  extension from the boundary along the row of each new cell of grade `m + 1`, at the short caps,
  is `Seed.extendsFromBoundary_tower_top`, which lifts within the other coatom. -/
theorem towerInvariant_top (hinv : I.TowerInvariant m) : I.TowerInvariant (m + 1) := by
  intro x hx j' hj'
  rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
  · exact I.cappedLift_tower_succ (Nat.lt_succ_iff.mp hlt)
      (hinv x hx j' (Nat.lt_succ_iff.mp hlt))
  obtain ⟨y, hy, hxy⟩ := exists_other hx
  have hlift := I.cappedLift_tower_succ le_rfl (hinv x hx m le_rfl)
  -- `I.tower (m + 1)` is the field layer of `I.tower m` (`Seed.tower_succ`, by `rfl`); the generic
  -- one-grade lift is stated for the field layer.
  change ((I.tower m).fieldLayer (m + 1) (I.not_univ_succ_le_tower m)).rows.CappedLift
    (X := (univ.erase x, m + 1)) (Y := (univ, m + 1)) ⟨erase_subset _ _, le_rfl⟩
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := m)
    (U₀ := (univ.erase x, m + 1)) (V₀ := (univ.erase y, m + 1))
    (O₀ := (univ.erase x ∩ univ.erase y, min (m + 1) m))
    (U := (univ.erase x, m + 1)) (V := (univ, m)) (O := (univ.erase x, m))
    (erase_subset _ _) ?_ hlift le_rfl ⟨inter_subset_left, min_le_left _ _⟩
    ⟨inter_subset_right, min_le_left _ _⟩ ⟨erase_subset _ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    (fun d hdU hdV ↦ I.mem_below_commonFace_tower hx hy hxy (k := m + 1) (by omega) d hdU hdV)
    (Rows.cappedLift_refl _) (I.cappedLift_commonFace_tower hx hy hxy le_rfl)
    (I.extendsFromBoundary_bot_tower (I.scope_subset_or hx hy hxy) (m + 1))
    le_rfl ⟨subset_rfl, Nat.le_succ m⟩ ⟨subset_univ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨subset_rfl, Nat.le_succ m⟩ (fun d hdU hdV ↦ ⟨hdU.1, hdV.2⟩) (Rows.cappedLift_refl _) hlift
    (I.exists_gradedIndex_eq_univ_tower m) fun u hu ↦
      ⟨I.isConsistent_tower (m + 1) u, fun d ↦ (I.isShort_ne_top_rowBelow_tower hu d).1,
        fun d ↦ (I.isShort_ne_top_rowBelow_tower hu d).2, fun h hh hs hbot ↦
        I.extendsFromBoundary_tower_top hx hy hxy le_rfl hu hh hs hbot⟩
  exact I.exists_gradedIndex_eq_tower (m + 1)
    ⟨I.erase_mem_faces hx, Nat.succ_pos m, by rw [card_erase]⟩ (ne_univ_erase x)

/-- **The invariant up to the grade `m + 1`, under `2FL(j)` at the grades `2 ≤ j + 1 ≤ m`.**  The
base is the grade `1` (`Seed.towerInvariant_one`); the steps below the top are
`Seed.towerInvariant_succ`, and the step to the grade `m + 1` is `Seed.towerInvariant_top`.  So
`2FL(j)` is assumed only at the grades `j + 1` with `2 ≤ j + 1 ≤ m`; at the arity `2` that is
`2FL(1)` alone.  The hypothesis is on the seed `I`; at the arity `3` it fails for some legal seeds
(`TwoFaceLiftCounterexample.not_twoFaceLift_two`), for which
`Seed.towerInvariant_of_twoFaceLift_or_deadAt` can serve instead. -/
theorem towerInvariant_of_twoFaceLift (h2 : ∀ j, 1 ≤ j → j < m → I.TwoFaceLift j) :
    ∀ j ≤ m + 1, I.TowerInvariant j
  | 0, _ => I.towerInvariant_zero
  | 1, _ => I.towerInvariant_one
  | j + 2, hj =>
    if hjm : j + 1 < m then
      I.towerInvariant_succ hjm.le (towerInvariant_of_twoFaceLift h2 (j + 1) (by omega))
        (h2 (j + 1) (by omega) hjm)
    else by
      have hinv := towerInvariant_of_twoFaceLift h2 (j + 1) (by omega)
      rw [show j + 1 = m by omega] at hinv
      rw [show j + 2 = m + 1 by omega]
      exact I.towerInvariant_top hinv

/-- **The invariant up to the grade `m + 1` at the arities `m ≤ 1`**, with no hypothesis: the
grades `0` and `1` are the base, and the grade `2` at `m = 1` is the top grade
(`Seed.towerInvariant_top`).  It does not use the two-face lift. -/
theorem towerInvariant_of_le_one (hm : m ≤ 1) : ∀ j ≤ m + 1, I.TowerInvariant j
  | 0, _ => I.towerInvariant_zero
  | 1, _ => I.towerInvariant_one
  | j + 2, hj => by
    have hinv := I.towerInvariant_one
    rw [show 1 = m by omega] at hinv
    rw [show j + 2 = m + 1 by omega]
    exact I.towerInvariant_top hinv

end Seed

/-! ### Literal faces of the tower -/

namespace TowerExamples

section LiteralFaces

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) (hα : Order.IsSuccPrelimit α) {j : ℕ}
  (hj : j ≤ m + 2)

/-- The scheme reached after the grade `j`, with the glued labelling extended through the tower and
reduced to the stage `α`, zero or a limit: a stage type on `m + 2` points. -/
noncomputable def towerType : StageType.{u} α (m + 2) where
  toScheme := I.tower j
  label d := Label.reduce α ((I.exists_isLawful_tower j I.amalgam.isLawful).choose d)
  isWellFormed := I.isWellFormed_tower j hj
  isCoded := I.isCoded_tower j
  isLawful := (I.exists_isLawful_tower j I.amalgam.isLawful).choose_spec.1.reduce hα
  atStage _ := atStage_reduce α _

/-- The stage type of the tower keeps the glued labels on the old cells. -/
theorem towerType_label_embed (d : Fin I.amalgam.card) :
    (towerType I hα hj).label (I.towerEmbed j d) = I.amalgam.label d :=
  (congrArg (Label.reduce α) ((I.exists_isLawful_tower j I.amalgam.isLawful).choose_spec.2 d)).trans
    (I.amalgam.atStage d).reduce_eq

/-- **The faces of the tower along a proper face are those of the amalgam**, labels included. -/
theorem restrictFace_towerType {k : ℕ} (f : Fin k ↪ Fin (m + 2)) (hf : univ.map f ≠ univ) :
    StageType.restrictFace f (towerType I hα hj) = StageType.restrictFace f I.amalgam := by
  refine StageType.restrictFace_eq_of_strictMono (t := towerType I hα hj) (s := I.amalgam) f
    (φ := I.towerEmbed j) (I.towerEmbed j).strictMono (I.isLowerEmbedding_tower j)
    (I.scope_towerEmbed j) (I.comap_rows_tower j)
    ((I.isWellFormed_tower j hj).ground_eq.trans I.amalgam.isWellFormed.ground_eq.symm)
    (I.faces_tower j) (towerType_label_embed I hα hj) fun z hz ↦
      I.mem_range_towerEmbed j z fun he ↦ hf (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ : x ∈ Set.range f := hz (mem_coe.mpr (he.symm ▸ mem_univ x))
  exact mem_map_of_mem _ (mem_univ y)

/-- **The face of the tower along the first coatom is the first coatom type**, literally. -/
theorem restrictFace_left_towerType :
    StageType.restrictFace (Coatom.left m) (towerType I hα hj) = some I.left := by
  refine (restrictFace_towerType I hα hj _ fun he ↦ ?_).trans I.restrictFace_left
  exact Coatom.last_notMem_univ_map_left (he ▸ mem_univ (Fin.last (m + 1)))

/-- **The face of the tower along the second coatom is the second coatom type**, literally. -/
theorem restrictFace_right_towerType :
    StageType.restrictFace (Coatom.right m) (towerType I hα hj) = some I.right := by
  refine (restrictFace_towerType I hα hj _ fun he ↦ ?_).trans I.restrictFace_right
  have h := mem_univ (Fin.castSucc (Fin.last m))
  rw [← he, Coatom.univ_map_right] at h
  exact notMem_erase _ _ h

end LiteralFaces

end TowerExamples

end VaughtConjecture

end

-- VaughtConjecture.Extension.TwoFaceLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Tower

/-!
# The two-face lift at the grade one, and the completion below the full grade at arity at most two

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.6 (the recursion on the grade; here the two-face lift
`2FL(1)` and the completion at the arities `m ≤ 2`); semantic contract, items 2–4.

Let `I` be a seed on `m + 2` points, with coatoms `C = univ.erase (Fin.last (m + 1))` and
`D = univ.erase (Fin.castSucc (Fin.last m))`, and tower `T j` (module
`VaughtConjecture.Extension.Tower`).

**`2FL(1)` holds at every arity** (`Seed.twoFaceLift_one`).  Fix a catalogue entry `a` of the layer
at the grade `2`, a cap `γ` with `⊥ < γ`, self-visible and short at `2` (shortness is not used),
and a labelling `w` of the amalgam lawful below `(C, 2)` and `(D, 2)` that agrees with `a` capped
at `γ` on the old cells of grade at most `2`.  Write `q` for `a` below `(univ, 1)`.  If `q < γ`
everywhere, then `q` itself is the extension.  Otherwise:

1. **The serving cell.**  By availability some new cell `u` of graded index `(univ, 1)` has
   `γ ≤ q u`; we call it a *serving cell*.  Its row `S` below `(univ, 1)` is lawful, never `⊤`, and
   self-visible at `1`, every cell there having grade `1`.  A witness `τ` bounded by the grade `1`
   carries `S` to `q` capped at `γ` (`CellScheme.Rows.exists_isWitness_rowBelow`), at every cell
   below `(univ, 1)`, old and new.
2. **The source cap, without an owner.**  Call a cell `e` below `(univ, 1)` *saturated* when
   `τ (S e) = γ`; the serving cell is saturated.  The source cap `h₁` is the least value of `S` on
   the saturated cells.  An old cell where `w` exceeds `γ` is saturated, so `S` is at least `h₁`
   there: the alignment of the prescription with the source is in the first case of the owner
   alignment (`Label.exists_ownerAlignment`) **automatically, because every value of a row of the
   layer at the grade `1` is self-visible at `1`**.  No owner of the prescription is used.
3. **The two-face aligned encoding.**  The prescription `w`, read on the old cells, is
   aligned-encoded at the source cap `h₁` relative to `S` (`Label.alignedEncode`), lawfully below
   `(C, 1)` and below `(D, 1)` separately (`CellScheme.Rows.IsLawfulBelow.alignedEncode`): the
   encoding is a pointwise formula, lawful wherever its source and prescription are.
4. **The extension through the layer at the grade `1`** along the row of the serving cell
   (`Scheme.extendsFromBoundary_fieldLayer` at the grade `1`, where the canonical code has
   relative room at every positive self-visible cap).
5. **Decoding** by the aligned decoder (`Label.alignedDecode`), a witness bounded by the grade `1`;
   the laws below `(univ, 1)` are carried with `q` as lawful companion
   (`CellScheme.Rows.IsLawfulBelow.map_of_min_eq`).

The result agrees with `w` at the old cells of grade `1`, on both coatoms and above `γ` included,
and with `a` capped at `γ` everywhere.  Only lawfulness of `w` at the grade `1` below each coatom is
used; lawfulness at the grade `2` is used by the step itself, when it glues the extension with the
old cells of the grade `2` over `(C, 2)`, `(univ, 1)` and `(D, 2)`
(`CellScheme.Rows.IsLawfulBelow.glue₃` in `Seed.exists_isLawfulBelow_of_twoFaceLift`).

**The invariant and the completion at the arities `m ≤ 2`.**  At those arities `2FL(1)` is the
only instance the recursion assumes, so the lifting invariant holds up to the grade `m + 1`
(`Seed.towerInvariant_of_le_two`).  From the invariant at the top grade, the scheme `T (m + 1)` is
bountiful (`Seed.isBountiful_tower`: off the full face through the source prefix and the
bountifulness of the amalgam, from each coatom to the full face by the invariant) and legal below
the full grade (`Seed.isLegalBelowFullGrade_tower`), and with the labelling extended through the
tower it is a completion below the full grade (`Seed.completionBelowFullGradeOfTowerInvariant`).
So every seed with `m ≤ 2` has one (`Seed.nonempty_completionBelowFullGrade_of_le_two`), and at
every arity a seed has one when it satisfies `2FL(j)` at the grades `2 ≤ j < m`
(`Seed.nonempty_completionBelowFullGrade_of_twoFaceLift`, a hypothesis on the seed).

**`2FL(j)` for `j ≥ 2` is not a property of every seed.**  The rows of the layer at a grade
`ℓ ≥ 2` read lower-grade values through their orbit codes, which are not self-visible at `ℓ`, and
the alignment of step 2 can then meet a *strip case*: two saturated cells, one on `C` and one on
`D`, with equal entry of the serving row just below the source cap `h₁` (in the strip of finite
parts below the grade) and with prescriptions that differ above `γ`.  In that case the extension
need not exist: `2FL(2)` fails for a legal seed on five points
(`TwoFaceLiftCounterexample.not_twoFaceLift_two`), so `2FL(j)` at the grades `2 ≤ j < m` is false
as a statement about every seed, at every stage
(`TwoFaceLiftCounterexample.not_forall_twoFaceLift`).  This is a non-existence, not a limitation
of an encoding: for that seed, for some catalogue entry `a`, cap `h` and prescription `w`, no
labelling with the properties of `2FL(2)` exists.  The completion below the full grade of that
seed exists nevertheless (`TwoFaceLiftCounterexample.nonempty_completionBelowFullGrade_seed4`),
through the step from deadness of the old cells of the grade `3`: they are *dead*, that is, `⊥` in
every labelling of the amalgam lawful below a coatom (`Seed.DeadAt 2`;
`Seed.towerInvariant_succ_of_dead`, module `VaughtConjecture.Extension.DeadCellStep`).

**The step, stated exactly, and what stays open.**  Neither boundary triple of the library for the
step to a grade `j + 1 ≤ m` serves every seed: the triple through `(D, j + 1)` uses `2FL(j)`, which
fails for a legal seed at `j = 2`; the triple through `(univ, j)` uses a union fill of the other
coatom over the common face, which fails for a legal seed at the grade `2` (module
`VaughtConjecture.Extension.UnionFillCounterexample`).  Each serves some seeds: the first at `j = 1`
(`Seed.twoFaceLift_one`), the second when the old cells of the grade `j + 1` are dead
(`Seed.towerInvariant_succ_of_dead`) and at the top grade (`Seed.towerInvariant_top`).  The case
split `2FL(j) ∨ Seed.DeadAt j` does not cover every legal seed either: both fail at `j = 2` for a
legal seed on five points
(`CaseSplitCounterexample.not_forall_twoFaceLift_or_deadAt`), which nevertheless has a
completion below the full grade.  The hypothesis of the step, stated exactly, is the *existential
two-face lift* `2FL∃(j)` (`Seed.TwoFaceLiftExists`, module
`VaughtConjecture.Extension.TwoFaceLiftExists`): for every catalogue entry `a` at the grade
`j + 1`, every cap `h` self-visible and short at `j + 1` with `⊥ < h`, and every labelling `w_C`
lawful below `(C, j + 1)` that agrees with `a` capped at `h`, the step chooses a labelling `w_D`
lawful below `(D, j + 1)`, equal to `w_C` at the cells of the common face of grade at most `j + 1`
and agreeing with `a` capped at `h`, such that the labelling glued from `w_C` and `w_D` satisfies
the conclusion of `2FL(j)`.  For `j ≤ m` and under the invariant at the grade `j`, the invariant at
`j + 1` holds exactly when `2FL∃(j)` does (`Seed.towerInvariant_succ_iff_twoFaceLiftExists`), and
the invariant at the top grade holds exactly when `2FL∃(j)` holds at the grades `2 ≤ j < m`
(`Seed.towerInvariant_top_iff`): a reformulation of the step through the tower, not a weaker
sufficient hypothesis.  The step uses `CellScheme.Rows.cappedLift_of_boundaries_short` with the
degenerate triple `U = V = O = (C, j + 1)` at the positive caps; the choice of `w_D` is made inside
the hypothesis.  `2FL∃(j)` holds under `2FL(j)` (for `j ≤ m`), under deadness together with the
invariant at `j`, and for the seeds whose two coatom types are the type `T5` of the module
`VaughtConjecture.Extension.CaseSplitCounterexample`, where neither `2FL(2)` nor deadness
holds; for the seed of the failure of `2FL(2)` above it holds by deadness
(`CaseSplitCounterexample.twoFaceLiftExists_two_seed4`).

The step fails for a legal seed.  For the seed `seedL` on five points whose two coatom types differ
and share a face, with a row coupling the cell of the common face to cells of lower grade on one
side only, `2FL∃(2)` fails (`TwoFaceLiftExistsCounterexample.not_twoFaceLiftExists_two_seedL`,
module `VaughtConjecture.Extension.TwoFaceLiftExistsCounterexample`): the strip case occurs together
with that coupling, and no choice of `w_D` gives the extension.  So the tower does not complete
every seed, and `2FL∃(j)` for every seed at the grades `2 ≤ j < m` is false at every stage
(`TwoFaceLiftExistsCounterexample.not_forall_twoFaceLiftExists`).  A redesign of the layers under
which a two-face lift at the grade `2` would hold for every seed is not pursued: the identified
obstruction survives the redesigns examined (of the encoding, of the alignment, of the catalogue at
the grade `2`, of the grid of agreement heights, and of an owner seeing both faces).  The coatom
extension properties `StageType.HasApexCoatomExtensions` and `StageType.HasCoatomExtensions` at the
stages that are zero or a limit quantify over the seeds of every arity
(`StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`); they are compiled in this
repository (theorem named) by another construction (`StageType.hasApexCoatomExtensions`,
`StageType.hasCoatomExtensions`).  `seedL` has a completion below the full grade by other
constructions (`ThinCompletion.nonempty_completionBelowFullGrade_seedL`,
`ProfileTowerExamples.seedL_completion`).

No hypothesis on the stage enters, no union fill (module
`VaughtConjecture.Extension.UnionFillCounterexample`) and no completion is assumed, and neither
`CompletionBelowFullGrade.cappedLift_of_ne_univ` nor `CompletionBelowFullGrade.isSourcePrefix`
is used in building the completion.

## Placement

Checkpoint 2.6 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.Seed

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-! ### The two-face lift at the grade one -/

/-- The rows of the new cells of the layer at the grade `1` are never `⊤`. -/
private theorem rowBelow_ne_top_one {u : Fin (I.tower 1).card}
    (hu : (I.tower 1).toCellScheme.gradedIndex u = (univ, 1))
    (d : (I.tower 1).toCellScheme.below (univ, 1)) :
    (I.tower 1).rows.rowBelow u hu d ≠ ⊤ := by
  obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := I.tower 0) (k := 1)
    (hS := I.not_univ_succ_le_tower 0) hu
  exact (Scheme.isShort_ne_top_row_fieldLayer (hS := I.not_univ_succ_le_tower 0) i _).2

/-- **The two-face lift `2FL(1)` holds at every arity.**  Along every catalogue entry `a` of the
layer at the grade `2`, at every cap `γ` self-visible and short at `2` with `⊥ < γ`, a labelling `w`
of the amalgam lawful below both coatoms at the grade `2` and agreeing with `a` capped at `γ`
extends through the layer at the grade `1`, unchanged at the old cells of grade `1`, to a labelling
lawful below `(univ, 1)` agreeing with `a` capped at `γ`.

The proof (module docstring, steps 1–5): a serving cell `u` of the layer at the grade `1`, where
`a` reaches the cap; a witness `τ` bounded by the grade `1` from the row `S` of `u` to `a` capped at
`γ`; the source cap `h₁`, least value of `S` on the saturated cells, which is automatically aligned
with `w` since every value of `S` is self-visible at `1`; the aligned encoding of `w` relative to
`S` at `h₁`, lawful below each coatom at the grade `1`; its extension through the layer along `S`;
and the aligned decoding.  Shortness of `γ` is not used, only `IsSelfVisible 1 γ` and `⊥ < γ`;
neither is lawfulness of `w` at the grade `2`. -/
theorem twoFaceLift_one : I.TwoFaceLift 1 := by
  classical
  intro a ha γ hγ _hγs hγbot w hwx hwy hag
  have hγ1 : IsSelfVisible 1 γ := hγ.mono (by omega)
  have haL : (I.tower 1).rows.IsLawful a := (Scheme.mem_catalogue.mp ha).1
  set q : (I.tower 1).toCellScheme.below (univ, 1) → Label.{u} := fun e ↦ a e with hq_def
  have hq : (I.tower 1).rows.IsLawfulBelow (univ, 1) q := haL.isLawfulBelow _
  have hwf := (I.isWellFormed_tower 1 (by omega)).isWellFormed
  have hgr1 (e : Fin (I.tower 1).card) (he : e ∈ (I.tower 1).toCellScheme.below (univ, 1)) :
      (I.tower 1).toCellScheme.grade e = 1 := le_antisymm he.2 (hwf.grade_pos e)
  have hag1 (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 1) :
      min (w d) γ = min (a (I.towerEmbed 1 d)) γ := hag d (by omega)
  by_cases hsat : ∃ e : (I.tower 1).toCellScheme.below (univ, 1), γ ≤ q e
  swap
  · -- The ambient stays below the cap: it is its own extension.
    push Not at hsat
    refine ⟨q, hq, fun d hd ↦ ?_, fun e ↦ rfl⟩
    have hlt : a (I.towerEmbed 1 d) < γ := hsat ⟨I.towerEmbed 1 d, I.towerEmbed_mem_below hd⟩
    have h1 := hag1 d hd
    rw [min_eq_left hlt.le] at h1
    have hwd : w d < γ := by
      by_contra hc
      rw [min_eq_right (not_lt.mp hc)] at h1
      exact hlt.ne h1.symm
    rw [min_eq_left hwd.le] at h1
    exact h1.symm
  obtain ⟨d₀, hd₀⟩ := hsat
  -- The serving cell: a new cell of the layer where the ambient reaches the cap.
  obtain ⟨t, ht⟩ : ∃ t, (I.tower 1).toCellScheme.gradedIndex t = (univ, 1) :=
    I.exists_gradedIndex_eq_univ_tower 0
  obtain ⟨u, hu, hle⟩ := (Rows.isLawfulBelow_iff_forall.mp
    (Rows.isLawfulBelow_extendBot.mpr hq)).2.2 d₀.1 t ht.le
    (d₀.2.1.trans (congrArg Prod.fst ht).ge) ((hgr1 _ d₀.2).trans (congrArg Prod.snd ht).symm)
  have hu' : (I.tower 1).toCellScheme.gradedIndex u = (univ, 1) := hu.trans ht
  rw [Rows.extendBot_of_mem q d₀.2, Rows.extendBot_of_mem q hu'.le] at hle
  obtain ⟨τ, hτ, -, hτS⟩ := Rows.exists_isWitness_rowBelow hu' hq hγ1 (hd₀.trans hle)
  set S := (I.tower 1).rows.rowBelow u hu' with hS_def
  have hSlaw : (I.tower 1).rows.IsLawfulBelow (univ, 1) S :=
    Rows.isLawfulBelow_rowBelow hu' (I.isConsistent_tower 1 u)
  have hSvis (e : (I.tower 1).toCellScheme.below (univ, 1)) : IsSelfVisible 1 (S e) := by
    have h' := (Rows.isLawfulBelow_iff_forall.mp (Rows.isLawfulBelow_extendBot.mpr hSlaw)).1
      e.1 e.2
    rwa [hgr1 _ e.2, Rows.extendBot_of_mem S e.2] at h'
  -- The source cap: the least source value over the saturated cells.
  set sat := (Finset.univ : Finset ((I.tower 1).toCellScheme.below (univ, 1))).filter
    (fun e ↦ τ (S e) = γ) with hsat_def
  have hu_mem : (⟨u, hu'.le⟩ : (I.tower 1).toCellScheme.below (univ, 1)) ∈ sat := by
    rw [hsat_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hS_def, hτS]
    exact min_eq_right (hd₀.trans hle)
  obtain ⟨e₀, he₀, hmin⟩ := sat.exists_min_image S ⟨_, hu_mem⟩
  set h₁ := S e₀ with hh₁_def
  have hτh : τ h₁ = γ := (Finset.mem_filter.mp he₀).2
  have hhbot : ⊥ < h₁ := bot_lt_iff_ne_bot.mpr fun hb ↦ by
    rw [hb, hτ.map_bot] at hτh
    exact hγbot.ne hτh
  have hhvis : IsSelfVisible 1 h₁ := hSvis e₀
  obtain ⟨μ, hμ, hhμ⟩ := exists_isSuccPrelimit_lt (I.rowBelow_ne_top_one hu' e₀)
  -- The source and the prescription on all cells.
  set S' : Fin (I.tower 1).card → Label.{u} := Rows.extendBot (univ, 1) S with hS'_def
  set P : Fin (I.tower 1).card → Label.{u} :=
    Function.extend (I.towerEmbed 1) w (fun _ ↦ ⊥) with hP_def
  have hP (d : Fin I.amalgam.card) : P (I.towerEmbed 1 d) = w d :=
    (I.towerEmbed 1).injective.extend_apply _ _ _
  set V : Finset Label.{u} := Finset.univ.image w with hV_def
  set f : Fin (I.tower 1).card → Label.{u} := Label.alignedEncode μ V 1 h₁ γ S' P with hf_def
  -- At an old cell of grade one, the source decodes to the prescription capped at `γ`.
  have hτold (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 1) :
      τ (S' (I.towerEmbed 1 d)) = min (w d) γ := by
    rw [hS'_def, Rows.extendBot_of_mem S (I.towerEmbed_mem_below hd), hS_def, hτS, hag1 d hd]
  -- The cells below either coatom at the grade one are old.
  have hold (e : Fin (I.tower 1).card)
      (he : e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 1) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 1)) :
      ∃ d, ∃ hd : I.amalgam.toCellScheme.grade d ≤ 1, I.towerEmbed 1 d = e := by
    have hsc : (I.tower 1).toCellScheme.scope e ≠ univ := fun hsu ↦ he.elim
      (fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hsu.ge.trans h'.1)))
      fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hsu.ge.trans h'.1))
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsc
    refine ⟨d, ?_, rfl⟩
    have h2 : (I.tower 1).toCellScheme.grade (I.towerEmbed 1 d) ≤ 1 := he.elim (·.2) (·.2)
    rwa [grade_towerEmbed] at h2
  -- The alignment: a prescription above the cap sits on a saturated cell.
  have halign (e : Fin (I.tower 1).card)
      (he : e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 1) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 1))
      (hpe : γ < P e) : h₁ ≤ S' e := by
    obtain ⟨d, hd, rfl⟩ := hold e he
    rw [hP] at hpe
    have hsd : τ (S' (I.towerEmbed 1 d)) = γ := by rw [hτold d hd, min_eq_right hpe.le]
    have hmem := I.towerEmbed_mem_below hd
    rw [hS'_def, Rows.extendBot_of_mem S hmem] at hsd ⊢
    exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsd⟩)
  -- The aligned encoding is lawful below each coatom at the grade one.
  have hS'law : (I.tower 1).rows.IsLawfulBelow (univ, 1) fun e ↦ S' e :=
    Rows.isLawfulBelow_extendBot.mpr hSlaw
  have hfX (x : Fin (m + 2))
      (hwX : I.amalgam.rows.IsLawfulBelow (univ.erase x, 1 + 1) fun d ↦ w d)
      (hcov : ∀ e, e ∈ (I.tower 1).toCellScheme.below (univ.erase x, 1) →
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 1) ∨
          e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 1)) :
      (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ f e := by
    have hsX : (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ S' e :=
      hS'law.mono (X := (univ.erase x, 1)) ⟨subset_univ _, le_rfl⟩
    have hpX : (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ P e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase x)]
      simp only [hP]
      exact hwX.mono (X := (univ.erase x, 1)) ⟨subset_rfl, by omega⟩
    exact Rows.IsLawfulBelow.alignedEncode (V := V) hsX hpX (fun d ↦ d.2.2) hhvis hhbot.ne' hγ1
      hμ hhμ fun e hpe ↦ halign e (hcov e e.2) hpe
  have hfC := hfX (Fin.last (m + 1)) hwx fun e he ↦ .inl he
  have hfD := hfX (Fin.castSucc (Fin.last m)) hwy fun e he ↦ .inr he
  -- The extension through the layer at the grade one along the row of the serving cell.
  have hnot (z : Fin (m + 2)) : ¬ ((univ : Finset (Fin (m + 2))), 1) ≤ (univ.erase z, 1) :=
    fun h ↦ ne_univ_erase z (univ_subset_iff.mp h.1)
  have hcover (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 1) :
      I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase (Fin.last (m + 1)), 1) ∨
        I.amalgam.toCellScheme.gradedIndex d ≤ (univ.erase (Fin.castSucc (Fin.last m)), 1) :=
    (I.scope_subset_or (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) last_ne_castSucc d).imp
      (fun h ↦ ⟨h, hd⟩) fun h ↦ ⟨h, hd⟩
  have hpos (d : Fin I.amalgam.card) : 1 ≤ I.amalgam.toCellScheme.grade d :=
    (I.amalgam.isWellFormed.isWellFormed.gradedIndex_mem d).2.1
  have hext : (I.tower 1).rows.ExtendsFromBoundary (univ.erase (Fin.last (m + 1)), 1)
      (univ.erase (Fin.castSucc (Fin.last m)), 1) (univ, 1) h₁ S :=
    Scheme.extendsFromBoundary_fieldLayer (S := I.tower 0) (k := 1)
      (hS := I.not_univ_succ_le_tower 0) (fun d hd ↦ le_antisymm hd (hpos d)) (hnot _) (hnot _)
      hcover hu' hhvis hhbot
  obtain ⟨r', hr', hr'f, hr'S⟩ := hext f hfC hfD fun d hd ↦ by
    rw [hf_def, min_alignedEncode hhμ (halign d.1 hd), hS'_def, Rows.extendBot_of_mem S d.2]
  -- Decoding.
  set ρ := alignedDecode μ V 1 τ γ with hρ_def
  have hρ : IsWitness (stepSuppressor.{u} 1) ρ := isWitness_alignedDecode hμ hτ hγ1
  have hamb (d : (I.tower 1).toCellScheme.below (univ, 1)) : min (ρ (r' d)) γ = min (q d) γ := by
    rw [hρ_def, min_alignedDecode_eq hτ.monotone le_rfl hτh.ge hhμ (hr'S d), hS_def, hτS d,
      min_assoc, min_self]
  refine ⟨ρ ∘ r', hr'.map_of_min_eq hq (fun d ↦ d.2.2) hρ hγbot.ne' hamb, fun d hd ↦ ?_, hamb⟩
  have hb : I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 1) ∨
      I.towerEmbed 1 d ∈ (I.tower 1).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last m)), 1) :=
    (I.scope_subset_or (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) last_ne_castSucc d).imp
      (fun h ↦ I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
      fun h ↦ I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩
  rw [Function.comp_apply, hr'f _ hb, hf_def, hρ_def]
  rw [alignedDecode_alignedEncode hτ.monotone hhμ hτh.ge ?_ ?_, hP]
  · rw [hτold d hd, hP, min_assoc, min_self]
  · intro _
    rw [hP]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ d)

/-- **The two-face lift at the grades below `m`, from the grade `2` on**: together with `2FL(1)`,
`2FL(j)` at the grades `2 ≤ j < m` is the hypothesis of `Seed.towerInvariant_of_twoFaceLift`. -/
theorem forall_twoFaceLift_of_two_le (h2 : ∀ j, 2 ≤ j → j < m → I.TwoFaceLift j) :
    ∀ j, 1 ≤ j → j < m → I.TwoFaceLift j := fun j hj hjm ↦
  if hj1 : j = 1 then hj1 ▸ I.twoFaceLift_one else h2 j (by omega) hjm

/-- **The invariant up to the grade `m + 1` at the arities `m ≤ 2`**, with no hypothesis: the
recursion `Seed.towerInvariant_of_twoFaceLift` assumes `2FL(j)` at the grades `1 ≤ j < m`, which
at `m ≤ 2` is at most `2FL(1)` (`Seed.twoFaceLift_one`). -/
theorem towerInvariant_of_le_two (hm : m ≤ 2) : ∀ j ≤ m + 1, I.TowerInvariant j :=
  I.towerInvariant_of_twoFaceLift
    (I.forall_twoFaceLift_of_two_le fun j hj hjm ↦ absurd hjm (by omega))

/-! ### The completion below the full grade from the invariant at the top grade -/

/-- **A cell at `(univ, j)` survives in every later scheme of the tower**: the cell of the layer
at the grade `j`, carried along `Fin.castAdd`. -/
theorem exists_gradedIndex_eq_univ_tower_of_le {j : ℕ} (hj : 1 ≤ j) :
    ∀ k, j ≤ k → ∃ t, (I.tower k).toCellScheme.gradedIndex t = (univ, j)
  | k, hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact I.exists_gradedIndex_eq_univ_tower i
    | succ k _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨Fin.castAdd ((I.tower k).catalogue (k + 1)).card t,
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ t).trans ht⟩

/-- **The graded faces of the tower are those of the amalgam**, its faces being those of the
amalgam (`Seed.faces_tower`). -/
theorem gradedFaces_tower (j : ℕ) :
    (I.tower j).toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
  ext X
  simp only [CellScheme.mem_gradedFaces, I.faces_tower j]

/-- **Bountifulness of the tower at the top grade, from the invariant**
(`CellScheme.Rows.isBountiful_of_coatoms`): a lift between graded faces not reaching the full face
is a lift of the amalgam, through the source prefix (`Seed.cappedLift_tower_iff`) and the
bountifulness of the amalgam; the lifts from each coatom to the full face are the invariant. -/
theorem isBountiful_tower (hinv : I.TowerInvariant (m + 1)) :
    (I.tower (m + 1)).rows.IsBountiful := by
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]; rfl
  refine Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last (m + 1))
    (b := Fin.castSucc (Fin.last m)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (I.faces_tower (m + 1) ▸ hB) hne)
    (I.faces_tower (m + 1) ▸ I.erase_last_mem_faces)
    (I.faces_tower (m + 1) ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ (I.cappedLift_tower_iff h hYne).mpr
      (I.isBountiful (I.gradedFaces_tower (m + 1) ▸ hX) (I.gradedFaces_tower (m + 1) ▸ hY) h))
    (fun j hj ↦ hinv _ (by simp) j (by rw [hcard] at hj; exact hj))
    fun j hj ↦ hinv _ (by simp) j (by rw [hcard] at hj; exact hj)

/-- **Legality of the tower below the full grade, from the invariant at the top grade**: the
structural laws of the tower, bountifulness (`Seed.isBountiful_tower`), and completeness: a graded
face of proper scope carries an old cell, and `(univ, j)` for `1 ≤ j ≤ m + 1` the cell of the
layer at the grade `j`. -/
theorem isLegalBelowFullGrade_tower (hinv : I.TowerInvariant (m + 1)) :
    (I.tower (m + 1)).IsLegalBelowFullGrade where
  isWellFormed := I.isWellFormed_tower (m + 1) (by omega)
  isCoded := I.isCoded_tower (m + 1)
  isConsistent := I.isConsistent_tower (m + 1)
  isBountiful := I.isBountiful_tower hinv
  grade_lt d := I.grade_tower_lt le_rfl d
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨B, j⟩ := X
    by_cases hB : B = univ
    · subst hB
      exact I.exists_gradedIndex_eq_univ_tower_of_le hX.2.1 (m + 1) (by simp only at hX2; omega)
    · exact I.exists_gradedIndex_eq_tower (m + 1) (I.gradedFaces_tower (m + 1) ▸ hX) hB

/-- **The completion below the full grade, from the invariant at the top grade**: the scheme
`T (m + 1)` of the tower, with the old cells along `Seed.towerEmbed`, legal below the full grade
(`Seed.isLegalBelowFullGrade_tower`), and the glued labelling extended through the tower, every
old label kept literally (`Seed.exists_isLawful_tower`). -/
noncomputable def completionBelowFullGradeOfTowerInvariant (hinv : I.TowerInvariant (m + 1)) :
    CompletionBelowFullGrade I where
  scheme := I.tower (m + 1)
  embed := I.towerEmbed (m + 1)
  isLowerEmbedding := I.isLowerEmbedding_tower (m + 1)
  scope_embed := I.scope_towerEmbed (m + 1)
  comap_rows := I.comap_rows_tower (m + 1)
  mem_range_embed := I.mem_range_towerEmbed (m + 1)
  faces_eq := I.faces_tower (m + 1)
  isLegalBelowFullGrade := I.isLegalBelowFullGrade_tower hinv
  label := (I.exists_isLawful_tower (m + 1) I.amalgam.isLawful).choose
  isLawful := (I.exists_isLawful_tower (m + 1) I.amalgam.isLawful).choose_spec.1
  label_embed := (I.exists_isLawful_tower (m + 1) I.amalgam.isLawful).choose_spec.2

/-- **The completion below the full grade of a seed satisfying `2FL(j)` at the grades
`2 ≤ j < m`**, at every arity: `2FL(1)` holds (`Seed.twoFaceLift_one`), so the invariant holds up
to the top grade.  The hypothesis is on the seed `I`: it holds for every seed with `m ≤ 2`, and its
universal form over all seeds is refuted (`TwoFaceLiftCounterexample.not_forall_twoFaceLift`).  A
seed may instead have dead old cells at some of those grades
(`Seed.nonempty_completionBelowFullGrade_of_twoFaceLift_or_deadAt`). -/
theorem nonempty_completionBelowFullGrade_of_twoFaceLift
    (h2 : ∀ j, 2 ≤ j → j < m → I.TwoFaceLift j) : Nonempty (CompletionBelowFullGrade I) :=
  ⟨I.completionBelowFullGradeOfTowerInvariant
    (I.towerInvariant_of_twoFaceLift (I.forall_twoFaceLift_of_two_le h2) (m + 1) le_rfl)⟩

/-- **Every seed with `m ≤ 2` has a completion below the full grade**, through the tower, with no
hypothesis: no grade `2 ≤ j < m` exists. -/
theorem nonempty_completionBelowFullGrade_of_le_two (hm : m ≤ 2) :
    Nonempty (CompletionBelowFullGrade I) :=
  I.nonempty_completionBelowFullGrade_of_twoFaceLift fun j hj hjm ↦ absurd hjm (by omega)

end VaughtConjecture.Seed

end

-- VaughtConjecture.Extension.BotKeeping
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TwoFaceLift
-- import VaughtConjecture.Extension.CodedSection

/-!
# Bot-keeping labellings and completions

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade).

A labelling `r` of a scheme is **bot-keeping** (`Scheme.BotKeeping`) when every cell of full scope
not labelled `⊥` reads every cell of proper scope labelled `⊥` as `⊥`.  A completion below the full
grade is bot-keeping (`CompletionBelowFullGrade.BotKeeping`) when its labelling is.  Compiled in
this repository (theorem named):

* **The extension at `⊥` through a field layer keeps the bottoms**
  (`Scheme.exists_isLawful_fieldLayer_bot`, with `Label.eq_bot_of_agreementHeight_ne_bot`): the
  new cell of an entry reads the agreement height of that entry with the orbit code of the input,
  `⊥` when the two differ in their bottoms.
* **Field layers keep bot-keeping** (`Scheme.exists_botKeeping_fieldLayer`), with the rows of the
  old cells (`Scheme.rowAt_appendFullCells_castAdd`, `Scheme.rowAt_appendFullCell_castSucc`, in
  `VaughtConjecture.Extension.FieldLayer`).
  Stage reduction keeps exactly the bottoms (`Label.reduce_eq_bot_iff`).
* **The tower** (`Seed.exists_botKeeping_tower`) and its completion under the lifting invariant
  (`Seed.exists_botKeeping_of_towerInvariant`), at the arities `m ≤ 2` with no hypothesis
  (`Seed.exists_botKeeping_of_le_two`); `Seed.exists_completion_rowAt_eq_bot`.
* **The apex keeps it** (`CompletionBelowFullGrade.BotKeeping.rowAt_completion_eq_bot`): the apex
  reads a cell as `⊥` exactly where its label is `⊥` (`StageType.rowAt_addApex_last_eq_bot_iff`, in
  `VaughtConjecture.Extension.Apex`).
* **A completion whose scheme is a field layer at the top grade**
  (`CompletionBelowFullGrade.exists_botKeeping_of_eq_fieldLayer`): bot-keeping after relabelling,
  from a bot-keeping lawful section below literal on the amalgam.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### The extension at `⊥` through a field layer keeps the bottoms -/

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {k : ℕ}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **The extension at `⊥` through a field layer keeps the bottoms.**  Every lawful section `p` of
`S` extends to a lawful section `r` of the field layer at `k`, equal to `p` on the old cells, such
that the new cell of every catalogue entry not `⊥` at some cell of grade at most `k` where `p` is
`⊥` is labelled `⊥` by `r`. -/
theorem exists_isLawful_fieldLayer_bot {p : Fin S.card → Label.{u}} (hp : S.rows.IsLawful p) :
    ∃ r, (S.fieldLayer k hS).rows.IsLawful r ∧ (∀ d, r (Fin.castAdd _ d) = p d) ∧
      ∀ i, r (Fin.natAdd _ i) ≠ ⊥ → ∀ d, S.toCellScheme.grade d ≤ k → p d = ⊥ →
        S.catalogueEntry k i d = ⊥ := by
  set t := S.toCellScheme.splice k (fun _ ↦ ⊥) p
  have hpb := hp.isLawfulBelow (univ, k)
  have hb := orbitCode_splice_bot_mem_catalogue hpb
  set r₀ : (S.fieldLayer k hS).toCellScheme.below (univ, k) → Label.{u} :=
    fun x ↦ orbitDecoder k t (gridPoint k 0) (S.fieldRow k (orbitCode k t) x) with hr₀_def
  have hr₀ : (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) r₀ :=
    ((isLawful_fieldRow (hS := hS) hb).isLawfulBelow _).map_of_apply_eq_bot (fun x ↦ x.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint k 0) (gridPoint_ne_bot k 0))
      fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot k 0)
  have hr₀p (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ k) :
      r₀ ⟨Fin.castAdd _ d, castAdd_mem_below hd⟩ = p d := by
    change orbitDecoder k t (gridPoint k 0) (S.fieldRow k (orbitCode k t) (Fin.castAdd _ d)) = p d
    rw [fieldRow_castAdd, orbitDecoder_orbitCode (fun e ↦ min_orbitCode_gridPoint_zero e)]
    exact CellScheme.splice_of_le hd
  obtain ⟨i₀, -⟩ := exists_catalogueEntry_eq hb
  set r : Fin (S.card + (S.catalogue k).card) → Label.{u} :=
    Fin.append p fun i ↦ r₀ ⟨Fin.natAdd _ i, natAdd_mem_below i⟩ with hr_def
  have hrr₀ (x : (S.fieldLayer k hS).toCellScheme.below (univ, k)) : r x.1 = r₀ x := by
    obtain ⟨x, hx⟩ := x
    induction x using Fin.addCases with
    | left d =>
      rw [hr_def, Fin.append_left]
      exact (hr₀p d (by simpa using hx.2)).symm
    | right i => rw [hr_def, Fin.append_right]
  have hrb : (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) fun x ↦ r x := by
    convert hr₀ using 1
    exact funext hrr₀
  obtain ⟨hvis, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hrb
  refine ⟨r, isLawful_appendFullCells ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun s hs ↦ ?_,
    fun d ↦ Fin.append_left _ _ d, fun i hi d hd hpd ↦ ?_⟩
  · convert hp using 1
    exact funext fun d ↦ Fin.append_left _ _ d
  · have hg : (S.fieldLayer k hS).toCellScheme.grade (Fin.natAdd S.card i) = k :=
      appendFullCellsScheme_grade_natAdd S k _ i
    have h := hvis _ (natAdd_mem_below i)
    rwa [hg] at h
  · have h := hloc _ (natAdd_mem_below i)
    rwa [appendFullCells_row_natAdd_eq] at h
  · have hsc : (S.fieldLayer k hS).toCellScheme.scope (Fin.natAdd S.card i₀) = univ :=
      appendFullCellsScheme_scope_natAdd S k _ i₀
    obtain ⟨u, hu, hle⟩ := havail s _ (natAdd_mem_below i₀) (hsc ▸ subset_univ _)
      (hs.trans (appendFullCellsScheme_grade_natAdd S k _ i₀).symm)
    obtain ⟨i, rfl⟩ := exists_natAdd_eq (hS := hS)
      (hu.trans (appendFullCellsScheme_gradedIndex_natAdd S k _ i₀))
    exact ⟨i, hle⟩
  · have hi' : r₀ ⟨Fin.natAdd _ i, natAdd_mem_below i⟩ ≠ ⊥ := by
      rwa [hr_def, Fin.append_right] at hi
    change orbitDecoder k t (gridPoint k 0) (S.fieldRow k (orbitCode k t) (Fin.natAdd _ i)) ≠ ⊥
      at hi'
    rw [fieldRow_natAdd] at hi'
    have hah : agreementHeight (S.fieldGrid k) (orbitCode k t) (S.catalogueEntry k i) ≠ ⊥ :=
      fun h ↦ hi' (by rw [h]; exact orbitDecoder_bot)
    refine eq_bot_of_agreementHeight_ne_bot (bot_mem_grid _ _) hah ?_
    rw [orbitCode_eq_bot_iff]
    change S.toCellScheme.splice k (fun _ ↦ ⊥) p d = ⊥
    rw [CellScheme.splice_of_le hd]
    exact hpd

end Scheme

/-! ### A completion whose cells of full scope at the top grade keep the bottoms -/

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- **A completion whose cells of full scope at the top grade keep the bottoms.**  Under the
lifting invariant at the top grade, some completion below the full grade of `I` (the tower of field
layers, labelled through its top layer by `Scheme.exists_isLawful_fieldLayer_bot`) has, after
adding the apex, the following property: every cell of full scope and grade at least `m + 1` that
is the apex or is not labelled `⊥` reads every cell of proper scope labelled `⊥` as `⊥`. -/
theorem exists_completion_rowAt_eq_bot (hinv : I.TowerInvariant (m + 1))
    (hα : Order.IsSuccPrelimit α) :
    ∃ F : CompletionBelowFullGrade I, ∀ u y : Fin (F.completion hα).card,
      (F.completion hα).toCellScheme.scope u = univ →
      m + 1 ≤ (F.completion hα).toCellScheme.grade u →
      ((F.completion hα).toCellScheme.grade u = m + 2 ∨ (F.completion hα).label u ≠ ⊥) →
      (F.completion hα).toCellScheme.scope y ≠ univ → (F.completion hα).label y = ⊥ →
        (F.completion hα).rowAt u y = ⊥ := by
  set F₀ := I.completionBelowFullGradeOfTowerInvariant hinv
  obtain ⟨p, hp, hpe⟩ := I.exists_isLawful_tower m I.amalgam.isLawful
  obtain ⟨L, hL, hLe, hLbot⟩ := Scheme.exists_isLawful_fieldLayer_bot
    (S := I.tower m) (k := m + 1) (hS := I.not_univ_succ_le_tower m) hp
  let F : CompletionBelowFullGrade I :=
    { F₀ with label := L, isLawful := hL, label_embed := fun d ↦ (hLe _).trans (hpe d) }
  refine ⟨F, fun u y hsu hgu hu hys hyb ↦ ?_⟩
  -- the cell `y` is an old cell of the truncation
  have hyl : y ≠ Fin.last _ := fun h ↦ hys (by
    rw [h]
    exact StageType.addApex_scope_last (t := F.truncate hα) F.isLegalBelowFullGrade
      (Nat.succ_pos _))
  obtain ⟨y', rfl⟩ : ∃ y' : Fin (F.truncate hα).card, y = y'.castSucc :=
    ⟨y.castPred hyl, (Fin.castSucc_castPred _ _).symm⟩
  change Fin ((F.truncate hα).card + 1) at u
  induction u using Fin.lastCases with
  | last =>
    exact (StageType.rowAt_addApex_last_eq_bot_iff F.isLegalBelowFullGrade (Nat.succ_pos _)
      _).mpr hyb
  | cast d =>
  refine (Scheme.rowAt_appendFullCell_castSucc (h := F.isLegalBelowFullGrade.not_le) d y').trans ?_
  have hsd : F.scheme.toCellScheme.scope d = univ :=
    (Scheme.appendFullCellScheme_scope_castSucc _ _ d).symm.trans hsu
  have hgd : m + 1 ≤ F.scheme.toCellScheme.grade d :=
    hgu.trans_eq (Scheme.appendFullCellScheme_grade_castSucc _ _ d)
  have hlab (x : Fin (F.truncate hα).card) :
      (F.completion hα).label x.castSucc = Label.reduce α (L x) :=
    StageType.addApex_label_castSucc (t := F.truncate hα) F.isLegalBelowFullGrade _ x
  have hLd : L d ≠ ⊥ := by
    rcases hu with h4 | hne
    · have h4' : F.scheme.toCellScheme.grade d = m + 2 :=
        (Scheme.appendFullCellScheme_grade_castSucc _ _ d).symm.trans h4
      exact absurd h4' (F.isLegalBelowFullGrade.grade_lt d).ne
    · exact fun hL0 ↦ hne ((hlab d).trans ((Label.reduce_eq_bot_iff (α := α)).mpr hL0))
  have hy'b : L y' = ⊥ := (Label.reduce_eq_bot_iff (α := α)).mp ((hlab y').symm.trans hyb)
  have hy's : F.scheme.toCellScheme.scope y' ≠ univ := fun h ↦
    hys ((Scheme.appendFullCellScheme_scope_castSucc _ _ y').trans h)
  have hgy' : F.scheme.toCellScheme.grade y' < m + 2 := F.isLegalBelowFullGrade.grade_lt y'
  change Fin ((I.tower m).card + ((I.tower m).catalogue (m + 1)).card) at d y'
  induction d using Fin.addCases with
  | left e =>
    exfalso
    have hge : m + 1 ≤ (I.tower m).toCellScheme.grade e :=
      hgd.trans_eq (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e)
    rcases I.tower_grade_le_or m e with he | he
    · omega
    · exact he ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ e).symm.trans hsd)
  | right i =>
  induction y' using Fin.addCases with
  | right i' => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i') hy's
  | left y₂ =>
  have hy₂ : p y₂ = ⊥ := (hLe y₂).symm.trans hy'b
  have hg₂ : (I.tower m).toCellScheme.grade y₂ ≤ m + 1 := by
    have h : (I.tower m).toCellScheme.grade y₂ < m + 2 :=
      (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ y₂).symm.trans_lt hgy'
    omega
  have hentry := hLbot i hLd y₂ hg₂ hy₂
  change ((I.tower m).fieldLayer (m + 1) (I.not_univ_succ_le_tower m)).rowAt (Fin.natAdd _ i)
    (Fin.castAdd _ y₂) = ⊥
  by_cases hm : (Fin.castAdd _ y₂ : Fin ((I.tower m).card + ((I.tower m).catalogue (m + 1)).card))
      ∈ ((I.tower m).fieldLayer (m + 1) (I.not_univ_succ_le_tower m)).toCellScheme.below
        (((I.tower m).fieldLayer (m + 1) (I.not_univ_succ_le_tower m)).toCellScheme.gradedIndex
          (Fin.natAdd _ i))
  · rw [Scheme.rowAt_of_mem hm, Scheme.fieldLayer_row_natAdd, Scheme.fieldRow_castAdd]
    exact hentry
  · exact Scheme.rowAt_of_notMem hm

end Seed

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n}

/-- A labelling is **bot-keeping**: every cell of full scope not labelled `⊥` reads every cell of
proper scope labelled `⊥` as `⊥`. -/
def BotKeeping (S : Scheme.{u} n) (r : Fin S.card → Label.{u}) : Prop :=
  ∀ u y, S.toCellScheme.scope u = univ → r u ≠ ⊥ → S.toCellScheme.scope y ≠ univ → r y = ⊥ →
    S.rowAt u y = ⊥

variable {k : ℕ} {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **Field layers keep bot-keeping.**  A bot-keeping lawful section of `S` extends, literally on
the old cells, to a bot-keeping lawful section of the field layer at `k`. -/
theorem exists_botKeeping_fieldLayer {p : Fin S.card → Label.{u}} (hp : S.rows.IsLawful p)
    (hb : S.BotKeeping p) :
    ∃ r, (S.fieldLayer k hS).rows.IsLawful r ∧ (∀ d, r (Fin.castAdd _ d) = p d) ∧
      (S.fieldLayer k hS).BotKeeping r := by
  obtain ⟨r, hr, hrp, hrb⟩ := exists_isLawful_fieldLayer_bot (hS := hS) hp
  refine ⟨r, hr, hrp, fun u y hsu hu hsy hy ↦ ?_⟩
  change Fin (S.card + (S.catalogue k).card) at u y
  -- the cell `y` is old
  induction y using Fin.addCases with
  | right i' => exact absurd (appendFullCellsScheme_scope_natAdd S k _ i') hsy
  | left y' =>
  rw [hrp] at hy
  induction u using Fin.addCases with
  | left u' =>
    rw [hrp] at hu
    refine (rowAt_appendFullCells_castAdd u' y').trans (hb u' y' ?_ hu ?_ hy)
    · exact (appendFullCellsScheme_scope_castAdd S k _ u').symm.trans hsu
    · exact fun h ↦ hsy ((appendFullCellsScheme_scope_castAdd S k _ y').trans h)
  | right i =>
    by_cases hm : (Fin.castAdd _ y' : Fin (S.card + (S.catalogue k).card)) ∈
        (S.fieldLayer k hS).toCellScheme.below
          ((S.fieldLayer k hS).toCellScheme.gradedIndex (Fin.natAdd _ i))
    · rw [rowAt_of_mem hm, fieldLayer_row_natAdd, fieldRow_castAdd]
      refine hrb i hu y' ?_ hy
      have h := hm
      rw [CellScheme.mem_below] at h
      have hg : (S.fieldLayer k hS).toCellScheme.grade (Fin.castAdd _ y') ≤ k :=
        (Prod.le_def.mp (h.trans_eq (appendFullCellsScheme_gradedIndex_natAdd S k _ i))).2
      exact (appendFullCellsScheme_grade_castAdd S k _ y').symm.trans_le hg
    · exact rowAt_of_notMem hm

end Scheme

/-! ### The tower and its completion -/

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- **Every scheme of the tower has a bot-keeping lawful section literal on the amalgam.** -/
theorem exists_botKeeping_tower : (j : ℕ) →
    ∃ r, (I.tower j).rows.IsLawful r ∧ (∀ d, r (I.towerEmbed j d) = I.amalgam.label d) ∧
      (I.tower j).BotKeeping r
  | 0 => ⟨I.amalgam.label, I.amalgam.isLawful, fun _ ↦ rfl, fun u _ hsu ↦
      absurd hsu (I.scope_ne_univ u)⟩
  | j + 1 => by
    obtain ⟨r, hr, hre, hrb⟩ := exists_botKeeping_tower j
    obtain ⟨r', hr', hr'r, hr'b⟩ := Scheme.exists_botKeeping_fieldLayer
      (S := I.tower j) (k := j + 1) (hS := I.not_univ_succ_le_tower j) hr hrb
    exact ⟨r', hr', fun d ↦ (hr'r _).trans (hre d), hr'b⟩

end Seed

namespace CompletionBelowFullGrade

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- A completion below the full grade is **bot-keeping** when its labelling is. -/
def BotKeeping (F : CompletionBelowFullGrade I) : Prop := F.scheme.BotKeeping F.label

/-- **The apex keeps it**: in the completion of a bot-keeping completion, every cell of full scope
that is the apex or not labelled `⊥` reads every cell of proper scope labelled `⊥` as `⊥`. -/
theorem BotKeeping.rowAt_completion_eq_bot {F : CompletionBelowFullGrade I} (hF : F.BotKeeping)
    (hα : Order.IsSuccPrelimit α) (u y : Fin (F.completion hα).card)
    (hsu : (F.completion hα).toCellScheme.scope u = univ)
    (hu : (F.completion hα).toCellScheme.grade u = m + 2 ∨ (F.completion hα).label u ≠ ⊥)
    (hys : (F.completion hα).toCellScheme.scope y ≠ univ)
    (hyb : (F.completion hα).label y = ⊥) : (F.completion hα).rowAt u y = ⊥ := by
  have hyl : y ≠ Fin.last _ := fun h ↦ hys (by
    rw [h]
    exact StageType.addApex_scope_last (t := F.truncate hα) F.isLegalBelowFullGrade
      (Nat.succ_pos _))
  obtain ⟨y', rfl⟩ : ∃ y' : Fin (F.truncate hα).card, y = y'.castSucc :=
    ⟨y.castPred hyl, (Fin.castSucc_castPred _ _).symm⟩
  change Fin ((F.truncate hα).card + 1) at u
  induction u using Fin.lastCases with
  | last =>
    exact (StageType.rowAt_addApex_last_eq_bot_iff F.isLegalBelowFullGrade (Nat.succ_pos _)
      _).mpr hyb
  | cast d =>
  refine (Scheme.rowAt_appendFullCell_castSucc (h := F.isLegalBelowFullGrade.not_le) d
    y').trans ?_
  have hlab (x : Fin (F.truncate hα).card) :
      (F.completion hα).label x.castSucc = Label.reduce α (F.label x) :=
    StageType.addApex_label_castSucc (t := F.truncate hα) F.isLegalBelowFullGrade _ x
  refine hF d y' ((Scheme.appendFullCellScheme_scope_castSucc _ _ d).symm.trans hsu) ?_
    (fun h ↦ hys ((Scheme.appendFullCellScheme_scope_castSucc _ _ y').trans h))
    ((Label.reduce_eq_bot_iff (α := α)).mp ((hlab y').symm.trans hyb))
  rcases hu with h4 | hne
  · have h4' : F.scheme.toCellScheme.grade d = m + 2 :=
      (Scheme.appendFullCellScheme_grade_castSucc _ _ d).symm.trans h4
    exact absurd h4' (F.isLegalBelowFullGrade.grade_lt d).ne
  · exact fun hL0 ↦ hne ((hlab d).trans ((Label.reduce_eq_bot_iff (α := α)).mpr hL0))

end CompletionBelowFullGrade

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- **A bot-keeping completion under the lifting invariant at the top grade**: the tower completion
relabelled by a bot-keeping section of the tower (`Seed.exists_botKeeping_tower`). -/
theorem exists_botKeeping_of_towerInvariant (hinv : I.TowerInvariant (m + 1)) :
    ∃ F : CompletionBelowFullGrade I, F.BotKeeping := by
  obtain ⟨L, hL, hLe, hLb⟩ := I.exists_botKeeping_tower (m + 1)
  exact ⟨{ I.completionBelowFullGradeOfTowerInvariant hinv with
    label := L, isLawful := hL, label_embed := hLe }, hLb⟩

/-- **A bot-keeping completion at the arities `m ≤ 2`**, with no hypothesis. -/
theorem exists_botKeeping_of_le_two (hm : m ≤ 2) :
    ∃ F : CompletionBelowFullGrade I, F.BotKeeping :=
  I.exists_botKeeping_of_towerInvariant (I.towerInvariant_of_le_two hm (m + 1) le_rfl)

end Seed

namespace CompletionBelowFullGrade

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **A completion whose scheme is a field layer at the top grade is bot-keeping after
relabelling**, as soon as the scheme below has a bot-keeping lawful section literal on the
amalgam: the section extends through the layer (`Scheme.exists_botKeeping_fieldLayer`), and the
old cells, of proper scope, lie below the layer. -/
theorem exists_botKeeping_of_eq_fieldLayer (F₀ : CompletionBelowFullGrade I)
    {S : Scheme.{u} (m + 2)}
    {hS : ∀ d, ¬ ((univ : Finset (Fin (m + 2))), m + 1) ≤ S.toCellScheme.gradedIndex d}
    (hsch : F₀.scheme = S.fieldLayer (m + 1) hS) {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawful p) (hpb : S.BotKeeping p)
    (hpe : ∀ d (x : Fin S.card), (F₀.embed d : ℕ) = x → p x = I.amalgam.label d) :
    ∃ F : CompletionBelowFullGrade I, F.BotKeeping := by
  obtain ⟨r, hr, hrp, hrb⟩ := Scheme.exists_botKeeping_fieldLayer (hS := hS) hp hpb
  obtain ⟨scheme, embed, hle, hsc, hrows, hrange, hfaces, hlegal, label, hlaw, hlab⟩ := F₀
  change scheme = _ at hsch
  subst hsch
  refine ⟨⟨_, embed, hle, hsc, hrows, hrange, hfaces, hlegal, r, hr, fun d ↦ ?_⟩, hrb⟩
  have hne : I.amalgam.toCellScheme.scope d ≠ univ := I.scope_ne_univ d
  by_cases hlt : (embed d : ℕ) < S.card
  · have he : embed d = Fin.castAdd _ ⟨embed d, hlt⟩ := Fin.ext rfl
    rw [he, hrp]
    exact hpe d _ rfl
  · exfalso
    have hk : (embed d : ℕ) - S.card < (S.catalogue (m + 1)).card := by
      have := (embed d).isLt
      change (embed d : ℕ) < S.card + (S.catalogue (m + 1)).card at this
      omega
    have he : embed d = Fin.natAdd _ ⟨(embed d : ℕ) - S.card, hk⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    refine hne ((hsc d).symm.trans ?_)
    rw [he]
    exact Scheme.appendFullCellsScheme_scope_natAdd S (m + 1) _ _

end CompletionBelowFullGrade

end VaughtConjecture

end

-- VaughtConjecture.Continuation.TiedRootCapRootBottomBase
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Continuation.Hollow
-- import VaughtConjecture.Continuation.MarkedCap
-- import VaughtConjecture.Extension.BotKeeping

/-!
# Marked-cap contexts respecting the root bottoms (definitions)

Roadmap, Layer 3 ((R3) of the table of 3.4).

The definitions and lemmas used by the acquisition of marked-cap contexts respecting the root
bottoms: root offsets below a grade and their bound (`StageType.RootOffsetsBelow`,
`StageType.exists_offset_bound`), root bottoms respected (`StageType.RootBottomRespected`) and the
predicate `TiedRootCapRelabel.MarkedCapContextBelow'`, and the named acquisition statement
`Realization.RootBottomAcquisition`.  Compiled in this repository (theorem named).  The marked-cap
context at a given cap and marker (`StageType.IsMarkedCapContextAt`) and the marker inequality
from forcing (`StageType.IsMarker.visibilityReplace_le_of_forcesThreshold`) are in
`VaughtConjecture.Stage.MarkedCap`; visible cells as cells of a face
(`StageType.exists_faceCell_eq`) are in `VaughtConjecture.Stage.Basic`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ}

/-- The **root offsets lie below `N`** along `h`: every label of a cell visible through `h` that
is an ordinal `μ + f` (`μ` zero or a limit) has `f < N`. -/
def RootOffsetsBelow (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (N : ℕ) : Prop :=
  ∀ y ∈ t'.visibleCells h, ∀ (μ : Ordinal.{u}) (f : ℕ), Order.IsSuccPrelimit μ →
    t'.label y = ((μ + f : Ordinal.{u}) : Label.{u}) → f < N

/-- **A bound on the offsets of finitely many labels**: some `K` exceeds the offset `f` of every
label `μ + f` (`μ` zero or a limit) among the labels of a stage type. -/
theorem exists_offset_bound (t : StageType.{u} α n) :
    ∃ K : ℕ, ∀ d (μ : Ordinal.{u}) (f : ℕ), Order.IsSuccPrelimit μ →
      t.label d = ((μ + f : Ordinal.{u}) : Label.{u}) → f ≤ K := by
  classical
  have hd (d : Fin t.card) : ∃ K : ℕ, ∀ (μ : Ordinal.{u}) (f : ℕ), Order.IsSuccPrelimit μ →
      t.label d = ((μ + f : Ordinal.{u}) : Label.{u}) → f ≤ K := by
    by_cases hx : ∃ o : Ordinal.{u}, t.label d = o
    · obtain ⟨o, ho⟩ := hx
      obtain ⟨μ₀, hμ₀, j, rfl⟩ := exists_eq_add_natCast_isSuccPrelimit o
      refine ⟨j, fun μ f hμ hf ↦ ?_⟩
      have h := ho.symm.trans hf
      exact ((add_natCast_eq_add_natCast_iff hμ₀ hμ).mp
        (WithTop.coe_injective (WithBot.coe_injective h))).2.ge
    · exact ⟨0, fun μ f _ hf ↦ absurd ⟨_, hf⟩ hx⟩
  choose K hK using hd
  exact ⟨univ.sup K, fun d μ f hμ hf ↦ (hK d μ f hμ hf).trans (le_sup (mem_univ d))⟩

/-- The row of `c` **respects the root bottoms** along `h`: it reads every cell visible through
`h` and labelled `⊥` as `⊥`. -/
def RootBottomRespected (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (c : Fin t'.card) : Prop :=
  ∀ y ∈ t'.visibleCells h, t'.label y = ⊥ → t'.rowAt c y = ⊥

end StageType

namespace TiedRootCapRelabel

open StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **Acquired marked-cap contexts respecting the root bottoms**: a marked-cap context along `h`
whose root offsets lie below the grade of its cap and whose cap reads the root cells labelled `⊥`
as `⊥`. -/
def MarkedCapContextBelow' (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) : Prop :=
  ∃ c r, t'.IsMarkedCapContextAt h c r ∧ t'.RootOffsetsBelow h (t'.toCellScheme.grade c) ∧
    t'.RootBottomRespected h c

end TiedRootCapRelabel

namespace Realization

/-- **Acquisition of marked-cap contexts respecting the root bottoms**: hollow acquisition of the
marked-cap contexts with root offsets below the grade of the cap whose cap reads every root cell
labelled `⊥` as `⊥`. -/
def RootBottomAcquisition : Prop :=
  HollowAcquisition.{u, w} IsCoverHollowAtBlock fun t' h ↦
    TiedRootCapRelabel.MarkedCapContextBelow' t' h

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Extension.TowerSection
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.Tower
-- import VaughtConjecture.Extension.UpperDecoderAt

/-!
# A section through the tower, decoded upward, with capped agreement

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade at `m = 3`; here
one labelling of the lower layers of the tower for each labelling of the amalgam, fixed before any
cap).

Let `I` be a seed and `B` a block bound.  The **tower section** `Seed.towerSection I B j w` of a
labelling `w` of the amalgam is the labelling of the cells of `T j = I.tower j` built layer by
layer: `w` at the old cells, and at the new cells of the layer at the grade `j + 1` the field row
of the orbit code of the splice at `j + 1` of the section below, read by the upper decoder
(`Label.upperDecoderAt` at the cap grade `3`), which reads the gaps between codes upward
(`Seed.layerSection`).  It is one function of `w`: it depends on no cap, prescription or ambient
labelling.

* **Literal** (`Seed.towerSection_towerEmbed`): it reads every old cell by `w`.
* **Lawful** (`Seed.isLawfulBelow_towerSection`): for `j ≤ 3`, if `w` is lawful below the two
  coatoms at the grade `j`, the section is lawful below `(univ, j)` in `T j`.  At each layer the
  section below and the old cells of the grade are glued (`CellScheme.Rows.IsLawfulBelow.glue₃`,
  as in `Seed.exists_isLawfulBelow_tower`), and the decoded field row is lawful by transport
  through the upper decoder, a witness that sends only bottom to bottom
  (`Scheme.isLawfulBelow_fieldLayer_upperDecoder`).
* **In the code grid** (`Seed.towerSection_mem_codeGrid`): for `j ≤ 3`, if `w` takes its values
  in `Label.codeGrid 3 B`, so does its section; in particular the section is short at `3` and
  never the formal top.
* **Capped agreement** (`Seed.min_towerSection_eq`): for `j ≤ 2`, if `w` takes its values in
  `Label.codeGrid 3 B` and `w'` agrees with `w` capped at a cap `h` self-visible and short at `3`,
  their sections agree capped at `h` at every cell of `T j`
  (`Label.min_upperDecoderAt_agreementHeight_eq` at each layer, the layers having grades
  `1, 2 < 3`).

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`,
Layer 3, 3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

/-! ### The decoded field row is lawful -/

namespace Scheme

variable {n : ℕ} (S : Scheme.{u} n) (k B : ℕ)
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}

/-- **The decoded field row is lawful below `(univ, k)`**: for `p` lawful below `(univ, k)` in `S`
and `k ≤ 3`, the field row of the orbit code of the splice of `p`, read by the upper decoder, is
lawful below `(univ, k)` in the field layer (the transport `IsLawfulBelow.map_of_apply_eq_bot`
through the upper decoder, a witness bounded by `k` sending only bottom to bottom). -/
theorem isLawfulBelow_fieldLayer_upperDecoder (hk : k ≤ 3) {p : Fin S.card → Label.{u}}
    (hp : S.rows.IsLawfulBelow (univ, k) fun d ↦ p d) :
    (S.fieldLayer k hS).rows.IsLawfulBelow (univ, k) fun x ↦
      upperDecoderAt k 3 B (S.toCellScheme.splice k (fun _ ↦ ⊥) p)
        (S.fieldRow k (orbitCode k (S.toCellScheme.splice k (fun _ ↦ ⊥) p)) x) :=
  ((isLawful_fieldRow (hS := hS) (orbitCode_splice_bot_mem_catalogue hp)).isLawfulBelow _)
    |>.map_of_apply_eq_bot (fun x ↦ x.2.2) (isWitness_upperDecoderAt (K := 3) hk)
      fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

end Scheme

/-! ### The tower section -/

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) (B : ℕ)

/-- The splice at the grade `j + 1` of a labelling of the cells of `T j`, bottom above. -/
noncomputable abbrev layerSplice (j : ℕ) (p : Fin (I.tower j).card → Label.{u}) :
    Fin (I.tower j).card → Label.{u} :=
  (I.tower j).toCellScheme.splice (j + 1) (fun _ ↦ ⊥) p

/-- The **decoded layer**: at the new cell `i` of the layer at the grade `j + 1`, the agreement
height of the orbit code of the splice of `p` with the catalogue entry of `i`, read by the upper
decoder. -/
noncomputable def layerSection (j : ℕ) (p : Fin (I.tower j).card → Label.{u})
    (i : Fin ((I.tower j).catalogue (j + 1)).card) : Label.{u} :=
  upperDecoderAt (j + 1) 3 B (I.layerSplice j p)
    (agreementHeight ((I.tower j).fieldGrid (j + 1)) (orbitCode (j + 1) (I.layerSplice j p))
      ((I.tower j).catalogueEntry (j + 1) i))

/-- The **tower section** of a labelling `w` of the amalgam: `w` at `T 0`, and at `T (j + 1)`
the section at `T j` followed by its decoded layer. -/
noncomputable def towerSection : (j : ℕ) → (Fin I.amalgam.card → Label.{u}) →
    Fin (I.tower j).card → Label.{u}
  | 0, w => w
  | j + 1, w => Fin.append (towerSection j w) (I.layerSection B j (towerSection j w))

variable {I B}

/-- The tower section at an old cell of the layer `j + 1`. -/
@[simp] theorem towerSection_castAdd (j : ℕ) (w : Fin I.amalgam.card → Label.{u})
    (x : Fin (I.tower j).card) :
    I.towerSection B (j + 1) w (Fin.castAdd _ x) = I.towerSection B j w x :=
  Fin.append_left _ _ x

/-- The tower section at a new cell of the layer `j + 1`. -/
@[simp] theorem towerSection_natAdd (j : ℕ) (w : Fin I.amalgam.card → Label.{u})
    (i : Fin ((I.tower j).catalogue (j + 1)).card) :
    I.towerSection B (j + 1) w (Fin.natAdd _ i) = I.layerSection B j (I.towerSection B j w) i :=
  Fin.append_right _ _ i

/-- **The tower section is literal**: it reads every old cell by `w`. -/
theorem towerSection_towerEmbed : (j : ℕ) → (w : Fin I.amalgam.card → Label.{u}) →
    (d : Fin I.amalgam.card) → I.towerSection B j w (I.towerEmbed j d) = w d
  | 0, _, _ => rfl
  | j + 1, w, d => (towerSection_castAdd j w _).trans (towerSection_towerEmbed j w d)

variable (I B) in
/-- The labelling of the cells of `T (j + 1)` given by a labelling of the cells of `T j` and its
decoded layer. -/
noncomputable abbrev withLayer (j : ℕ) (p : Fin (I.tower j).card → Label.{u}) :
    Fin (I.tower (j + 1)).card → Label.{u} :=
  Fin.append p (I.layerSection B j p)

/-- **The decoded layer is lawful**: if a labelling of the cells of `T j` is lawful below
`(univ, j + 1)`, then with its decoded layer it is lawful below `(univ, j + 1)` in `T (j + 1)`,
for `j + 1 ≤ 3`. -/
theorem isLawfulBelow_withLayer {j : ℕ} (hj : j + 1 ≤ 3)
    {p : Fin (I.tower j).card → Label.{u}}
    (hp : (I.tower j).rows.IsLawfulBelow (univ, j + 1) fun d ↦ p d) :
    (I.tower (j + 1)).rows.IsLawfulBelow (univ, j + 1) fun x ↦ I.withLayer B j p x := by
  set W : Fin (I.tower (j + 1)).card → Label.{u} := fun z ↦
    upperDecoderAt (j + 1) 3 B (I.layerSplice j p)
      ((I.tower j).fieldRow (j + 1) (orbitCode (j + 1) (I.layerSplice j p)) z) with hW
  have h : (I.tower (j + 1)).rows.IsLawfulBelow (univ, j + 1) fun x ↦ W x :=
    Scheme.isLawfulBelow_fieldLayer_upperDecoder (I.tower j) (j + 1) B
      (hS := I.not_univ_succ_le_tower j) hj hp
  refine (Rows.isLawfulBelow_congr fun x hx ↦ ?_).mp h
  induction x using Fin.addCases with
  | left e =>
    -- The two labellings at the old cell `e`, in the cells of `T j` followed by the layer.
    change upperDecoderAt (j + 1) 3 B (I.layerSplice j p)
        ((I.tower j).fieldRow (j + 1) (orbitCode (j + 1) (I.layerSplice j p)) (Fin.castAdd _ e)) =
      Fin.append p (I.layerSection B j p) (Fin.castAdd _ e)
    rw [Scheme.fieldRow_castAdd, upperDecoderAt_orbitCode, Fin.append_left]
    exact CellScheme.splice_of_le
      ((Scheme.appendFullCellsScheme_grade_castAdd (I.tower j) (j + 1) _ e).symm.trans_le hx.2)
  | right i =>
    -- The two labellings at the new cell `i`, in the cells of `T j` followed by the layer.
    change upperDecoderAt (j + 1) 3 B (I.layerSplice j p)
        ((I.tower j).fieldRow (j + 1) (orbitCode (j + 1) (I.layerSplice j p)) (Fin.natAdd _ i)) =
      Fin.append p (I.layerSection B j p) (Fin.natAdd _ i)
    rw [Scheme.fieldRow_natAdd, Fin.append_right]
    rfl

/-- **The tower section is lawful.**  Let `univ.erase x` and `univ.erase y` cover the cells of the
amalgam, and `w` be lawful below `(univ.erase x, j)` and `(univ.erase y, j)`, with `j ≤ 3`.  Then
the tower section of `w` is lawful below `(univ, j)` in `T j`. -/
theorem isLawfulBelow_towerSection {x y : Fin (m + 2)}
    (hcov : ∀ d, I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y) :
    (j : ℕ) → j ≤ 3 → {w : Fin I.amalgam.card → Label.{u}} →
    I.amalgam.rows.IsLawfulBelow (univ.erase x, j) (fun d ↦ w d) →
    I.amalgam.rows.IsLawfulBelow (univ.erase y, j) (fun d ↦ w d) →
    (I.tower j).rows.IsLawfulBelow (univ, j) fun t ↦ I.towerSection B j w t
  | 0, _, w, _, _ => by
    refine (Rows.isLawfulBelow_congr (w := fun _ ↦ ⊥) fun d hd ↦ absurd hd.2 ?_).mp
      (Rows.isLawfulBelow_const_bot _)
    have := I.amalgam.isWellFormed.isWellFormed.grade_pos d
    simp only [CellScheme.gradedIndex_snd]
    -- The cells of `T 0` are those of the amalgam, of positive grade.
    change ¬ I.amalgam.toCellScheme.grade d ≤ 0
    omega
  | j + 1, hj, w, hwx, hwy => by
    have hr₀ := isLawfulBelow_towerSection hcov j (by omega)
      (hwx.mono (X := (univ.erase x, j)) ⟨subset_rfl, Nat.le_succ j⟩)
      (hwy.mono (X := (univ.erase y, j)) ⟨subset_rfl, Nat.le_succ j⟩)
    set g := I.towerSection B j w with hg_def
    have hgw (d : Fin I.amalgam.card) : g (I.towerEmbed j d) = w d := towerSection_towerEmbed j w d
    have hgx : (I.tower j).rows.IsLawfulBelow (univ.erase x, j + 1) fun e ↦ g e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase x)]
      simpa only [hgw] using hwx
    have hgy : (I.tower j).rows.IsLawfulBelow (univ.erase y, j + 1) fun e ↦ g e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase y)]
      simpa only [hgw] using hwy
    have hg : (I.tower j).rows.IsLawfulBelow (univ, j + 1) fun e ↦ g e := by
      refine Rows.IsLawfulBelow.glue₃ hgx hr₀ hgy fun e he ↦ ?_
      by_cases hej : (I.tower j).toCellScheme.grade e ≤ j
      · exact .inr (.inl ⟨subset_univ _, hej⟩)
      · obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed j e ((I.tower_grade_le_or j e).resolve_left hej)
        have hd : I.amalgam.toCellScheme.grade d ≤ j + 1 :=
          (I.grade_towerEmbed j d).symm.trans_le he.2
        rcases hcov d with h | h
        · exact .inl (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩)
        · exact .inr (.inr (I.towerEmbed_mem_below_iff.mpr ⟨h, hd⟩))
    exact isLawfulBelow_withLayer hj hg

/-- The splice of a labelling with values in the code grid has values in the code grid. -/
theorem layerSplice_mem_codeGrid {j : ℕ} {p : Fin (I.tower j).card → Label.{u}}
    (hp : ∀ t, p t ∈ codeGrid 3 B) (t : Fin (I.tower j).card) :
    I.layerSplice j p t ∈ codeGrid 3 B := by
  by_cases ht : (I.tower j).toCellScheme.grade t ≤ j + 1
  · rw [layerSplice, CellScheme.splice_of_le ht]; exact hp t
  · rw [layerSplice, CellScheme.splice_of_lt (not_le.mp ht)]; exact mem_insert_self _ _

/-- **The tower section takes values in the code grid** when `w` does, for `j ≤ 3`. -/
theorem towerSection_mem_codeGrid : (j : ℕ) → j ≤ 3 → {w : Fin I.amalgam.card → Label.{u}} →
    (∀ d, w d ∈ codeGrid 3 B) → ∀ t, I.towerSection B j w t ∈ codeGrid 3 B
  | 0, _, _, hw, t => hw t
  | j + 1, hj, w, hw, t => by
    induction t using Fin.addCases with
    | left t => rw [towerSection_castAdd]; exact towerSection_mem_codeGrid j (by omega) hw t
    | right i =>
      rw [towerSection_natAdd]
      exact upperDecoderAt_mem_codeGrid (by omega)
        (layerSplice_mem_codeGrid (towerSection_mem_codeGrid j (by omega) hw))
        (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **Capped agreement of the tower sections**, for `j ≤ 2`: if `w` takes its values in the code
grid `codeGrid 3 B` and `w'` agrees with `w` capped at a cap `h` self-visible and short at `3`,
their tower sections agree capped at `h` at every cell of `T j`. -/
theorem min_towerSection_eq {h : Label.{u}} (hh : IsSelfVisible 3 h) (hs : IsShort 3 h) :
    (j : ℕ) → j ≤ 2 → {w w' : Fin I.amalgam.card → Label.{u}} → (∀ d, w d ∈ codeGrid 3 B) →
    (∀ d, min (w d) h = min (w' d) h) →
    ∀ t, min (I.towerSection B j w t) h = min (I.towerSection B j w' t) h
  | 0, _, _, _, _, hag, t => hag t
  | j + 1, hj, w, w', hw, hag, t => by
    have ih := min_towerSection_eq hh hs j (by omega) hw hag
    induction t using Fin.addCases with
    | left t => rw [towerSection_castAdd, towerSection_castAdd]; exact ih t
    | right i =>
      rw [towerSection_natAdd, towerSection_natAdd]
      have hsp (t : Fin (I.tower j).card) :
          min (I.layerSplice j (I.towerSection B j w) t) h =
            min (I.layerSplice j (I.towerSection B j w') t) h := by
        by_cases ht : (I.tower j).toCellScheme.grade t ≤ j + 1
        · rw [layerSplice, layerSplice, CellScheme.splice_of_le ht, CellScheme.splice_of_le ht]
          exact ih t
        · rw [layerSplice, layerSplice, CellScheme.splice_of_lt (not_le.mp ht),
            CellScheme.splice_of_lt (not_le.mp ht)]
      exact min_upperDecoderAt_agreementHeight_eq (by omega)
        (by simp only [Fintype.card_fin]; omega) hh hs
        (fun t ↦ le_gridPoint_of_mem_codeGrid
          (layerSplice_mem_codeGrid (towerSection_mem_codeGrid j (by omega) hw) t)) hsp _

/-- **The tower section of an orbit-canonical labelling is readable for it**, for `j ≤ 2`, when
its values lie in the code grid: the orbit decoder at the grade `3` of every labelling coded by it
reads the section literally below its cap (`Label.min_orbitDecoder_eq_of_isReadableAt`). -/
theorem isReadable_towerSection {Q : Fin I.amalgam.card → Label.{u}} (hQ : orbitCode 3 Q = Q)
    (hQB : ∀ d, Q d ∈ codeGrid 3 B) :
    (j : ℕ) → j ≤ 2 → ∀ t, IsReadableAt 3 Q (I.towerSection B j Q t)
  | 0, _, t => isReadableAt_apply Q t
  | j + 1, hj, t => by
    induction t using Fin.addCases with
    | left t => rw [towerSection_castAdd]; exact isReadable_towerSection hQ hQB j (by omega) t
    | right i =>
      rw [towerSection_natAdd]
      refine isReadableAt_upperDecoderAt hQ (by omega)
        (layerSplice_mem_codeGrid (towerSection_mem_codeGrid j (by omega) hQB)) (fun t ↦ ?_)
        (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      by_cases ht : (I.tower j).toCellScheme.grade t ≤ j + 1
      · rw [layerSplice, CellScheme.splice_of_le ht]
        exact isReadable_towerSection hQ hQB j (by omega) t
      · rw [layerSplice, CellScheme.splice_of_lt (not_le.mp ht)]; exact .inl rfl

end Seed

end VaughtConjecture

end

-- VaughtConjecture.Extension.ProfileTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.FieldLayer
-- import VaughtConjecture.Extension.TowerSection
-- import VaughtConjecture.Extension.TwoFaceLift
-- import VaughtConjecture.Extension.UpperDecoderAt
-- import VaughtConjecture.Label.StepWitness

/-!
# Layers of rank-normalized profiles over the tower, at every arity

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade, here at every
arity `m ≥ 2`, `m = 3` included; the modules `VaughtConjecture.Extension.TowerProfileScheme` and
`VaughtConjecture.Extension.TowerProfileCompletion` are the first instance, at `m = 3`, kept as a
test; this module does not import them).

Let `I` be a seed on `m + 2` points, with `N` cells in its amalgam.  A **profile** is a labelling of
the cells of the amalgam (`ProfileTower.Prof`).  The **rank-normalized catalogue at the grade `k`**
(`ProfileTower.cat I k`) is the finite set of profiles lawful below both coatoms at the grade `k`
and fixed by the orbit code at `k`.  A **level at the grade `g`** (`ProfileTower.Lvl`) is a scheme,
the old cells (the amalgam), and a **section operator** `σ`: a labelling of the scheme for each
profile.

**The levels** (`ProfileTower.lvl I j`, at the grade `j + 2`).  The base level is the tower `T 2`
with the tower section (`Seed.towerSection`).  The next level of a level `L` at the grade `g`
(`ProfileTower.Lvl.next`) appends one cell of full scope and grade `g + 1` for each profile of the
catalogue at `g + 1`; the row of the cell of a profile `R` (`ProfileTower.Lvl.Φ`) is the section
`σ R` at the cells of `L`, and at the cell of a profile `R'` the agreement height of `R` and `R'` in
the grid `Label.grid (g + 1) (2 N + 2)`, one grid per seed and grade.  The rows depend on the
profiles only: one scheme per seed, rows fixed before any prescription or cap.  The section operator
of the next level (`ProfileTower.Lvl.nextσ`) reads, at the cells of grade at most `g + 1`, the row
of the orbit code of the profile cut at `g + 1` through the upper decoder at the grade `g + 1` for
caps at `g + 2` (`Label.upperDecoderAt`: the larger of the orbit decoder and a gap value that reads
the gaps between codes upward, `VaughtConjecture.Extension.UpperDecoderAt`), and is the profile
itself at the old cells above.

**The invariant** (`ProfileTower.Lvl.Good`): the old cells form a lower embedding of the amalgam
with its rows and faces, every cell of proper scope old; the scheme is well formed, coded and
consistent and carries a cell at every `(univ, j)`, `0 < j ≤ g`; the section operator is lawful on
the profiles lawful on the grade-`g` cut, takes values in the code grid at `g + 1` for profiles
there, is literal at the old cells, agrees capped at every cap self-visible and short at `g + 1` for
profiles agreeing capped there, and is readable at `g + 1` for the orbit-canonical profiles; and the
scheme lifts capped from either coatom into the full face at every grade `j ≤ g`.

* **The base level is good** (`ProfileTower.base_good`, `m ≥ 1`): the tower section, and the lifts
  of `T 2` from `2FL(1)` (`Seed.towerInvariant_succ`, `Seed.twoFaceLift_one`).
* **The next level of a good level at the grade `g` is good, for `g + 1 ≤ m`**
  (`ProfileTower.Lvl.Good.next`).  The row of a profile of the catalogue is lawful below
  `(univ, g + 1)` (`ProfileTower.Lvl.Good.isLawfulBelow_Φ`).  The lift at the grade `g + 1` from
  either coatom (`ProfileTower.Lvl.Good.cappedLift_next`) is the one-grade lift
  `CellScheme.Rows.cappedLift_of_boundaries_short` with the boundary triples of the two coatoms and
  their common face on `m` points, the extension from the boundary at `⊥`
  (`ProfileTower.Lvl.Good.exists_extension_bot`) and at every cap self-visible and short at `g + 1`
  (`ProfileTower.Lvl.Good.exists_extension`: the row of the orbit code of the old labels, read by
  their orbit decoder at the cap, which reads the section literally because it is readable, and
  agrees with the row of the prescribed profile because the section agrees capped).  The section
  operator of the next level keeps the invariant at `g + 2`: lawful through the upper decoder, a
  witness (`ProfileTower.Lvl.Good.next_lawful`); capped agreement at the caps self-visible and short
  at `g + 2` (`ProfileTower.Lvl.Good.next_capAgree`, `Label.min_upperDecoderAt_comp_eq`); readable
  (`ProfileTower.Lvl.Good.next_readable`, `Label.isReadableAt_upperDecoderAt_of_mem`); in the code
  grid (`ProfileTower.Lvl.Good.next_mem`); literal (`ProfileTower.Lvl.Good.next_literal`).
* **Every level up to the grade `m` is good** (`ProfileTower.lvl_good`, `m ≥ 2`).

Compiled in this repository (theorem named), for every seed, with no hypothesis on the seed or the
stage.  The extension from the boundary depends on the prescription and the cap; the rows do not.
The top layer at the grade `m + 1` and the completion below the full grade are in
`VaughtConjecture.Extension.ProfileTowerCompletion`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`, Layer 3,
3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- A **profile**: a labelling of the cells of the amalgam. -/
abbrev Prof : Type (u + 1) := Fin I.amalgam.card → Label.{u}

/-- The first coatom `C = univ.erase (m + 1)`. -/
abbrev coatC : Finset (Fin (m + 2)) := univ.erase (Fin.last (m + 1))

/-- The second coatom `D = univ.erase m`. -/
abbrev coatD : Finset (Fin (m + 2)) := univ.erase (Fin.castSucc (Fin.last m))

/-- The block bound `2 N + 2` of the grids, for `N` cells of the amalgam. -/
abbrev bound : ℕ := 2 * I.amalgam.card + 2

/-- A profile **lawful on the grade-`k` cut**: lawful below both coatoms at the grade `k`. -/
def IsCutLawful (k : ℕ) (P : Prof I) : Prop :=
  I.amalgam.rows.IsLawfulBelow (coatC, k) (fun d ↦ P d) ∧
    I.amalgam.rows.IsLawfulBelow (coatD, k) (fun d ↦ P d)

open Classical in
/-- The **rank-normalized catalogue at the grade `k`**: the profiles lawful on the grade-`k` cut and
fixed by the orbit code at `k`; their values lie in `codeGrid k (2 N)`. -/
noncomputable def cat (k : ℕ) : Finset (Prof I) :=
  (Fintype.piFinset fun _ ↦ codeGrid k (2 * I.amalgam.card)).filter
    fun P ↦ IsCutLawful I k P ∧ orbitCode k P = P

variable {I}

theorem mem_cat {k : ℕ} {P : Prof I} : P ∈ cat I k ↔ IsCutLawful I k P ∧ orbitCode k P = P := by
  classical
  simp only [cat, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun d ↦ ?_, h⟩⟩
  rw [← congrFun h.2 d]
  exact orbitMap_mem_codeGrid (by simp) _

theorem mem_codeGrid_of_mem_cat {k : ℕ} {P : Prof I} (hP : P ∈ cat I k) (d : Fin I.amalgam.card) :
    P d ∈ codeGrid k (bound I) := by
  rw [← (mem_cat.mp hP).2]
  exact codeGrid_mono (B := 2 * I.amalgam.card) (by simp only [bound]; omega)
    (orbitMap_mem_codeGrid (by simp) _)

theorem bot_mem_cat (k : ℕ) : (fun _ ↦ ⊥ : Prof I) ∈ cat I k :=
  mem_cat.mpr ⟨⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩,
    funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl⟩

variable (I)

/-- The profile of the cell `i` of the layer at the grade `k`. -/
noncomputable def entry (k : ℕ) (i : Fin (cat I k).card) : Prof I := ((cat I k).equivFin.symm i).1

/-- The splice of a profile at the grade `k`: the profile up to the grade `k`, `⊥` above. -/
noncomputable def hat (k : ℕ) (P : Prof I) : Prof I :=
  I.amalgam.toCellScheme.splice k (fun _ ↦ ⊥) P

/-- **A level** of the construction at the grade `g`: a scheme, a section operator, and the old
cells, every cell of grade at most `g` or of scope other than the ground set. -/
structure Lvl (g : ℕ) where
  /-- The scheme. -/
  S : Scheme.{u} (m + 2) /-- The section operator. -/
  σ : Prof I → Fin S.card → Label.{u} /-- The old cells. -/
  embed : Fin I.amalgam.card ↪o Fin S.card /-- Every cell has grade at most `g` or scope other than
  the ground set. -/
  inv : ∀ d, S.toCellScheme.grade d ≤ g ∨ S.toCellScheme.scope d ≠ univ

variable {I}

/-- No cell of a level at the grade `g` lies above `(univ, g + 1)`. -/
theorem Lvl.not_le {g : ℕ} (L : Lvl I g) (d : Fin L.S.card) :
    ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ L.S.toCellScheme.gradedIndex d := fun hd ↦
  (L.inv d).elim (fun h ↦ absurd hd.2 (by simp only [CellScheme.gradedIndex_snd]; omega))
    fun h ↦ h (univ_subset_iff.mp hd.1)

/-- The row labelling of the layer at the grade `g + 1` over a level: the section of `R` at the
cells of the level, and the agreement heights of `R` with the profiles of the layer. -/
noncomputable def Lvl.Φ {g : ℕ} (L : Lvl I g) (R : Prof I) :
    Fin (L.S.card + (cat I (g + 1)).card) → Label.{u} :=
  Fin.append (L.σ R) fun i ↦ agreementHeight (grid (g + 1) (bound I)) R (entry I (g + 1) i)

/-- The scheme of the next level: the level followed by one cell at `(univ, g + 1)` per profile of
the catalogue at the grade `g + 1`, with the row labelling of its profile. -/
noncomputable abbrev Lvl.nextS {g : ℕ} (L : Lvl I g) : Scheme.{u} (m + 2) :=
  L.S.appendFullCells (g + 1) (cat I (g + 1)).card (fun i ↦ L.Φ (entry I (g + 1) i)) L.not_le

/-- The code of a profile at the grade `g + 1`: the orbit code of its splice. -/
noncomputable abbrev code (k : ℕ) (P : Prof I) : Prof I := orbitCode k (hat I k P)

/-- The section operator of the next level: at the cells of grade at most `g + 1`, the row labelling
of the code of the profile, read by the upper decoder of the splice; above, the section of the
level. -/
noncomputable def Lvl.nextσ {g : ℕ} (L : Lvl I g) (P : Prof I) :
    Fin (L.S.card + (cat I (g + 1)).card) → Label.{u} := fun z ↦
  if (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P) (L.Φ (code (g + 1) P) z)
  else Fin.append (L.σ P) (fun _ ↦ ⊥) z

/-- **The next level**, at the grade `g + 1`. -/
noncomputable def Lvl.next {g : ℕ} (L : Lvl I g) : Lvl I (g + 1) where
  S := L.nextS
  σ := L.nextσ
  embed := L.embed.trans (Fin.castAddOrderEmb _)
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (L.inv d).imp_left fun h ↦ h.trans (Nat.le_succ g)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

variable (I)

/-- **The base level**, at the grade `2`: the tower `T 2` with its section (`Seed.towerSection`). -/
noncomputable def base : Lvl I 2 where
  S := I.tower 2
  σ := I.towerSection (bound I) 2
  embed := I.towerEmbed 2
  inv := I.tower_grade_le_or 2

/-- **The levels**: the level at the grade `j + 2`. -/
noncomputable def lvl : (j : ℕ) → Lvl I (j + 2)
  | 0 => base I
  | j + 1 => (lvl j).next

/-! ### Good levels
-/

variable {I}

/-- The two points omitted by the coatoms. -/
abbrev Pts : Finset (Fin (m + 2)) := {Fin.last (m + 1), Fin.castSucc (Fin.last m)}

/-- **A good level** at the grade `g`: the old cells form a source of the amalgam, the scheme is
well formed, coded and consistent, the section operator is lawful, in the code grid at `g + 1`,
literal, agrees capped at every cap self-visible and short at `g + 1`, and is readable at `g + 1`
for the orbit-canonical profiles; and the scheme lifts capped from either coatom into the full face
at every grade `j ≤ g`. -/
structure Lvl.Good {g : ℕ} (L : Lvl I g) : Prop where
  lowerEmb : I.amalgam.toCellScheme.IsLowerEmbedding L.S.toCellScheme L.embed
  scope_embed : ∀ d, L.S.toCellScheme.scope (L.embed d) = I.amalgam.toCellScheme.scope d
  comap_rows : L.S.rows.comap lowerEmb = I.amalgam.rows
  mem_range : ∀ z, L.S.toCellScheme.scope z ≠ univ → z ∈ Set.range L.embed
  faces : L.S.toCellScheme.faces = I.amalgam.toCellScheme.faces
  wf : L.S.IsWellFormed
  coded : L.S.IsCoded
  consistent : L.S.rows.IsConsistent
  lawful : ∀ P, IsCutLawful I g P →
    L.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g) fun z ↦ L.σ P z
  mem : ∀ P : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, L.σ P z ∈ codeGrid (g + 1) (bound I)
  literal : ∀ P d, L.σ P (L.embed d) = P d
  capAgree : ∀ P P' : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) → ∀ h : Label.{u},
    IsSelfVisible (g + 1) h → IsShort (g + 1) h → (∀ d, min (P d) h = min (P' d) h) →
    ∀ z, min (L.σ P z) h = min (L.σ P' z) h
  readable : ∀ Q : Prof I, orbitCode (g + 1) Q = Q → (∀ d, Q d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, IsReadableAt (g + 1) Q (L.σ Q z)
  lift : ∀ x ∈ (Pts : Finset (Fin (m + 2))), ∀ j ≤ g,
    L.S.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩
  complete : ∀ j, 0 < j → j ≤ g →
    ∃ z, L.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j)

/-- **The base level is good**, for `m ≥ 1`. -/
theorem base_good (hm : 1 ≤ m) : (base I).Good where
  lowerEmb := I.isLowerEmbedding_tower 2
  scope_embed := I.scope_towerEmbed 2
  comap_rows := I.comap_rows_tower 2
  mem_range := I.mem_range_towerEmbed 2
  faces := I.faces_tower 2
  wf := I.isWellFormed_tower 2 (by omega)
  coded := I.isCoded_tower 2
  consistent := I.isConsistent_tower 2
  lawful P hP := Seed.isLawfulBelow_towerSection
    (I.scope_subset_or (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m)) (by simp)
      (by simp) Seed.last_ne_castSucc) 2 (by omega) hP.1 hP.2
  mem P hP z := Seed.towerSection_mem_codeGrid 2 (by omega) hP z
  literal P d := Seed.towerSection_towerEmbed 2 P d
  capAgree P P' hP h hh hs hag z := Seed.min_towerSection_eq hh hs 2 le_rfl hP hag z
  readable Q hQ hQB z := Seed.isReadable_towerSection hQ hQB 2 le_rfl z
  lift x hx j hj :=
    I.towerInvariant_succ (j := 1) hm I.towerInvariant_one I.twoFaceLift_one x hx j hj
  complete _ hj0 hj := I.exists_gradedIndex_eq_univ_tower_of_le hj0 2 hj

/-! ### Old cells of a good level
-/

section Step

variable {g : ℕ} {L : Lvl I g}

theorem entry_mem {k : ℕ} (i : Fin (cat I k).card) : entry I k i ∈ cat I k :=
  ((cat I k).equivFin.symm i).2

theorem exists_entry_eq {k : ℕ} {R : Prof I} (hR : R ∈ cat I k) : ∃ i, entry I k i = R :=
  ⟨(cat I k).equivFin ⟨R, hR⟩, by simp [entry]⟩

theorem Lvl.Good.gradedIndex_embed (hL : L.Good) (d : Fin I.amalgam.card) :
    L.S.toCellScheme.gradedIndex (L.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
  Prod.ext (hL.scope_embed d) (hL.lowerEmb.grade_eq d)

/-- The amalgam is a source prefix of a good level at the pairs off the ground set. -/
theorem Lvl.Good.isSourcePrefix (hL : L.Good) {Y : Finset (Fin (m + 2)) × ℕ} (hY : Y.1 ≠ univ) :
    I.amalgam.toCellScheme.IsSourcePrefix L.S.toCellScheme L.embed Y :=
  ⟨hL.lowerEmb, hL.scope_embed, fun z hz ↦ hL.mem_range z fun he ↦
    hY (univ_subset_iff.mp (he ▸ (hz.1 : L.S.toCellScheme.scope z ⊆ Y.1)))⟩

theorem Lvl.Good.isLawfulBelow_old_iff (hL : L.Good) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {w : Fin L.S.card → Label.{u}} :
    L.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (L.embed d)) := by
  have h := hL.isSourcePrefix hX
  rw [← h.isLawfulBelow_iff le_rfl, hL.comap_rows]
  rfl

theorem Lvl.Good.cappedLift_old (hL : L.Good) {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (hY1 : Y.1 ≠ univ) (h : X ≤ Y) : L.S.rows.CappedLift h := by
  have hP := hL.isSourcePrefix hY1
  rw [← hP.cappedLift_iff h le_rfl, hL.comap_rows]
  exact I.isBountiful hX hY h

/-- A cell of a level of grade above `g` is old. -/
theorem Lvl.Good.mem_range_of_lt (hL : L.Good) {z : Fin L.S.card}
    (hz : g < L.S.toCellScheme.grade z) : z ∈ Set.range L.embed :=
  hL.mem_range z ((L.inv z).resolve_left (by omega))

/-- **The cover of `(univ, g + 1)`**: a cell of a good level below `(univ, g + 1)` lies below
`(univ, g)` or below one of the coatoms at the grade `g + 1`. -/
theorem Lvl.Good.mem_below_cover (hL : L.Good) {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset _))
    (hy : y ∈ (Pts : Finset _)) (hxy : x ≠ y) (z : Fin L.S.card)
    (hz : z ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
    z ∈ L.S.toCellScheme.below (univ.erase x, g + 1) ∨
      z ∈ L.S.toCellScheme.below (univ, g) ∨ z ∈ L.S.toCellScheme.below (univ.erase y, g + 1) := by
  by_cases hzg : L.S.toCellScheme.grade z ≤ g
  · exact .inr (.inl ⟨subset_univ _, hzg⟩)
  obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (_root_.not_le.mp hzg)
  have hd : I.amalgam.toCellScheme.grade d ≤ g + 1 := by
    have := hz.2
    rwa [hL.gradedIndex_embed] at this
  rcases I.scope_subset_or hx hy hxy d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩

/-! ### The row labellings of the next layer
-/

@[simp] theorem Lvl.Φ_castAdd (R : Prof I) (e : Fin L.S.card) :
    L.Φ R (Fin.castAdd _ e) = L.σ R e := Fin.append_left _ _ e

@[simp] theorem Lvl.Φ_natAdd (R : Prof I) (i : Fin (cat I (g + 1)).card) :
    L.Φ R (Fin.natAdd _ i) = agreementHeight (grid (g + 1) (bound I)) R (entry I (g + 1) i) :=
  Fin.append_right _ _ i

/-- A profile of the catalogue at `g + 1` has values in the code grid at `g + 1`. -/
theorem mem_codeGrid_of_mem_cat' {k : ℕ} {R : Prof I} (hR : R ∈ cat I k) :
    ∀ d, R d ∈ codeGrid k (bound I) := mem_codeGrid_of_mem_cat hR

theorem Lvl.Good.Φ_mem_codeGrid (hL : L.Good) {R : Prof I}
    (hR : ∀ d, R d ∈ codeGrid (g + 1) (bound I)) (z : Fin (L.S.card + (cat I (g + 1)).card)) :
    L.Φ R z ∈ codeGrid (g + 1) (bound I) := by
  induction z using Fin.addCases with
  | left e => rw [Lvl.Φ_castAdd]; exact hL.mem R hR e
  | right i =>
    rw [Lvl.Φ_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

theorem agreementHeight_self_ceiling' (k : ℕ) (R : Prof I) :
    agreementHeight (grid k (bound I)) R R = gridPoint k (bound I) :=
  agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx) R

/-- Lawfulness below a pair not above `(univ, g + 1)` in the next scheme is lawfulness in the level.
-/
theorem Lvl.isLawfulBelow_nextS_iff {X : Finset (Fin (m + 2)) × ℕ}
    (hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ X)
    {v : Fin (L.S.card + (cat I (g + 1)).card) → Label.{u}} :
    L.nextS.rows.IsLawfulBelow X (fun d ↦ v d) ↔
      L.S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  Scheme.isLawfulBelow_appendFullCells_iff hX

/-- **The row labelling of a profile of the catalogue at `g + 1` is lawful below `(univ, g + 1)`**
in the next scheme. -/
theorem Lvl.Good.isLawfulBelow_Φ (hL : L.Good) {R : Prof I} (hR : R ∈ cat I (g + 1)) :
    L.nextS.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1) fun z ↦ L.Φ R z := by
  classical
  obtain ⟨⟨hC, hD⟩, -⟩ := mem_cat.mp hR
  have hRB := mem_codeGrid_of_mem_cat hR
  have hlow : L.nextS.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g)
      fun z ↦ L.Φ R z := by
    refine (L.isLawfulBelow_nextS_iff (by rintro ⟨-, h⟩; simp only at h; omega)).mpr ?_
    simpa only [Lvl.Φ_castAdd] using hL.lawful R ⟨hC.mono (X := (_, g)) ⟨subset_rfl, by omega⟩,
      hD.mono (X := (_, g)) ⟨subset_rfl, by omega⟩⟩
  have hcoat (x : Fin (m + 2))
      (hRX : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ R d) :
      L.nextS.rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ L.Φ R z := by
    refine (L.isLawfulBelow_nextS_iff fun h ↦ Seed.ne_univ_erase x
      (univ_subset_iff.mp h.1)).mpr ?_
    simp only [Lvl.Φ_castAdd]
    rw [hL.isLawfulBelow_old_iff (Seed.ne_univ_erase x)]
    exact (Rows.isLawfulBelow_congr (w' := fun d ↦ L.σ R (L.embed d))
      fun d _ ↦ (hL.literal R d).symm).mp hRX
  have hcC := hcoat _ hC
  have hcD := hcoat _ hD
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp hlow
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp hcC
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp hcD
  have hcases {e : Fin L.S.card}
      (he : Fin.castAdd (cat I (g + 1)).card e ∈
        L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      Fin.castAdd (cat I (g + 1)).card e ∈ L.nextS.toCellScheme.below (coatC, g + 1) ∨
        Fin.castAdd (cat I (g + 1)).card e ∈
          L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g) ∨
        Fin.castAdd (cat I (g + 1)).card e ∈ L.nextS.toCellScheme.below (coatD, g + 1) := by
    have he' : e ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
      have := he
      rwa [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hL.mem_below_cover (by simp) (by simp) Seed.last_ne_castSucc e he'
  obtain ⟨i₀, hi₀⟩ := exists_entry_eq hR
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [hoC _ h, ho2 _ h, hoD _ h]
    | right j =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, Lvl.Φ_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      rcases hcases hs with h | h | h
      exacts [hlC _ h, hl2 _ h, hlD _ h]
    | right j =>
      set κ := agreementHeight (grid (g + 1) (bound I)) R (entry I (g + 1) j) with hκ
      have hκm : κ ∈ grid (g + 1) (bound I) := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible (g + 1) κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor (g + 1) κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : L.nextS.toCellScheme.grade t ≤ g + 1 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) _ j))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, Lvl.Φ_natAdd]
      obtain ⟨t, -⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [Lvl.Φ_castAdd, Lvl.Φ_castAdd]
        exact hL.capAgree R (entry I (g + 1) j) hRB κ hκv (isShort_of_mem_grid hκm)
          (agreementHeight_spec (bot_mem_grid _ _) R (entry I (g + 1) j)).2 e
      | right j' =>
        rw [Lvl.Φ_natAdd, Lvl.Φ_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [haC s _ h hst hg, ha2 s _ h hst hg, haD s _ h hst hg]
    | right j =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [Lvl.Φ_natAdd, hi₀, agreementHeight_self_ceiling']
      exact le_gridPoint_of_mem_codeGrid (hL.Φ_mem_codeGrid hRB s)

/-! ### The structure of the next level
-/

theorem Lvl.next_S (L : Lvl I g) : L.next.S = L.nextS := rfl

theorem Lvl.next_embed_apply (L : Lvl I g) (d : Fin I.amalgam.card) :
    L.next.embed d = Fin.castAdd (cat I (g + 1)).card (L.embed d) := rfl

theorem Lvl.Good.next_lowerEmb (hL : L.Good) :
    I.amalgam.toCellScheme.IsLowerEmbedding L.next.S.toCellScheme L.next.embed :=
  (Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (cat I (g + 1)).card
      (fun i ↦ L.Φ (entry I (g + 1) i)) L.not_le).comp hL.lowerEmb

theorem Lvl.Good.next_comap_rows (hL : L.Good) :
    L.next.S.rows.comap hL.next_lowerEmb = I.amalgam.rows := by
  have h := Rows.comap_comap L.nextS.rows
    (Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (cat I (g + 1)).card
      (fun i ↦ L.Φ (entry I (g + 1) i)) L.not_le) hL.lowerEmb
  rw [Scheme.comap_rows_castAdd, hL.comap_rows] at h
  exact h.symm

theorem Lvl.Good.next_scope_embed (hL : L.Good) (d : Fin I.amalgam.card) :
    L.next.S.toCellScheme.scope (L.next.embed d) = I.amalgam.toCellScheme.scope d :=
  (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans (hL.scope_embed d)

theorem Lvl.Good.next_mem_range (hL : L.Good) (z : Fin L.next.S.card)
    (hz : L.next.S.toCellScheme.scope z ≠ univ) : z ∈ Set.range L.next.embed := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  | left e =>
    have hz' : L.S.toCellScheme.scope e ≠ univ := by
      have := (Scheme.appendFullCellsScheme_scope_castAdd L.S (g + 1) (cat I (g + 1)).card e)
      exact fun h ↦ hz (this.trans h)
    obtain ⟨d, rfl⟩ := hL.mem_range e hz'
    exact ⟨d, rfl⟩

theorem Lvl.Good.next_wf (hL : L.Good) (hg : g + 1 ≤ m + 2) : L.next.S.IsWellFormed :=
  Scheme.isWellFormed_appendFullCells (M := (cat I (g + 1)).card)
    (r := fun i ↦ L.Φ (entry I (g + 1) i)) (h := L.not_le) hL.wf (by omega) hg

theorem Lvl.Good.next_coded (hL : L.Good) : L.next.S.IsCoded :=
  Scheme.isCoded_appendFullCells (h := L.not_le) hL.coded fun i d ↦
    lt_omega0_sq_of_mem_codeGrid (hL.Φ_mem_codeGrid (mem_codeGrid_of_mem_cat (entry_mem i)) d)

theorem Lvl.Good.next_consistent (hL : L.Good) : L.next.S.rows.IsConsistent := by
  -- The scheme of the next level is the next scheme, by definition.
  change L.nextS.rows.IsConsistent
  intro s
  induction s using Fin.addCases with
  | right i =>
    have hu := Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) (cat I (g + 1)).card i
    have h := hL.isLawfulBelow_Φ (entry_mem (k := g + 1) i)
    -- The graded index of the new cell, in the next scheme.
    change L.nextS.rows.IsLawfulBelow (L.nextS.toCellScheme.gradedIndex (Fin.natAdd _ i))
      (L.nextS.rows.row (Fin.natAdd _ i))
    rw [Scheme.appendFullCells_row_natAdd_eq]
    rw [show L.nextS.toCellScheme.gradedIndex (Fin.natAdd _ i) =
      ((univ : Finset (Fin (m + 2))), g + 1) from hu]
    exact h
  | left s =>
    have hφ := Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (cat I (g + 1)).card
      (fun i ↦ L.Φ (entry I (g + 1) i)) L.not_le
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [Scheme.comap_rows_castAdd]
    convert hL.consistent s using 1
    funext t
    exact congrArg (fun R : L.S.toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd

/-- **Lifts below a pair not above `(univ, g + 1)`** are those of the level. -/
theorem Lvl.cappedLift_nextS_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ Y) :
    L.nextS.rows.CappedLift hXY ↔ L.S.rows.CappedLift hXY :=
  Scheme.cappedLift_appendFullCells_iff hXY hY

/-! ### Extension from the boundary through the next layer
-/

theorem Lvl.Good.Φ_old (hL : L.Good) (R : Prof I) (d : Fin I.amalgam.card) :
    L.Φ R (Fin.castAdd _ (L.embed d)) = R d := by
  rw [Lvl.Φ_castAdd, hL.literal]

/-- The old labels of a labelling of the next scheme up to the grade `g + 1`, a profile above. -/
noncomputable def Lvl.oldLabels (L : Lvl I g) (w : Fin L.nextS.card → Label.{u}) (P : Prof I) :
    Prof I := fun d ↦
  if I.amalgam.toCellScheme.grade d ≤ g + 1 then w (Fin.castAdd _ (L.embed d)) else P d

theorem Lvl.oldLabels_of_le {w : Fin L.nextS.card → Label.{u}} {P : Prof I}
    {d : Fin I.amalgam.card} (hd : I.amalgam.toCellScheme.grade d ≤ g + 1) :
    L.oldLabels w P d = w (Fin.castAdd _ (L.embed d)) := by
  unfold Lvl.oldLabels; exact ite_eq_left hd

theorem Lvl.Good.isLawfulBelow_oldLabels (hL : L.Good) {x : Fin (m + 2)}
    {w : Fin L.nextS.card → Label.{u}} (P : Prof I)
    (hw : L.nextS.rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ w z) :
    I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ L.oldLabels w P d := by
  have h1 := (L.isLawfulBelow_nextS_iff fun h ↦ Seed.ne_univ_erase x
    (univ_subset_iff.mp h.1)).mp hw
  have h2 := (hL.isLawfulBelow_old_iff (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
    (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
  exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase x, g + 1))
    fun d hd ↦ (Lvl.oldLabels_of_le hd.2).symm).mp h2

/-- A cell of the next scheme of scope other than the ground set below `(univ, g + 1)` is an old
cell of grade at most `g + 1`. -/
theorem Lvl.Good.exists_old (hL : L.Good) {z : Fin L.nextS.card}
    (hz : z ∈ L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1))
    (hne : L.nextS.toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧ z = Fin.castAdd _ (L.embed d) := by
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hne
  | left e =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hne
    obtain ⟨d, rfl⟩ := hL.mem_range e hne
    refine ⟨d, ?_, rfl⟩
    have := hz.2
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hL.gradedIndex_embed] at this
    exact this

/-- **Extension from the boundary along the row labelling of a profile, at a positive cap
self-visible and short at `g + 1`**: the row labelling of the orbit code `Q` of the old labels, read
by their orbit decoder at the cap; it keeps the cap because the section of `Q` is readable for `Q`
(`Lvl.Good.readable`) and agrees with that of the profile capped at the cap (`Lvl.Good.capAgree`).
-/
theorem Lvl.Good.exists_extension (hL : L.Good) {P : Prof I} (hP : P ∈ cat I (g + 1))
    {h : Label.{u}} (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h) (hb : h ≠ ⊥)
    {w : Fin L.nextS.card → Label.{u}}
    (hwC : L.nextS.rows.IsLawfulBelow (coatC, g + 1) fun z ↦ w z)
    (hwD : L.nextS.rows.IsLawfulBelow (coatD, g + 1) fun z ↦ w z)
    (hwP : ∀ d : Fin I.amalgam.card, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      min (w (Fin.castAdd _ (L.embed d))) h = min (P d) h) :
    ∃ r : L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      L.nextS.rows.IsLawfulBelow (univ, g + 1) r ∧
      (∀ z, L.nextS.toCellScheme.scope z.1 ≠ univ → r z = w z) ∧
      ∀ z, min (r z) h = min (L.Φ P z) h := by
  classical
  set W := L.oldLabels w P with hW
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P d) h := by
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
    · rw [hW, Lvl.oldLabels_of_le hd]; exact hwP d hd
    · rw [hW, Lvl.oldLabels, ite_eq_right hd]
  set Q : Prof I := orbitCode (g + 1) W with hQ
  have hPo := (mem_cat.mp hP).2
  have hQP (d : Fin I.amalgam.card) : min (Q d) h = min (P d) h :=
    min_orbitCode_eq hh hs hPo hWP d
  have hQW (d : Fin I.amalgam.card) : min (Q d) h = min (W d) h := (hQP d).trans (hWP d).symm
  have hQ3 : Q ∈ cat I (g + 1) := mem_cat.mpr
    ⟨⟨(hL.isLawfulBelow_oldLabels P hwC).orbitCode fun d ↦ d.2.2,
      (hL.isLawfulBelow_oldLabels P hwD).orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hQB := mem_codeGrid_of_mem_cat hQ3
  have hag (z : L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      min (orbitDecoder (g + 1) W h (L.Φ Q z)) h = min (L.Φ P z) h := by
    obtain ⟨z, -⟩ := z
    induction z using Fin.addCases with
    | left e =>
      rw [min_orbitDecoder_eq_of_isReadableAt hh hQW (by
          rw [Lvl.Φ_castAdd]; exact hL.readable Q orbitCode_orbitCode hQB e),
        Lvl.Φ_castAdd, Lvl.Φ_castAdd]
      exact hL.capAgree Q P hQB h hh hs hQP e
    | right j =>
      rw [Lvl.Φ_natAdd, Lvl.Φ_natAdd,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs
        (fun d ↦ ⟨hQB d, mem_codeGrid_of_mem_cat hP d⟩) hQP _
  refine ⟨fun z ↦ orbitDecoder (g + 1) W h (L.Φ Q z),
    (hL.isLawfulBelow_Φ hQ3).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder hh hb) (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun z hz ↦ ?_,
    hag⟩
  obtain ⟨d, hd, hdz⟩ := hL.exists_old z.2 hz
  -- The decoded row labelling at the old cell `z`.
  change orbitDecoder (g + 1) W h (L.Φ Q z.1) = w z.1
  rw [hdz, hL.Φ_old, orbitDecoder_orbitCode hQW d, hW, Lvl.oldLabels_of_le hd]

/-- **Extension from the boundary at the cap `⊥`**, through the next layer. -/
theorem Lvl.Good.exists_extension_bot (hL : L.Good) {w : Fin L.nextS.card → Label.{u}}
    (hwC : L.nextS.rows.IsLawfulBelow (coatC, g + 1) fun z ↦ w z)
    (hwD : L.nextS.rows.IsLawfulBelow (coatD, g + 1) fun z ↦ w z) :
    ∃ r : L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      L.nextS.rows.IsLawfulBelow (univ, g + 1) r ∧
      ∀ z, L.nextS.toCellScheme.scope z.1 ≠ univ → r z = w z := by
  set W := L.oldLabels w (fun _ ↦ ⊥) with hW
  set Q : Prof I := orbitCode (g + 1) W with hQ
  have hQ3 : Q ∈ cat I (g + 1) := mem_cat.mpr
    ⟨⟨(hL.isLawfulBelow_oldLabels _ hwC).orbitCode fun d ↦ d.2.2,
      (hL.isLawfulBelow_oldLabels _ hwD).orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode⟩
  have hQW (d : Fin I.amalgam.card) :
      min (Q d) (gridPoint (g + 1) 0) = min (W d) (gridPoint (g + 1) 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder (g + 1) W (gridPoint (g + 1) 0) (L.Φ Q z),
    (hL.isLawfulBelow_Φ hQ3).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint _ 0) (gridPoint_ne_bot _ 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot _ 0)), fun z hz ↦ ?_⟩
  obtain ⟨d, hd, hdz⟩ := hL.exists_old z.2 hz
  -- The decoded row labelling at the old cell `z`.
  change orbitDecoder (g + 1) W (gridPoint (g + 1) 0) (L.Φ Q z.1) = w z.1
  rw [hdz, hL.Φ_old, orbitDecoder_orbitCode hQW d, hW, Lvl.oldLabels_of_le hd]

/-! ### The lift at the grade `g + 1`
-/

/-- The common face of the two coatoms is the face of the amalgam on `m` points. -/
theorem inter_props {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y) :
    univ.erase x ∩ univ.erase y ∈ I.amalgam.toCellScheme.faces ∧
      #(univ.erase x ∩ univ.erase y) = m := by
  have heq : univ.erase x ∩ univ.erase y =
      (univ.erase (Fin.last (m + 1))).erase (Fin.castSucc (Fin.last m)) := by
    rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext z
      simp only [mem_inter, mem_erase, mem_univ, and_true]
      exact and_comm
    · ext z
      simp only [mem_inter, mem_erase, mem_univ, and_true]
  rw [heq]
  refine ⟨I.commonFace_mem_faces, ?_⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨Seed.last_ne_castSucc.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- Lawfulness below the two coatoms, in either order. -/
theorem lawful_pair {ι : Type*} {D : CellScheme ι (Fin (m + 2))} {R : D.Rows.{u}} {k : ℕ}
    {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y) {w : ι → Label.{u}}
    (hwx : R.IsLawfulBelow (univ.erase x, k) fun z ↦ w z)
    (hwy : R.IsLawfulBelow (univ.erase y, k) fun z ↦ w z) :
    R.IsLawfulBelow (coatC, k) (fun z ↦ w z) ∧ R.IsLawfulBelow (coatD, k) fun z ↦ w z := by
  rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hwx, hwy⟩, ⟨hwy, hwx⟩]

/-- A profile lawful on the grade-`k` cut is lawful below either coatom. -/
theorem IsCutLawful.erase {k : ℕ} {P : Prof I} (hP : IsCutLawful I k P) {y : Fin (m + 2)}
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) :
    I.amalgam.rows.IsLawfulBelow (univ.erase y, k) fun d ↦ P d := by
  simp only [Pts, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  exacts [hP.1, hP.2]

/-- **The lift within the other coatom from the common face**, at a grade `0 < k ≤ m`: a profile
`f` lawful below a coatom `(C, k)`, agreeing below it with a profile `P` lawful on the cut capped at
`h` (self-visible at `k`), agrees below `(C, k)` with a profile lawful on the cut that agrees with
`P` capped at `h` everywhere.  The other coatom `D` is filled by the capped lift of the amalgam from
`(C ∩ D, k)` to `(D, k)` at the ambient `P`. -/
theorem exists_isCutLawful_of_coatom {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {h : Label.{u}} (hh : IsSelfVisible k h)
    {P : Prof I} (hP : IsCutLawful I k P) {f : Prof I}
    (hf : I.amalgam.rows.IsLawfulBelow (univ.erase x, k) fun d ↦ f d)
    (hfP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), min (f d) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I k W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, k), W d = f d) ∧
      ∀ d, min (W d) h = min (P d) h := by
  classical
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hx hy hxy
  have hXf : ((univ.erase x ∩ univ.erase y, k) : Finset (Fin (m + 2)) × ℕ) ∈
      I.amalgam.toCellScheme.gradedFaces := ⟨hOf, hk, by simp only; rw [hOcard]; exact hkm⟩
  have hYf : ((univ.erase y, k) : Finset (Fin (m + 2)) × ℕ) ∈
      I.amalgam.toCellScheme.gradedFaces :=
    ⟨I.erase_mem_faces hy, hk, by simp only; rw [Seed.card_erase]; omega⟩
  have hXY : ((univ.erase x ∩ univ.erase y, k) : Finset (Fin (m + 2)) × ℕ) ≤
      (univ.erase y, k) := ⟨inter_subset_right, le_rfl⟩
  have hXC : ((univ.erase x ∩ univ.erase y, k) : Finset (Fin (m + 2)) × ℕ) ≤
      (univ.erase x, k) := ⟨inter_subset_left, le_rfl⟩
  obtain ⟨v, hv, hvP, hvf⟩ := (Rows.cappedLift_iff_forall_exists hXY).mp
    (I.isBountiful hXf hYf hXY) h hh (fun d ↦ f d) (fun d ↦ P d)
    (hf.mono (X := (univ.erase x ∩ univ.erase y, k)) hXC) (hP.erase hy)
    fun d ↦ (hfP d.1 (CellScheme.below_mono _ hXC d.2)).symm
  set W : Prof I := fun d ↦
    if d ∈ I.amalgam.toCellScheme.below (univ.erase x, k) then f d
    else if hD : d ∈ I.amalgam.toCellScheme.below (univ.erase y, k) then v ⟨d, hD⟩ else P d
    with hW
  have hWC (d) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase x, k)) : W d = f d :=
    ite_eq_left hd
  have hWD (d) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase y, k)) : W d = v ⟨d, hd⟩ := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (univ.erase x, k)
    · rw [hWC d hdC]
      exact (hvf ⟨d, ⟨subset_inter hdC.1 hd.1, hd.2⟩⟩).symm
    · rw [hW]
      simp only [hdC, hd, ite_false, dite_true]
  have hlC : I.amalgam.rows.IsLawfulBelow (univ.erase x, k) fun d ↦ W d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hWC d hd).symm).mp hf
  have hlD : I.amalgam.rows.IsLawfulBelow (univ.erase y, k) fun d ↦ W d := by
    convert hv using 1
    exact funext fun d ↦ hWD d d.2
  refine ⟨W, lawful_pair hx hy hxy hlC hlD, hWC, fun d ↦ ?_⟩
  by_cases hdC : d ∈ I.amalgam.toCellScheme.below (univ.erase x, k)
  · rw [hWC d hdC]; exact hfP d hdC
  by_cases hdD : d ∈ I.amalgam.toCellScheme.below (univ.erase y, k)
  · rw [hWD d hdD]; exact hvP ⟨d, hdD⟩
  · rw [hW]
    simp only [hdC, hdD, ite_false, dite_false]

/-- A cell of the next scheme of graded index `(univ, g + 1)` is a cell of the new layer. -/
theorem Lvl.exists_natAdd_eq (L : Lvl I g) {u : Fin L.nextS.card}
    (hu : L.nextS.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, Fin.natAdd _ i = u := by
  by_cases hlt : (u : ℕ) < L.S.card
  · refine absurd ?_ (L.not_le ⟨u, hlt⟩)
    rw [← Scheme.appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < L.S.card + (cat I (g + 1)).card := u.2
    exact ⟨⟨u - L.S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- **The capped lift at the grade `g + 1`, from either coatom**, in the next scheme, for
`g + 1 ≤ m`: the one-grade lift `CellScheme.Rows.cappedLift_of_boundaries_short` with the lift at
the grade `g` of the level, the boundary lifts of the amalgam through the common face, the extension
from the boundary at `⊥` and at the caps self-visible and short at `g + 1`
(`Lvl.Good.exists_extension`), and the serving cells at `(univ, g + 1)`. -/
theorem Lvl.Good.cappedLift_next (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    L.nextS.rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hx hy hxy
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hnot (z : Fin (m + 2)) : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ (univ.erase z, g + 1) :=
    fun h ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h.1)
  have hlift : L.nextS.rows.CappedLift (X := (univ.erase x, g))
      (Y := ((univ : Finset (Fin (m + 2))), g)) ⟨erase_subset _ _, le_rfl⟩ :=
    (L.cappedLift_nextS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr (hL.lift x hx g le_rfl)
  have hright : L.nextS.rows.CappedLift (X := (univ.erase x ∩ univ.erase y, g + 1))
      (Y := (univ.erase y, g + 1)) ⟨inter_subset_right, le_rfl⟩ :=
    (L.cappedLift_nextS_iff _ (hnot y)).mpr (hL.cappedLift_old
      ⟨hOf, by omega, show g + 1 ≤ #(univ.erase x ∩ univ.erase y) by omega⟩
      ⟨I.erase_mem_faces hy, by omega, show g + 1 ≤ #(univ.erase y) by rw [hcard]; omega⟩
      (Seed.ne_univ_erase y) _)
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq (univ.erase x, g + 1)
    ⟨I.erase_mem_faces hx, by omega, show g + 1 ≤ #(univ.erase x) by rw [hcard]; omega⟩
    (Seed.ne_univ_erase x)
  obtain ⟨i₀, -⟩ := exists_entry_eq (bot_mem_cat (I := I) (g + 1))
  have hscope {z : Fin L.nextS.card} (hz : z ∈ L.nextS.toCellScheme.below (univ.erase x, g + 1) ∨
      z ∈ L.nextS.toCellScheme.below (univ.erase y, g + 1)) :
      L.nextS.toCellScheme.scope z ≠ univ := fun he ↦ hz.elim
    (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp (he.ge.trans h.1)))
    fun h ↦ Seed.ne_univ_erase y (univ_subset_iff.mp (he.ge.trans h.1))
  have hbot : L.nextS.rows.ExtendsFromBoundary (univ.erase x, g + 1) (univ.erase y, g + 1)
      ((univ : Finset (Fin (m + 2))), g + 1) ⊥ fun _ ↦ ⊥ := by
    intro w hwU hwV _
    obtain ⟨hwC, hwD⟩ := lawful_pair hx hy hxy hwU hwV
    obtain ⟨r, hr, hrw⟩ := hL.exists_extension_bot hwC hwD
    exact ⟨r, hr, fun d hd ↦ hrw d (hscope hd), fun _ ↦ by simp⟩
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := g)
    (U₀ := (univ.erase x, g + 1)) (V₀ := (univ.erase y, g + 1))
    (O₀ := (univ.erase x ∩ univ.erase y, g + 1))
    (U := (univ.erase x, g + 1)) (V := (univ.erase y, g + 1))
    (O := (univ.erase x ∩ univ.erase y, g + 1)) (erase_subset _ _)
    ⟨Fin.castAdd _ (L.embed c), by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hL.gradedIndex_embed, hc]⟩ hlift
    le_rfl ⟨inter_subset_left, le_rfl⟩ ⟨inter_subset_right, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
    ⟨subset_univ _, le_rfl⟩ (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩) (Rows.cappedLift_refl _)
    hright hbot le_rfl ⟨inter_subset_left, le_rfl⟩ ⟨inter_subset_right, le_rfl⟩
    ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
    (fun d h1 h2 ↦ ⟨subset_inter h1.1 h2.1, h1.2⟩) (Rows.cappedLift_refl _) hright
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  obtain ⟨i, rfl⟩ := L.exists_natAdd_eq hu
  have hrowB (d : L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      L.nextS.rows.rowBelow _ hu d = L.Φ (entry I (g + 1) i) d :=
    Scheme.appendFullCells_row_natAdd i _
  have hmem := hL.Φ_mem_codeGrid (mem_codeGrid_of_mem_cat (entry_mem (k := g + 1) i))
  refine ⟨hL.next_consistent _, fun d ↦ ?_, fun d ↦ ?_, fun h hh hs hb ↦ ?_⟩
  · rw [hrowB]; exact isShort_of_mem_codeGrid (hmem _)
  · rw [hrowB]; exact ne_top_of_mem_codeGrid (hmem _)
  · intro w hwU hwV hwS
    obtain ⟨hwC, hwD⟩ := lawful_pair hx hy hxy hwU hwV
    have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ g + 1) :
        min (w (Fin.castAdd _ (L.embed d))) h = min (entry I (g + 1) i d) h := by
      have hm : Fin.castAdd (cat I (g + 1)).card (L.embed d) ∈
          L.nextS.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
        rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          hL.gradedIndex_embed]
        exact ⟨subset_univ _, hd⟩
      have hbd : Fin.castAdd (cat I (g + 1)).card (L.embed d) ∈
            L.nextS.toCellScheme.below (univ.erase x, g + 1) ∨
          Fin.castAdd (cat I (g + 1)).card (L.embed d) ∈
            L.nextS.toCellScheme.below (univ.erase y, g + 1) := by
        simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
          hL.gradedIndex_embed]
        rcases I.scope_subset_or hx hy hxy d with h' | h'
        exacts [.inl ⟨h', hd⟩, .inr ⟨h', hd⟩]
      have h1 := hwS ⟨_, hm⟩ hbd
      rwa [hrowB, hL.Φ_old] at h1
    obtain ⟨r, hr, hrw, hrc⟩ := hL.exists_extension (entry_mem (k := g + 1) i) hh hs hb.ne' hwC
      hwD hwP
    refine ⟨r, hr, fun d hd ↦ hrw d (hscope hd), fun d ↦ ?_⟩
    rw [hrowB]
    exact hrc d

/-! ### The section operator of the next level
-/

theorem hat_of_le {k : ℕ} {P : Prof I} {d : Fin I.amalgam.card}
    (hd : I.amalgam.toCellScheme.grade d ≤ k) : hat I k P d = P d :=
  CellScheme.splice_of_le hd

theorem hat_of_lt {k : ℕ} {P : Prof I} {d : Fin I.amalgam.card}
    (hd : k < I.amalgam.toCellScheme.grade d) : hat I k P d = ⊥ :=
  CellScheme.splice_of_lt hd

theorem isCutLawful_hat {k : ℕ} {P : Prof I} (hP : IsCutLawful I k P) :
    IsCutLawful I k (hat I k P) :=
  ⟨(Rows.isLawfulBelow_congr fun _ hd ↦ (hat_of_le hd.2).symm).mp hP.1,
    (Rows.isLawfulBelow_congr fun _ hd ↦ (hat_of_le hd.2).symm).mp hP.2⟩

theorem hat_mem_codeGrid {k K B : ℕ} {P : Prof I} (hP : ∀ d, P d ∈ codeGrid K B)
    (d : Fin I.amalgam.card) : hat I k P d ∈ codeGrid K B := by
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ k
  · rw [hat_of_le hd]; exact hP d
  · rw [hat_of_lt (_root_.not_le.mp hd)]; exact mem_insert_self _ _

theorem min_hat_eq {k : ℕ} {P P' : Prof I} {h : Label.{u}} (hag : ∀ d, min (P d) h = min (P' d) h)
    (d : Fin I.amalgam.card) : min (hat I k P d) h = min (hat I k P' d) h := by
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ k
  · rw [hat_of_le hd, hat_of_le hd]; exact hag d
  · rw [hat_of_lt (_root_.not_le.mp hd), hat_of_lt (_root_.not_le.mp hd)]

/-- The codes lie in the code grid of the bound. -/
theorem code_mem_codeGrid (k : ℕ) (P : Prof I) (d : Fin I.amalgam.card) :
    code k P d ∈ codeGrid k (bound I) :=
  codeGrid_mono (B := 2 * I.amalgam.card) (by simp only [bound]; omega)
    (orbitMap_mem_codeGrid (by simp) _)

/-- A cell of the next scheme of grade above `g + 1` is an old cell of the level. -/
theorem Lvl.Good.exists_old_of_lt (hL : L.Good) {z : Fin (L.S.card + (cat I (g + 1)).card)}
    (hz : ¬ (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1) :
    ∃ d, z = Fin.castAdd _ (L.embed d) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le hz
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd] at hz
    obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (by omega : g < L.S.toCellScheme.grade e)
    exact ⟨d, rfl⟩

theorem Lvl.nextσ_of_le {P : Prof I} {z : Fin (L.S.card + (cat I (g + 1)).card)}
    (hz : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1) :
    L.nextσ P z =
      upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P) (L.Φ (code (g + 1) P) z) := by
  unfold Lvl.nextσ; exact ite_eq_left hz

theorem Lvl.Good.nextσ_old_of_lt (hL : L.Good) {P : Prof I} {d : Fin I.amalgam.card}
    (hd : ¬ (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade
      (Fin.castAdd _ (L.embed d)) ≤ g + 1) :
    L.nextσ P (Fin.castAdd _ (L.embed d)) = P d := by
  unfold Lvl.nextσ
  rw [ite_eq_right hd, Fin.append_left, hL.literal]

/-- **The next section is literal.** -/
theorem Lvl.Good.next_literal (hL : L.Good) (P : Prof I) (d : Fin I.amalgam.card) :
    L.next.σ P (L.next.embed d) = P d := by
  -- The section and the old cells of the next level, by definition.
  change L.nextσ P (Fin.castAdd _ (L.embed d)) = P d
  by_cases hd : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade
      (Fin.castAdd _ (L.embed d)) ≤ g + 1
  · rw [L.nextσ_of_le hd, hL.Φ_old, upperDecoderAt_orbitCode, hat_of_le]
    rw [Scheme.appendFullCellsScheme_grade_castAdd, hL.lowerEmb.grade_eq] at hd
    exact hd
  · exact hL.nextσ_old_of_lt hd

/-- **The next section is lawful.** -/
theorem Lvl.Good.next_lawful (hL : L.Good) (P : Prof I) (hP : IsCutLawful I (g + 1) P) :
    L.next.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1)
      fun z ↦ L.next.σ P z := by
  have hQ : code (g + 1) P ∈ cat I (g + 1) := by
    obtain ⟨hC, hD⟩ := isCutLawful_hat hP
    exact mem_cat.mpr ⟨⟨hC.orbitCode fun d ↦ d.2.2, hD.orbitCode fun d ↦ d.2.2⟩,
      orbitCode_orbitCode⟩
  have h := (hL.isLawfulBelow_Φ hQ).map_of_apply_eq_bot (fun z ↦ z.2.2)
    (isWitness_upperDecoderAt (w := hat I (g + 1) P) (B := bound I) (K := g + 2) (by omega))
    (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
  refine (Rows.isLawfulBelow_congr (R := L.nextS.rows)
    (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.Φ (code (g + 1) P) z)) (w' := L.nextσ P) fun z hz ↦ ?_).mp h
  exact (L.nextσ_of_le hz.2).symm

/-- **The next section takes values in the code grid at `g + 2`.** -/
theorem Lvl.Good.next_mem (hL : L.Good) (P : Prof I)
    (hP : ∀ d, P d ∈ codeGrid (g + 1 + 1) (bound I)) (z : Fin L.next.S.card) :
    L.next.σ P z ∈ codeGrid (g + 1 + 1) (bound I) := by
  -- The section of the next level, by definition.
  change L.nextσ P z ∈ _
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1
  · rw [L.nextσ_of_le hz]
    exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hat_mem_codeGrid hP)
      (hL.Φ_mem_codeGrid (code_mem_codeGrid _ _) z)
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt hz
    rw [hL.nextσ_old_of_lt hz]
    exact hP d

/-- **The next section agrees capped at every cap self-visible and short at `g + 2`**: through
`Label.min_upperDecoderAt_comp_eq`, the row labellings of codes agreeing capped at a cap
self-visible and short at `g + 1` agreeing capped at it (`Lvl.Good.capAgree`, the ultrametric
inequality). -/
theorem Lvl.Good.next_capAgree (hL : L.Good) (P P' : Prof I)
    (hP : ∀ d, P d ∈ codeGrid (g + 1 + 1) (bound I)) (h : Label.{u})
    (hh : IsSelfVisible (g + 1 + 1) h) (hs : IsShort (g + 1 + 1) h)
    (hag : ∀ d, min (P d) h = min (P' d) h) (z : Fin L.next.S.card) :
    min (L.next.σ P z) h = min (L.next.σ P' z) h := by
  -- The section of the next level, by definition.
  change min (L.nextσ P z) h = min (L.nextσ P' z) h
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1
  · rw [L.nextσ_of_le hz, L.nextσ_of_le hz]
    refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
      (fun d ↦ le_gridPoint_of_mem_codeGrid (hat_mem_codeGrid hP d)) (min_hat_eq hag) L.Φ
      (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
    have hcB (d : Fin I.amalgam.card) : c d ∈ codeGrid (g + 1) (bound I) :=
      codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc d)
    have hcB' (d : Fin I.amalgam.card) : c' d ∈ codeGrid (g + 1) (bound I) :=
      codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc' d)
    induction z using Fin.addCases with
    | left e =>
      rw [Lvl.Φ_castAdd, Lvl.Φ_castAdd]
      exact hL.capAgree c c' hcB Γ hΓv hΓs hcc e
    | right i =>
      rw [Lvl.Φ_natAdd, Lvl.Φ_natAdd]
      exact min_agreementHeight_eq_of_isShort hΓv hΓs (fun d ↦ ⟨hcB d, hcB' d⟩) hcc _
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt hz
    rw [hL.nextσ_old_of_lt hz, hL.nextσ_old_of_lt hz]
    exact hag d

/-- **The next section is readable at `g + 2`** for the orbit-canonical profiles. -/
theorem Lvl.Good.next_readable (hL : L.Good) (Q : Prof I) (hQ : orbitCode (g + 1 + 1) Q = Q)
    (hQB : ∀ d, Q d ∈ codeGrid (g + 1 + 1) (bound I)) (z : Fin L.next.S.card) :
    IsReadableAt (g + 1 + 1) Q (L.next.σ Q z) := by
  -- The section of the next level, by definition.
  change IsReadableAt (g + 1 + 1) Q (L.nextσ Q z)
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1
  · rw [L.nextσ_of_le hz]
    refine isReadableAt_upperDecoderAt_of_mem hQ (by omega) (hat_mem_codeGrid hQB) (fun d ↦ ?_)
      (hL.Φ_mem_codeGrid (code_mem_codeGrid _ _) z)
    by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
    · rw [hat_of_le hd]; exact isReadableAt_apply Q d
    · rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt hz
    rw [hL.nextσ_old_of_lt hz]
    exact isReadableAt_apply Q d

/-- **The next level carries a cell at `(univ, j)` for every `0 < j ≤ g + 1`**: an old cell, or a
cell of the new layer. -/
theorem Lvl.Good.next_complete (hL : L.Good) (j : ℕ) (hj0 : 0 < j) (hj : j ≤ g + 1) :
    ∃ z, L.next.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j) := by
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · obtain ⟨e, he⟩ := hL.complete j hj0 (by omega)
    exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
  · obtain ⟨i₀, -⟩ := exists_entry_eq (bot_mem_cat (I := I) (g + 1))
    exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-- **The next level is good**, for `g + 1 ≤ m`. -/
theorem Lvl.Good.next (hL : L.Good) (hgm : g + 1 ≤ m) : L.next.Good where
  lowerEmb := hL.next_lowerEmb
  scope_embed := hL.next_scope_embed
  comap_rows := hL.next_comap_rows
  mem_range := hL.next_mem_range
  faces := hL.faces
  wf := hL.next_wf (by omega)
  coded := hL.next_coded
  consistent := hL.next_consistent
  lawful := hL.next_lawful
  mem := hL.next_mem
  literal := hL.next_literal
  capAgree := hL.next_capAgree
  readable := hL.next_readable
  lift x hx j hj := by
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (L.cappedLift_nextS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hL.lift x hx j (by omega))
    · exact hL.cappedLift_next hgm hx
  complete := hL.next_complete

/-- **Extension at the cap `⊥` below the full face**, from the two coatoms at the grade `g` of a
level: a labelling lawful below both coatoms at `g` is, off the ground set, some labelling lawful
below `(univ, g)`. -/
def Lvl.HasBotExtension (L : Lvl I g) : Prop :=
  ∀ w : Fin L.S.card → Label.{u}, L.S.rows.IsLawfulBelow (coatC, g) (fun z ↦ w z) →
    L.S.rows.IsLawfulBelow (coatD, g) (fun z ↦ w z) →
    ∃ r : L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g) → Label.{u},
      L.S.rows.IsLawfulBelow (univ, g) r ∧ ∀ z, L.S.toCellScheme.scope z.1 ≠ univ → r z = w z

/-- **The next level of a good level extends at `⊥`** (`Lvl.Good.exists_extension_bot`). -/
theorem Lvl.Good.hasBotExtension_next (hL : L.Good) : L.next.HasBotExtension :=
  fun _ hwC hwD ↦ hL.exists_extension_bot hwC hwD

end Step

/-- **Every level up to the grade `m` is good**, for `m ≥ 2`. -/
theorem lvl_good (hm : 2 ≤ m) : (j : ℕ) → j + 2 ≤ m → (lvl I j).Good
  | 0, _ => base_good (by omega)
  | j + 1, hj => (lvl_good hm j (by omega)).next (by omega)

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Extension.TowerCatalogueLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.ProfileTower

/-!
# A catalogue layer over a level of the profile tower

Roadmap, Layer 3 (the controllers of the growth and LOW constructions over the lower full-scope
layers).

Over a level `L` of the profile tower at the grade `g` (`ProfileTower.Lvl`,
`VaughtConjecture.Extension.ProfileTower`), with a seed of two coatoms whose amalgam carries the
private context and the donor, this file appends the controllers at the grade `g + 1` for a
catalogue cut out by an arbitrary **predicate** `A` on profiles with a cutoff
(`ProfileTower.CProf`: labellings of the amalgam cells and one more field).

* **The catalogue of `A`** (`ProfileTower.predCat I k A`): the profiles with values in the code
  grid, amalgam part lawful on the grade-`k` cut and orbit-canonical, satisfying `A`.
* **The catalogue layer** (`ProfileTower.Lvl.catS`): one controller of scope `univ` and grade
  `g + 1` per profile, its row the section of the amalgam part and the agreement heights, cutoff
  included; lawful rows (`ProfileTower.Lvl.Good.isLawfulBelow_Φcat`) and consistency
  (`ProfileTower.Lvl.Good.catS_consistent`) over a good level, for every predicate.
* **Extension through the controllers** (`ProfileTower.Lvl.Good.exists_extension_cat`,
  `ProfileTower.Lvl.Good.exists_extension_cat_bot`).
* **The capped lift from a coatom** (`ProfileTower.Lvl.Good.cappedLift_catS`,
  `ProfileTower.Lvl.Good.cappedLift_catS_of_catStep`): when every profile with cutoff `⊥`
  satisfies `A`, the catalogue layer over a good level lifts capped from either coatom into the
  full face at the grade `g + 1`, given **the catalogue step** (`ProfileTower.Lvl.CatStep A`):
  closure of the catalogue under capped agreement from the coatom.  This is the one open
  hypothesis; the cap `⊥` is `ProfileTower.Lvl.Good.exists_cutLawful_of_coatom`.
* **The fill of the other coatom at the grade `m + 1`**
  (`ProfileTower.exists_isCutLawful_of_coatom_succ`, for every `m`): on the amalgam, with the cap
  ball of a profile, through the lift from the common face `(C ∩ D, m)`
  (`ProfileTower.cappedLift_inter_succ`).

**Levels good on a set of profiles** (`ProfileTower.Lvl.GoodAt S`): every field of
`ProfileTower.Lvl.Good`, with lawful sections asked only for the cut-lawful profiles of `S`.  Every
statement of this file holds over such a level when the profiles of the catalogue lie in `S`
(`ProfileTower.Lvl.GoodAt.isLawfulBelow_Φcat`, `ProfileTower.Lvl.GoodAt.catS_consistent`,
`ProfileTower.Lvl.GoodAt.cappedLift_catS`, …): the lawfulness of the sections is used only at the
profiles of the catalogue.  The statements over good levels are the case `S` everything
(`ProfileTower.Lvl.Good.goodAt`).  This is the invariant above an admitted layer, where goodness on
every profile fails (`ProfileTower.Lvl.Good.not_forall_admitted`).  It is a different restriction
from goodness relative to a family of catalogues (`ProfileTower.Lvl.GoodOn`, in
`VaughtConjecture.Extension.LevelOn`), which restricts lawfulness by the code at the grade.

**Instances.**  The LOW layer is the instance with `A` the LOW clause at the cutoff (every profile
with cutoff `⊥` is inactive, so LOW); the activation layer of the growth construction is the
instance with `A` the admission of a profile by the requests on the bottom class
(`VaughtConjecture.Continuation.GrowthAdmittedStep`).  The construction and proofs are those of the
LOW layer with the clause replaced by `A`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

variable (I) in
/-- A **profile with a cutoff** over the amalgam: a labelling of the cells of the amalgam and the
cutoff. -/
abbrev CProf : Type (u + 1) := Fin I.amalgam.card ⊕ Unit → Label.{u}

/-- The amalgam part of a profile with a cutoff. -/
abbrev camal (P : CProf I) : Prof I := fun d ↦ P (Sum.inl d)

/-- The profile with a cutoff of an amalgam profile and a cutoff. -/
abbrev withCut (W : Prof I) (β : Label.{u}) : CProf I := Sum.elim W fun _ ↦ β

variable (I) in
open Classical in
/-- The **catalogue of `A`** at the grade `k`: the profiles with a cutoff with values in the code
grid with block bound `2 N + 2`, whose amalgam part is lawful on the grade-`k` cut and
orbit-canonical at `k`. -/
noncomputable def predCat (k : ℕ) (A : CProf I → Prop) : Finset (CProf I) :=
  (Fintype.piFinset fun _ ↦ codeGrid k (bound I)).filter fun P ↦
    IsCutLawful I k (camal P) ∧ orbitCode k (camal P) = camal P ∧
      A P

variable {k : ℕ} {A : CProf I → Prop}

theorem mem_predCat {P : CProf I} : P ∈ predCat I k A ↔
    (∀ f, P f ∈ codeGrid k (bound I)) ∧ IsCutLawful I k (camal P) ∧
      orbitCode k (camal P) = camal P ∧ A P := by
  classical
  simp only [predCat, Finset.mem_filter, Fintype.mem_piFinset]

/-- **The coded profile of a cut-lawful amalgam profile with a coded cutoff lies in the
catalogue exactly when it satisfies `A`.** -/
theorem mem_predCat_of {W : Prof I} (hW : IsCutLawful I k W) {β : Label.{u}}
    (hβ : β ∈ codeGrid k (bound I))
    (hlow : A (withCut (orbitCode k W) β)) :
    withCut (orbitCode k W) β ∈ predCat I k A := by
  refine mem_predCat.mpr ⟨fun f ↦ ?_, ⟨hW.1.orbitCode fun d ↦ d.2.2,
    hW.2.orbitCode fun d ↦ d.2.2⟩, orbitCode_orbitCode, hlow⟩
  rcases f with d | z
  · exact codeGrid_mono (B := 2 * I.amalgam.card) (by simp only [bound]; omega)
      (orbitMap_mem_codeGrid (w := W) (by simp) _)
  · exact hβ

/-- The bottom profile is in the catalogue of `A`: it satisfies `A` by hypothesis. -/
theorem bot_mem_predCat (hA0 : A fun _ ↦ ⊥) : (fun _ ↦ ⊥ : CProf I) ∈ predCat I k A :=
  mem_predCat.mpr ⟨fun _ ↦ mem_insert_self _ _, (bot_mem_cat k |> mem_cat.mp).1,
    funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl, hA0⟩

/-! ### The catalogue layer over a level -/

variable {g : ℕ} {L : Lvl I g}

/-! ### Levels good on a set of profiles -/

variable (S : Prof I → Prop) in
/-- A level **good on a set `S` of profiles**: every field of `ProfileTower.Lvl.Good`, with the
lawfulness of the sections asked only for the cut-lawful profiles of `S`.  A level carrying an
admitted layer is good on the admitted profiles only (`ProfileTower.Lvl.Good.not_forall_admitted`
rules out goodness on all profiles). -/
structure Lvl.GoodAt (L : Lvl I g) : Prop where
  lowerEmb : I.amalgam.toCellScheme.IsLowerEmbedding L.S.toCellScheme L.embed
  scope_embed : ∀ d, L.S.toCellScheme.scope (L.embed d) = I.amalgam.toCellScheme.scope d
  comap_rows : L.S.rows.comap lowerEmb = I.amalgam.rows
  mem_range : ∀ z, L.S.toCellScheme.scope z ≠ univ → z ∈ Set.range L.embed
  faces : L.S.toCellScheme.faces = I.amalgam.toCellScheme.faces
  wf : L.S.IsWellFormed
  coded : L.S.IsCoded
  consistent : L.S.rows.IsConsistent
  lawful : ∀ P, S P → IsCutLawful I g P →
    L.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g) fun z ↦ L.σ P z
  mem : ∀ P : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, L.σ P z ∈ codeGrid (g + 1) (bound I)
  literal : ∀ P d, L.σ P (L.embed d) = P d
  capAgree : ∀ P P' : Prof I, (∀ d, P d ∈ codeGrid (g + 1) (bound I)) → ∀ h : Label.{u},
    IsSelfVisible (g + 1) h → IsShort (g + 1) h → (∀ d, min (P d) h = min (P' d) h) →
    ∀ z, min (L.σ P z) h = min (L.σ P' z) h
  readable : ∀ Q : Prof I, orbitCode (g + 1) Q = Q → (∀ d, Q d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, IsReadableAt (g + 1) Q (L.σ Q z)
  lift : ∀ x ∈ (Pts : Finset (Fin (m + 2))), ∀ j ≤ g,
    L.S.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩
  complete : ∀ j, 0 < j → j ≤ g →
    ∃ z, L.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j)

variable {S : Prof I → Prop}

variable (S) in
/-- **Extension at the cap `⊥` below the full face on `S`**: as `ProfileTower.Lvl.HasBotExtension`,
for the labellings lawful below both coatoms whose amalgam profile lies in `S`. -/
def Lvl.HasBotExtensionOn (L : Lvl I g) : Prop :=
  ∀ w : Fin L.S.card → Label.{u}, L.S.rows.IsLawfulBelow (coatC, g) (fun z ↦ w z) →
    L.S.rows.IsLawfulBelow (coatD, g) (fun z ↦ w z) → S (fun d ↦ w (L.embed d)) →
    ∃ r : L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g) → Label.{u},
      L.S.rows.IsLawfulBelow (univ, g) r ∧ ∀ z, L.S.toCellScheme.scope z.1 ≠ univ → r z = w z

/-- A good level is good on every set of profiles. -/
theorem Lvl.Good.goodAt (hL : L.Good) (S : Prof I → Prop) : L.GoodAt S :=
  ⟨hL.lowerEmb, hL.scope_embed, hL.comap_rows, hL.mem_range, hL.faces, hL.wf, hL.coded,
    hL.consistent, fun P _ hP ↦ hL.lawful P hP, hL.mem, hL.literal, hL.capAgree, hL.readable,
    hL.lift, hL.complete⟩

/-- A level good on all profiles is good. -/
theorem Lvl.GoodAt.good (hL : L.GoodAt fun _ ↦ True) : L.Good :=
  ⟨hL.lowerEmb, hL.scope_embed, hL.comap_rows, hL.mem_range, hL.faces, hL.wf, hL.coded,
    hL.consistent, fun P hP ↦ hL.lawful P trivial hP, hL.mem, hL.literal, hL.capAgree,
    hL.readable, hL.lift, hL.complete⟩

theorem Lvl.GoodAt.gradedIndex_embed (hL : L.GoodAt S) (d : Fin I.amalgam.card) :
    L.S.toCellScheme.gradedIndex (L.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
  Prod.ext (hL.scope_embed d) (hL.lowerEmb.grade_eq d)

theorem Lvl.GoodAt.isSourcePrefix (hL : L.GoodAt S) {Y : Finset (Fin (m + 2)) × ℕ}
    (hY : Y.1 ≠ univ) : I.amalgam.toCellScheme.IsSourcePrefix L.S.toCellScheme L.embed Y :=
  ⟨hL.lowerEmb, hL.scope_embed, fun z hz ↦ hL.mem_range z fun he ↦
    hY (univ_subset_iff.mp (he ▸ (hz.1 : L.S.toCellScheme.scope z ⊆ Y.1)))⟩

theorem Lvl.GoodAt.isLawfulBelow_old_iff (hL : L.GoodAt S) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {w : Fin L.S.card → Label.{u}} :
    L.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (L.embed d)) := by
  have h := hL.isSourcePrefix hX
  rw [← h.isLawfulBelow_iff le_rfl, hL.comap_rows]
  rfl

theorem Lvl.GoodAt.cappedLift_old (hL : L.GoodAt S) {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (hY1 : Y.1 ≠ univ) (h : X ≤ Y) : L.S.rows.CappedLift h := by
  have hP := hL.isSourcePrefix hY1
  rw [← hP.cappedLift_iff h le_rfl, hL.comap_rows]
  exact I.isBountiful hX hY h

theorem Lvl.GoodAt.mem_range_of_lt (hL : L.GoodAt S) {z : Fin L.S.card}
    (hz : g < L.S.toCellScheme.grade z) : z ∈ Set.range L.embed :=
  hL.mem_range z ((L.inv z).resolve_left (by omega))

theorem Lvl.GoodAt.mem_below_cover (hL : L.GoodAt S) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset _)) (hy : y ∈ (Pts : Finset _)) (hxy : x ≠ y) (z : Fin L.S.card)
    (hz : z ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
    z ∈ L.S.toCellScheme.below (univ.erase x, g + 1) ∨
      z ∈ L.S.toCellScheme.below (univ, g) ∨ z ∈ L.S.toCellScheme.below (univ.erase y, g + 1) := by
  by_cases hzg : L.S.toCellScheme.grade z ≤ g
  · exact .inr (.inl ⟨subset_univ _, hzg⟩)
  obtain ⟨d, rfl⟩ := hL.mem_range_of_lt (_root_.not_le.mp hzg)
  have hd : I.amalgam.toCellScheme.grade d ≤ g + 1 := by
    have := hz.2
    rwa [hL.gradedIndex_embed] at this
  rcases I.scope_subset_or hx hy hxy d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, hL.gradedIndex_embed]; exact ⟨h, hd⟩

/-- The row labelling of a profile with a cutoff over a level at the grade `g`, for a finite set `C`
of profiles with a cutoff: the section of its amalgam part at the cells of the level, and the
agreement heights with the profiles of `C`, cutoff included. -/
noncomputable def Lvl.Φcat (L : Lvl I g) (C : Finset (CProf I)) (R : CProf I) :
    Fin (L.S.card + C.card) → Label.{u} :=
  Fin.append (L.σ (camal R)) fun i ↦
    agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm i).1

/-- **The catalogue layer** over a level: one controller of scope `univ` and grade `g + 1` per
profile of `C`, with its row labelling. -/
noncomputable abbrev Lvl.catS (L : Lvl I g) (C : Finset (CProf I)) : Scheme.{u} (m + 2) :=
  L.S.appendFullCells (g + 1) C.card (fun i ↦ L.Φcat C (C.equivFin.symm i).1) L.not_le

variable {C : Finset (CProf I)}

@[simp] theorem Lvl.Φcat_castAdd (R : CProf I) (e : Fin L.S.card) :
    L.Φcat C R (Fin.castAdd _ e) = L.σ (camal R) e := Fin.append_left _ _ e

@[simp] theorem Lvl.Φcat_natAdd (R : CProf I) (i : Fin C.card) :
    L.Φcat C R (Fin.natAdd _ i) =
      agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm i).1 :=
  Fin.append_right _ _ i

theorem exists_equivFin_eq {R : CProf I} (hR : R ∈ C) : ∃ i, (C.equivFin.symm i).1 = R :=
  ⟨C.equivFin ⟨R, hR⟩, by simp⟩

/-- The row labelling of a profile with values in the code grid lies in the code grid. -/
theorem Lvl.GoodAt.Φcat_mem_codeGrid (hL : L.GoodAt S) {R : CProf I}
    (hR : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (z : Fin (L.S.card + C.card)) :
    L.Φcat C R z ∈ codeGrid (g + 1) (bound I) := by
  induction z using Fin.addCases with
  | left e => rw [Lvl.Φcat_castAdd]; exact hL.mem (camal R) (fun d ↦ hR _) e
  | right i =>
    rw [Lvl.Φcat_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- Lawfulness below a pair not above `(univ, g + 1)` in the catalogue layer is lawfulness in the
level. -/
theorem Lvl.isLawfulBelow_catS_iff {X : Finset (Fin (m + 2)) × ℕ}
    (hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ X)
    {v : Fin (L.S.card + C.card) → Label.{u}} :
    (L.catS C).rows.IsLawfulBelow X (fun d ↦ v d) ↔
      L.S.rows.IsLawfulBelow X (fun d ↦ v (Fin.castAdd _ d)) :=
  Scheme.isLawfulBelow_appendFullCells_iff hX

/-- **The row labelling of a profile with a cutoff is lawful below `(univ, g + 1)`** in the
catalogue layer, for a profile of `C` with values in the code grid and amalgam part lawful on the
grade-`(g + 1)` cut. -/
theorem Lvl.GoodAt.isLawfulBelow_Φcat (hL : L.GoodAt S) {R : CProf I} (hRC : R ∈ C)
    (hRB : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (hRc : IsCutLawful I (g + 1) (camal R))
    (hRS : S (camal R)) :
    (L.catS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1) fun z ↦ L.Φcat C R z := by
  classical
  obtain ⟨hC, hD⟩ := hRc
  have hlow : (L.catS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g)
      fun z ↦ L.Φcat C R z := by
    refine (L.isLawfulBelow_catS_iff (by rintro ⟨-, h⟩; simp only at h; omega)).mpr ?_
    simpa only [Lvl.Φcat_castAdd] using hL.lawful (camal R) hRS
      ⟨hC.mono (X := (_, g)) ⟨subset_rfl, by omega⟩, hD.mono (X := (_, g)) ⟨subset_rfl, by omega⟩⟩
  have hcoat (x : Fin (m + 2))
      (hRX : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ camal R d) :
      (L.catS C).rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ L.Φcat C R z := by
    refine (L.isLawfulBelow_catS_iff fun h ↦ Seed.ne_univ_erase x
      (univ_subset_iff.mp h.1)).mpr ?_
    simp only [Lvl.Φcat_castAdd]
    rw [hL.isLawfulBelow_old_iff (Seed.ne_univ_erase x)]
    exact (Rows.isLawfulBelow_congr (w' := fun d ↦ L.σ (camal R) (L.embed d))
      fun d _ ↦ (hL.literal (camal R) d).symm).mp hRX
  have hcC := hcoat _ hC
  have hcD := hcoat _ hD
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp hlow
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp hcC
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp hcD
  have hcases {e : Fin L.S.card}
      (he : Fin.castAdd C.card e ∈
        (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      Fin.castAdd C.card e ∈ (L.catS C).toCellScheme.below (coatC, g + 1) ∨
        Fin.castAdd C.card e ∈
          (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g) ∨
        Fin.castAdd C.card e ∈ (L.catS C).toCellScheme.below (coatD, g + 1) := by
    have he' : e ∈ L.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
      have := he
      rwa [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hL.mem_below_cover (by simp) (by simp) Seed.last_ne_castSucc e he'
  obtain ⟨i₀, hi₀⟩ := exists_equivFin_eq hRC
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [hoC _ h, ho2 _ h, hoD _ h]
    | right j =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, Lvl.Φcat_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      rcases hcases hs with h | h | h
      exacts [hlC _ h, hl2 _ h, hlD _ h]
    | right j =>
      set κ := agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm j).1 with hκ
      have hκm : κ ∈ grid (g + 1) (bound I) := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible (g + 1) κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor (g + 1) κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (L.catS C).toCellScheme.grade t ≤ g + 1 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) _ j))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, Lvl.Φcat_natAdd]
      obtain ⟨t, -⟩ := t
      -- Beta-reduce the capped target at the cell `t`.
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [Lvl.Φcat_castAdd, Lvl.Φcat_castAdd]
        exact hL.capAgree (camal R) (camal (C.equivFin.symm j).1) (fun d ↦ hRB _) κ hκv
          (isShort_of_mem_grid hκm)
          (fun d ↦ (agreementHeight_spec (bot_mem_grid _ _) R (C.equivFin.symm j).1).2
            (Sum.inl d)) e
      | right j' =>
        rw [Lvl.Φcat_natAdd, Lvl.Φcat_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [haC s _ h hst hg, ha2 s _ h hst hg, haD s _ h hst hg]
    | right j =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [Lvl.Φcat_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      exact le_gridPoint_of_mem_codeGrid (hL.Φcat_mem_codeGrid hRB s)

/-- **The catalogue layer over a good level is consistent**, when every profile of `C` has values in
the code grid and amalgam part lawful on the grade-`(g + 1)` cut. -/
theorem Lvl.GoodAt.catS_consistent (hL : L.GoodAt S)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P))
    (hCS : ∀ P ∈ C, S (camal P)) :
    (L.catS C).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    have hu := Scheme.appendFullCellsScheme_gradedIndex_natAdd L.S (g + 1) C.card i
    have hm := (C.equivFin.symm i).2
    have h := hL.isLawfulBelow_Φcat hm (hCsub _ hm).1 (hCsub _ hm).2 (hCS _ hm)
    change (L.catS C).rows.IsLawfulBelow ((L.catS C).toCellScheme.gradedIndex (Fin.natAdd _ i))
      ((L.catS C).rows.row (Fin.natAdd _ i))
    rw [Scheme.appendFullCells_row_natAdd_eq]
    rw [show (L.catS C).toCellScheme.gradedIndex (Fin.natAdd _ i) =
      ((univ : Finset (Fin (m + 2))), g + 1) from hu]
    exact h
  | left s =>
    have hφ := Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) C.card
      (fun i ↦ L.Φcat C (C.equivFin.symm i).1) L.not_le
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [Scheme.comap_rows_castAdd]
    convert hL.consistent s using 1
    funext t
    exact congrArg (fun R : L.S.toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd

/-- **Lifts below a pair not above `(univ, g + 1)`** are those of the level. -/
theorem Lvl.cappedLift_catS_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ Y) :
    (L.catS C).rows.CappedLift hXY ↔ L.S.rows.CappedLift hXY :=
  Scheme.cappedLift_appendFullCells_iff hXY hY

/-- A cell of the catalogue layer of scope other than the ground set below `(univ, g + 1)` is an old
amalgam cell of grade at most `g + 1`. -/
theorem Lvl.GoodAt.exists_old_catS (hL : L.GoodAt S) {z : Fin (L.catS C).card}
    (hz : z ∈ (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1))
    (hne : (L.catS C).toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧ z = Fin.castAdd _ (L.embed d) := by
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hne
  | left e =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hne
    obtain ⟨d, rfl⟩ := hL.mem_range e hne
    refine ⟨d, ?_, rfl⟩
    have := hz.2
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hL.gradedIndex_embed] at this
    exact this

/-! ### Extension through the controllers -/

/-- **Extension through the catalogue layer at a positive cap.**  Let `P ∈ C` have values in the
code grid and an orbit-canonical amalgam part, `h` be self-visible and short at `g + 1`, `W` an
amalgam profile lawful on the grade-`(g + 1)` cut agreeing with the amalgam part of `P` capped at
`h`, and `β` a cutoff agreeing with that of `P` capped at `h`, such that the orbit code of `W` with
the cutoff `β` lies in `C`.  Then some labelling lawful below `(univ, g + 1)` in the catalogue layer
reads `W` at the amalgam cells of grade at most `g + 1` and agrees with the row of `P` capped at `h`
everywhere. -/
theorem Lvl.GoodAt.exists_extension_cat (hL : L.GoodAt S)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P))
    (hCS : ∀ P ∈ C, S (camal P))
    {P : CProf I} (hP : P ∈ C) (hPo : orbitCode (g + 1) (camal P) = camal P) {h : Label.{u}}
    (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h) (hb : h ≠ ⊥) {W : Prof I}
    (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h) {β : Label.{u}}
    (hβ : min β h = min (P (Sum.inr ())) h) (hQC : withCut (orbitCode (g + 1) W) β ∈ C) :
    ∃ q : (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.catS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d) ∧
      ∀ z, min (q z) h = min (L.Φcat C P z) h := by
  set Q : CProf I := withCut (orbitCode (g + 1) W) β with hQ
  have hQa : camal Q = orbitCode (g + 1) W := rfl
  have hQP (f : Fin I.amalgam.card ⊕ Unit) : min (Q f) h = min (P f) h := by
    rcases f with d | z
    · exact min_orbitCode_eq hh hs hPo hWP d
    · exact hβ
  have hQW (d : Fin I.amalgam.card) : min (orbitCode (g + 1) W d) h = min (W d) h :=
    (hQP (Sum.inl d)).trans (hWP d).symm
  obtain ⟨hQB, hQc⟩ := hCsub Q hQC
  obtain ⟨hPB, -⟩ := hCsub P hP
  have hag (z : (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      min (orbitDecoder (g + 1) W h (L.Φcat C Q z)) h = min (L.Φcat C P z) h := by
    obtain ⟨z, -⟩ := z
    induction z using Fin.addCases with
    | left e =>
      rw [min_orbitDecoder_eq_of_isReadableAt hh hQW (by
          rw [Lvl.Φcat_castAdd, hQa]
          exact hL.readable _ orbitCode_orbitCode (fun d ↦ hQB (Sum.inl d)) e),
        Lvl.Φcat_castAdd, Lvl.Φcat_castAdd]
      exact hL.capAgree (camal Q) (camal P) (fun d ↦ hQB _) h hh hs (fun d ↦ hQP _) e
    | right j =>
      rw [Lvl.Φcat_natAdd, Lvl.Φcat_natAdd,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs (fun f ↦ ⟨hQB f, hPB f⟩) hQP _
  refine ⟨fun z ↦ orbitDecoder (g + 1) W h (L.Φcat C Q z),
    (hL.isLawfulBelow_Φcat hQC hQB hQc (hCS _ hQC)).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder hh hb) (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun d hd ↦ ?_,
    hag⟩
  change orbitDecoder (g + 1) W h (L.Φcat C Q (Fin.castAdd _ (L.embed d))) = W d
  rw [Lvl.Φcat_castAdd, hL.literal, hQa, orbitDecoder_orbitCode hQW d]

/-- **Extension through the catalogue layer at the cap `⊥`**: an amalgam profile lawful on the
grade-`(g + 1)` cut whose orbit code with the cutoff `⊥` lies in `C` extends to a labelling lawful
below `(univ, g + 1)` reading it at the amalgam cells of grade at most `g + 1`. -/
theorem Lvl.GoodAt.exists_extension_cat_bot (hL : L.GoodAt S)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P))
    (hCS : ∀ P ∈ C, S (camal P))
    {W : Prof I} (hQC : withCut (orbitCode (g + 1) W) ⊥ ∈ C) :
    ∃ q : (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.catS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d := by
  set Q : CProf I := withCut (orbitCode (g + 1) W) ⊥ with hQ
  have hQa : camal Q = orbitCode (g + 1) W := rfl
  obtain ⟨hQB, hQc⟩ := hCsub Q hQC
  have hQW (d : Fin I.amalgam.card) :
      min (orbitCode (g + 1) W d) (gridPoint (g + 1) 0) = min (W d) (gridPoint (g + 1) 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder (g + 1) W (gridPoint (g + 1) 0) (L.Φcat C Q z),
    (hL.isLawfulBelow_Φcat hQC hQB hQc (hCS _ hQC)).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint _ 0) (gridPoint_ne_bot _ 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot _ 0)), fun d hd ↦ ?_⟩
  change orbitDecoder (g + 1) W (gridPoint (g + 1) 0) (L.Φcat C Q (Fin.castAdd _ (L.embed d))) =
    W d
  rw [Lvl.Φcat_castAdd, hL.literal, hQa, orbitDecoder_orbitCode hQW d]

/-! ### The capped lift from a coatom -/

/-- A cell of the catalogue layer of graded index `(univ, g + 1)` is a controller. -/
theorem Lvl.exists_natAdd_eq_catS (L : Lvl I g) {u : Fin (L.catS C).card}
    (hu : (L.catS C).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, Fin.natAdd _ i = u := by
  by_cases hlt : (u : ℕ) < L.S.card
  · refine absurd ?_ (L.not_le ⟨u, hlt⟩)
    rw [← Scheme.appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < L.S.card + C.card := u.2
    exact ⟨⟨u - L.S.card, by omega⟩, Fin.ext (by simp; omega)⟩

local notation "𝒞" => predCat I (g + 1) A

/-- **The capped lift from a coatom into the catalogue layer over a good level**, at the grade `g +
1`, for `g + 1 ≤ m`, given the catalogue step on the amalgam:

* at the cap `⊥`, every labelling lawful below the coatom is, at the amalgam cells below the coatom,
  an amalgam profile lawful on the grade-`(g + 1)` cut;
* at every profile `P` of the catalogue of `A` and every cap `h` self-visible and short at `g + 1`
  with `⊥ < h`, every labelling lawful below the coatom agreeing there with `P` capped at `h` is, at
  the amalgam cells below the coatom, an amalgam profile `W` lawful on the grade-`(g + 1)` cut
  agreeing with the amalgam part of `P` capped at `h`, with a coded cutoff `β` agreeing with that of
  `P` capped at `h` such that the orbit code of `W` with the cutoff `β` satisfies `A`.

The one-grade lift `CellScheme.Rows.cappedLift_of_boundary_short` with the boundary triple of the
coatom three times, the lift of the level at the grade `g`, and the extension through the
controllers (`ProfileTower.Lvl.Good.exists_extension_cat`,
`ProfileTower.Lvl.Good.exists_extension_cat_bot`). -/
theorem Lvl.GoodAt.cappedLift_catS (hL : L.GoodAt S) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hA0 : A fun _ ↦ ⊥)
    (hAS : ∀ P, A P → S (camal P))
    (hbot : ∀ w : Fin (L.catS 𝒞).card → Label.{u},
      (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
        A (withCut (orbitCode (g + 1) W) ⊥))
    (hstep : ∀ P ∈ 𝒞, ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
      ∀ w : Fin (L.catS 𝒞).card → Label.{u},
      (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
          min (w (Fin.castAdd _ (L.embed d))) h = min (P (Sum.inl d)) h) →
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        A (withCut (orbitCode (g + 1) W) β)) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  have hCsub : ∀ P ∈ 𝒞, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) := fun P hP ↦ ⟨(mem_predCat.mp hP).1, (mem_predCat.mp hP).2.1⟩
  have hCS : ∀ P ∈ 𝒞, S (camal P) := fun P hP ↦ hAS P (mem_predCat.mp hP).2.2.2
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hlift : (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g))
      (Y := ((univ : Finset (Fin (m + 2))), g)) ⟨erase_subset _ _, le_rfl⟩ :=
    (L.cappedLift_catS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr (hL.lift x hx g le_rfl)
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq (univ.erase x, g + 1)
    ⟨I.erase_mem_faces hx, by omega, show g + 1 ≤ #(univ.erase x) by rw [hcard]; omega⟩
    (Seed.ne_univ_erase x)
  have hle : ((univ.erase x, g + 1) : Finset (Fin (m + 2)) × ℕ) ≤
      ((univ : Finset (Fin (m + 2))), g + 1) := ⟨erase_subset _ _, le_rfl⟩
  -- the cells below the coatom are old amalgam cells
  have hcoat {z : Fin (L.catS 𝒞).card}
      (hz : z ∈ (L.catS 𝒞).toCellScheme.below (univ.erase x, g + 1)) :
      ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∧ z = Fin.castAdd _ (L.embed d) := by
    have hne : (L.catS 𝒞).toCellScheme.scope z ≠ univ := fun he ↦
      Seed.ne_univ_erase x (univ_subset_iff.mp (he ▸ (hz.1 :
        (L.catS 𝒞).toCellScheme.scope z ⊆ univ.erase x)))
    obtain ⟨d, hd, rfl⟩ := hL.exists_old_catS ((L.catS 𝒞).toCellScheme.below_mono hle hz) hne
    refine ⟨d, hd, ?_, rfl⟩
    have h1 : (L.catS 𝒞).toCellScheme.gradedIndex (Fin.castAdd _ (L.embed d)) ≤
        (univ.erase x, g + 1) := hz
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hL.gradedIndex_embed] at h1
    exact h1.1
  obtain ⟨i₀, -⟩ := exists_equivFin_eq (C := 𝒞) (bot_mem_predCat hA0)
  refine Rows.cappedLift_of_boundary_short (U := (univ.erase x, g + 1))
    (V := (univ.erase x, g + 1)) (O := (univ.erase x, g + 1)) (erase_subset _ _)
    ⟨Fin.castAdd _ (L.embed c), by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hL.gradedIndex_embed, hc]⟩ hlift
    le_rfl le_rfl le_rfl hle hle (fun _ hd _ ↦ hd) (Rows.cappedLift_refl _)
    (Rows.cappedLift_refl _) ?_
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  · -- the extension from the boundary at `⊥`
    intro w hw _ _
    obtain ⟨W, hW, hWw, hAW⟩ := hbot w hw
    have hQC : withCut (orbitCode (g + 1) W) ⊥ ∈ 𝒞 :=
      mem_predCat_of hW (mem_insert_self _ _) hAW
    obtain ⟨q, hq, hqW⟩ := hL.exists_extension_cat_bot hCsub hCS hQC
    refine ⟨q, hq, fun z hz ↦ ?_, fun _ ↦ by simp⟩
    obtain ⟨z, hzY⟩ := z
    obtain ⟨d, hd, hds, rfl⟩ := hcoat (hz.elim id id)
    have := hqW d hd
    rwa [hWw d hd hds] at this
  · -- the serving controller and its row
    obtain ⟨i, rfl⟩ := L.exists_natAdd_eq_catS hu
    set P := ((𝒞).equivFin.symm i).1 with hP_def
    have hP : P ∈ 𝒞 := ((𝒞).equivFin.symm i).2
    obtain ⟨hPB, -, hPo, -⟩ := mem_predCat.mp hP
    have hrowB (z : (L.catS 𝒞).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
        (L.catS 𝒞).rows.rowBelow _ hu z = L.Φcat 𝒞 P z :=
      Scheme.appendFullCells_row_natAdd (S := L.S) (k := g + 1)
        (r := fun i ↦ L.Φcat 𝒞 ((𝒞).equivFin.symm i).1) (h := L.not_le) i _
    refine ⟨hL.catS_consistent hCsub hCS _, fun z ↦ ?_, fun z ↦ ?_, fun h hh hs hb ↦ ?_⟩
    · rw [hrowB]; exact isShort_of_mem_codeGrid (hL.Φcat_mem_codeGrid hPB _)
    · rw [hrowB]; exact ne_top_of_mem_codeGrid (hL.Φcat_mem_codeGrid hPB _)
    · intro w hw _ hwS
      have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ g + 1)
          (hds : I.amalgam.toCellScheme.scope d ⊆ univ.erase x) :
          min (w (Fin.castAdd _ (L.embed d))) h = min (P (Sum.inl d)) h := by
        have hm : Fin.castAdd (𝒞).card (L.embed d) ∈
            (L.catS 𝒞).toCellScheme.below (univ.erase x, g + 1) := by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]
          exact ⟨hds, hd⟩
        have h1 := hwS ⟨_, (L.catS 𝒞).toCellScheme.below_mono hle hm⟩ (.inl hm)
        rwa [hrowB, Lvl.Φcat_castAdd, hL.literal] at h1
      obtain ⟨W, β, hW, hWw, hWP, hβB, hβ, hlow⟩ := hstep P hP h hh hs hb w hw hwP
      obtain ⟨q, hq, hqW, hqa⟩ := hL.exists_extension_cat hCsub hCS hP hPo hh hs hb.ne' hWP hβ
        (mem_predCat_of hW hβB hlow)
      refine ⟨q, hq, fun z hz ↦ ?_, fun z ↦ by rw [hrowB]; exact hqa z⟩
      obtain ⟨z, hzY⟩ := z
      obtain ⟨d, hd, hds, rfl⟩ := hcoat (hz.elim id id)
      have := hqW d hd
      rwa [hWw d hd hds] at this

/-- **The catalogue step at the cap `⊥`**: for `g + 1 ≤ m`, every labelling of the catalogue layer
lawful below a coatom at the grade `g + 1` is, at the amalgam cells below the coatom, an amalgam
profile lawful on the grade-`(g + 1)` cut: lift its trace on the common face into the other coatom
at the cap `⊥` (bountifulness of the amalgam) and glue. -/
theorem Lvl.GoodAt.exists_cutLawful_of_coatom (hL : L.GoodAt S) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z)) :
    ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
      ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d)) := by
  have ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1)
      fun d ↦ w (Fin.castAdd _ (L.embed d)) :=
    (hL.isLawfulBelow_old_iff (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp ((L.isLawfulBelow_catS_iff (C := C)
        (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1))).mp hw)
  obtain ⟨W, hW, hWa, -⟩ := exists_isCutLawful_of_coatom (k := g + 1) (Nat.succ_pos g) hgm hx
    (isSelfVisible_bot (g + 1)) (P := fun _ ↦ ⊥) (f := fun d ↦ w (Fin.castAdd _ (L.embed d)))
    ⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩ ha fun _ _ ↦ by simp
  exact ⟨W, hW, fun d hd hds ↦ hWa d ⟨hds, hd⟩⟩

/-- A profile lawful on the cut is lawful below each of the two coatoms. -/
theorem IsCutLawful.isLawfulBelow_erase {k : ℕ} {P : Prof I} (hP : IsCutLawful I k P)
    {y : Fin (m + 2)} (hy : y ∈ (Pts : Finset (Fin (m + 2)))) :
    I.amalgam.rows.IsLawfulBelow (univ.erase y, k) fun d ↦ P d :=
  hP.erase hy

/-- **The lift from the common face of the two coatoms into a coatom at the grade `m + 1`**: the
common face has `m` points, so its graded face of grade `m` lies below the coatom at `m + 1`; for
`1 ≤ m` the lift is bountifulness of the amalgam, and for `m = 0` no cell lies below it. -/
theorem cappedLift_inter_succ {B C : Finset (Fin (m + 2))} (hB : B ∈ I.amalgam.toCellScheme.faces)
    (hBc : #B = m) (hC : C ∈ I.amalgam.toCellScheme.faces) (hCc : #C = m + 1)
    (h : ((B, m) : Finset (Fin (m + 2)) × ℕ) ≤ (C, m + 1)) : I.amalgam.rows.CappedLift h := by
  by_cases hm : 1 ≤ m
  · exact I.isBountiful
      (show ((B, m) : Finset (Fin (m + 2)) × ℕ) ∈ I.amalgam.toCellScheme.gradedFaces from
        ⟨hB, hm, hBc.ge⟩)
      (show ((C, m + 1) : Finset (Fin (m + 2)) × ℕ) ∈ I.amalgam.toCellScheme.gradedFaces from
        ⟨hC, by omega, hCc.ge⟩) h
  · refine (Rows.cappedLift_iff_forall_exists h).mpr fun _ _ _ q _ hq _ ↦
      ⟨q, hq, fun _ ↦ rfl, fun d ↦ ?_⟩
    exfalso
    have h1 : I.amalgam.toCellScheme.grade d.1 ≤ m := d.2.2
    have h2 := I.amalgam.isWellFormed.isWellFormed.grade_pos d.1
    omega

/-- **The lift within the other coatom from the common face at the grade `m + 1`**, for every `m`
(including `m = 0`): a profile `f` lawful below a coatom `(C, m + 1)`, agreeing below it with a
profile `P` lawful on the cut capped at `h` (self-visible at `m + 1`), agrees below `(C, m + 1)`
with a profile lawful on the cut that agrees with `P` capped at `h` everywhere.  The common face
`C ∩ D` has `m` points, so every cell below both coatoms lies below `(C ∩ D, m)`; the other coatom
`D` is filled by the capped lift of the amalgam from `(C ∩ D, m)` to `(D, m + 1)` at the ambient
`P` (`ProfileTower.cappedLift_inter_succ`), and the cells below neither coatom keep `P`. -/
theorem exists_isCutLawful_of_coatom_succ {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {h : Label.{u}} (hh : IsSelfVisible (m + 1) h)
    {P : Prof I} (hP : IsCutLawful I (m + 1) P) {f : Prof I}
    (hf : I.amalgam.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ f d)
    (hfP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1), min (f d) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I (m + 1) W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1), W d = f d) ∧
      ∀ d, min (W d) h = min (P d) h := by
  classical
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hx hy hxy
  have hXY : ((univ.erase x ∩ univ.erase y, m) : Finset (Fin (m + 2)) × ℕ) ≤
      (univ.erase y, m + 1) := ⟨inter_subset_right, Nat.le_succ m⟩
  have hXC : ((univ.erase x ∩ univ.erase y, m) : Finset (Fin (m + 2)) × ℕ) ≤
      (univ.erase x, m + 1) := ⟨inter_subset_left, Nat.le_succ m⟩
  obtain ⟨v, hv, hvP, hvf⟩ := (Rows.cappedLift_iff_forall_exists hXY).mp
    (cappedLift_inter_succ hOf hOcard (I.erase_mem_faces hy) (Seed.card_erase _) hXY) h hh
    (fun d ↦ f d) (fun d ↦ P d) (hf.mono hXC) (hP.erase hy)
    fun d ↦ (hfP d.1 (CellScheme.below_mono _ hXC d.2)).symm
  set W : Prof I := fun d ↦
    if d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1) then f d
    else if hD : d ∈ I.amalgam.toCellScheme.below (univ.erase y, m + 1) then v ⟨d, hD⟩ else P d
    with hW
  have hWC (d) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1)) : W d = f d :=
    ite_eq_left hd
  have hWD (d) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase y, m + 1)) :
      W d = v ⟨d, hd⟩ := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1)
    · rw [hWC d hdC]
      have hdO : d ∈ I.amalgam.toCellScheme.below (univ.erase x ∩ univ.erase y, m) :=
        ⟨subset_inter hdC.1 hd.1, (I.amalgam.isWellFormed.isWellFormed.grade_le_card d).trans
          ((card_le_card (subset_inter hdC.1 hd.1)).trans hOcard.le)⟩
      exact (hvf ⟨d, hdO⟩).symm
    · rw [hW]
      simp only [hdC, hd, ite_false, dite_true]
  have hlC : I.amalgam.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ W d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hWC d hd).symm).mp hf
  have hlD : I.amalgam.rows.IsLawfulBelow (univ.erase y, m + 1) fun d ↦ W d := by
    convert hv using 1
    exact funext fun d ↦ hWD d d.2
  refine ⟨W, lawful_pair hx hy hxy hlC hlD, hWC, fun d ↦ ?_⟩
  by_cases hdC : d ∈ I.amalgam.toCellScheme.below (univ.erase x, m + 1)
  · rw [hWC d hdC]; exact hfP d hdC
  by_cases hdD : d ∈ I.amalgam.toCellScheme.below (univ.erase y, m + 1)
  · rw [hWD d hdD]; exact hvP ⟨d, hdD⟩
  · rw [hW]
    simp only [hdC, hdD, ite_false, dite_false]

/-- **The step on the amalgam at a positive cap, with the cap ball of a profile**: for a profile
`P` lawful on the grade-`(g + 1)` cut and a cap `h` self-visible at `g + 1`, every labelling lawful
below a coatom that agrees there with `P` capped at `h` is, at the amalgam cells below the coatom,
an amalgam profile lawful on the cut agreeing everywhere with `P` capped at `h`: the trace on the
common face is lifted into the other coatom in the cap ball of `P` (bountifulness of the amalgam),
and the cells above the cut keep `P`. -/
theorem Lvl.GoodAt.exists_cutLawful_of_coatom_cap (hL : L.GoodAt S) (hgm : g + 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {P : Prof I}
    (hP : IsCutLawful I (g + 1) P) {h : Label.{u}} (hh : IsSelfVisible (g + 1) h)
    {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z))
    (hwP : ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
        min (w (Fin.castAdd _ (L.embed d))) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      ∀ d, min (W d) h = min (P d) h := by
  have ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1)
      fun d ↦ w (Fin.castAdd _ (L.embed d)) :=
    (hL.isLawfulBelow_old_iff (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp ((L.isLawfulBelow_catS_iff (C := C)
        (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1))).mp hw)
  obtain ⟨W, hW, hWa, hWP⟩ := exists_isCutLawful_of_coatom (k := g + 1) (Nat.succ_pos g) hgm hx
    hh hP (f := fun d ↦ w (Fin.castAdd _ (L.embed d))) ha fun d hd ↦ hwP d hd.2 hd.1
  exact ⟨W, hW, fun d hd hds ↦ hWa d ⟨hds, hd⟩, hWP⟩

variable (L A) in
/-- **The catalogue step on the amalgam** from the coatom `univ.erase x`, at the grade `g + 1`: at
every profile `P` of the catalogue of `A` and every cap `h` self-visible and short at `g + 1` with
`⊥ < h`, every labelling lawful below the coatom agreeing there with `P` capped at `h` is, at the
amalgam cells below the coatom, an amalgam profile `W` lawful on the grade-`(g + 1)` cut agreeing
with the amalgam part of `P` capped at `h`, with a coded cutoff `β` agreeing with that of `P` capped
at `h` such that the orbit code of `W` with the cutoff `β` satisfies `A`.  Open. -/
def Lvl.CatStep (x : Fin (m + 2)) : Prop :=
  ∀ P ∈ 𝒞, ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
    ∀ w : Fin (L.catS 𝒞).card → Label.{u},
    (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
    (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
        min (w (Fin.castAdd _ (L.embed d))) h = min (P (Sum.inl d)) h) →
    ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
      min β h = min (P (Sum.inr ())) h ∧
      A (withCut (orbitCode (g + 1) W) β)

/-- **The capped lift from a coatom into the catalogue layer over a good level from the catalogue
step**: the cap `⊥` is `ProfileTower.Lvl.Good.exists_cutLawful_of_coatom`, so the only hypothesis
left is the catalogue step at the positive caps (`ProfileTower.Lvl.CatStep`). -/
theorem Lvl.GoodAt.cappedLift_catS_of_catStep (hL : L.GoodAt S) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hAS : ∀ P, A P → S (camal P)) (hAbot : ∀ W : Prof I, A (withCut W ⊥))
    (hstep : L.CatStep A x) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  have hA0 : A fun _ ↦ ⊥ := by
    convert hAbot (fun _ ↦ ⊥) using 1
    funext f
    rcases f with d | z <;> rfl
  hL.cappedLift_catS hgm hx hA0 hAS (fun _ hw ↦ by
    obtain ⟨W, hW, hWw⟩ := hL.exists_cutLawful_of_coatom hgm hx hw
    exact ⟨W, hW, hWw, hAbot _⟩) hstep

variable (L A) in
/-- **The catalogue step at the cap `⊥`** from the coatom `univ.erase x`: every labelling lawful
below the coatom is, at the amalgam cells below the coatom, an amalgam profile lawful on the
grade-`(g + 1)` cut whose orbit code with the cutoff `⊥` satisfies `A`. -/
def Lvl.CatStepBot (x : Fin (m + 2)) : Prop :=
  ∀ w : Fin (L.catS 𝒞).card → Label.{u},
    (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
    ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      A (withCut (orbitCode (g + 1) W) ⊥)

/-- **The capped lift from a coatom from the two catalogue steps**, for a predicate satisfied by
the bottom profile: the step at the cap `⊥` (`ProfileTower.Lvl.CatStepBot`) and at the positive
caps (`ProfileTower.Lvl.CatStep`). -/
theorem Lvl.GoodAt.cappedLift_catS_of_steps (hL : L.GoodAt S) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hAS : ∀ P, A P → S (camal P)) (hA0 : A fun _ ↦ ⊥) (hbot : L.CatStepBot A x)
    (hstep : L.CatStep A x) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_catS hgm hx hA0 hAS hbot hstep

/-! ### The same over good levels (good on every profile) -/

/-- `ProfileTower.Lvl.GoodAt.Φcat_mem_codeGrid` over a good level. -/
theorem Lvl.Good.Φcat_mem_codeGrid (hL : L.Good) {R : CProf I}
    (hR : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (z : Fin (L.S.card + C.card)) :
    L.Φcat C R z ∈ codeGrid (g + 1) (bound I) := by
  exact (hL.goodAt fun _ ↦ True).Φcat_mem_codeGrid hR z

/-- `ProfileTower.Lvl.GoodAt.isLawfulBelow_Φcat` over a good level. -/
theorem Lvl.Good.isLawfulBelow_Φcat (hL : L.Good) {R : CProf I} (hRC : R ∈ C)
    (hRB : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (hRc : IsCutLawful I (g + 1) (camal R)) :
    (L.catS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1) fun z ↦ L.Φcat C R z := by
  apply (hL.goodAt fun _ ↦ True).isLawfulBelow_Φcat <;>
    first | assumption | exact trivial

/-- `ProfileTower.Lvl.GoodAt.catS_consistent` over a good level. -/
theorem Lvl.Good.catS_consistent (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P)) :
    (L.catS C).rows.IsConsistent := by
  apply (hL.goodAt fun _ ↦ True).catS_consistent <;>
    first | assumption | exact fun _ _ ↦ trivial

/-- `ProfileTower.Lvl.GoodAt.exists_old_catS` over a good level. -/
theorem Lvl.Good.exists_old_catS (hL : L.Good) {z : Fin (L.catS C).card}
    (hz : z ∈ (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1))
    (hne : (L.catS C).toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧ z = Fin.castAdd _ (L.embed d) := by
  apply (hL.goodAt fun _ ↦ True).exists_old_catS <;>
    assumption

/-- `ProfileTower.Lvl.GoodAt.exists_extension_cat` over a good level. -/
theorem Lvl.Good.exists_extension_cat (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P))
    {P : CProf I} (hP : P ∈ C) (hPo : orbitCode (g + 1) (camal P) = camal P) {h : Label.{u}}
    (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h) (hb : h ≠ ⊥) {W : Prof I}
    (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h) {β : Label.{u}}
    (hβ : min β h = min (P (Sum.inr ())) h) (hQC : withCut (orbitCode (g + 1) W) β ∈ C) :
    ∃ q : (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.catS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d) ∧
      ∀ z, min (q z) h = min (L.Φcat C P z) h := by
  apply (hL.goodAt fun _ ↦ True).exists_extension_cat <;>
    first | assumption | exact fun _ _ ↦ trivial

/-- `ProfileTower.Lvl.GoodAt.exists_extension_cat_bot` over a good level. -/
theorem Lvl.Good.exists_extension_cat_bot (hL : L.Good)
    (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ IsCutLawful I (g + 1) (camal P))
    {W : Prof I} (hQC : withCut (orbitCode (g + 1) W) ⊥ ∈ C) :
    ∃ q : (L.catS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (L.catS C).rows.IsLawfulBelow (univ, g + 1) q ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (L.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            hL.gradedIndex_embed]; exact ⟨subset_univ _, hd⟩⟩ = W d := by
  apply (hL.goodAt fun _ ↦ True).exists_extension_cat_bot <;>
    first | assumption | exact fun _ _ ↦ trivial

/-- `ProfileTower.Lvl.GoodAt.cappedLift_catS` over a good level. -/
theorem Lvl.Good.cappedLift_catS (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hA0 : A fun _ ↦ ⊥)
    (hbot : ∀ w : Fin (L.catS 𝒞).card → Label.{u},
      (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
        A (withCut (orbitCode (g + 1) W) ⊥))
    (hstep : ∀ P ∈ 𝒞, ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
      ∀ w : Fin (L.catS 𝒞).card → Label.{u},
      (L.catS 𝒞).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
          min (w (Fin.castAdd _ (L.embed d))) h = min (P (Sum.inl d)) h) →
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        A (withCut (orbitCode (g + 1) W) β)) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  apply (hL.goodAt fun _ ↦ True).cappedLift_catS <;>
    first | assumption | exact fun _ _ ↦ trivial

/-- `ProfileTower.Lvl.GoodAt.exists_cutLawful_of_coatom` over a good level. -/
theorem Lvl.Good.exists_cutLawful_of_coatom (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z)) :
    ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
      ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d)) := by
  apply (hL.goodAt fun _ ↦ True).exists_cutLawful_of_coatom <;>
    assumption

/-- `ProfileTower.Lvl.GoodAt.exists_cutLawful_of_coatom_cap` over a good level. -/
theorem Lvl.Good.exists_cutLawful_of_coatom_cap (hL : L.Good) (hgm : g + 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {P : Prof I}
    (hP : IsCutLawful I (g + 1) P) {h : Label.{u}} (hh : IsSelfVisible (g + 1) h)
    {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z))
    (hwP : ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
        min (w (Fin.castAdd _ (L.embed d))) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      ∀ d, min (W d) h = min (P d) h := by
  apply (hL.goodAt fun _ ↦ True).exists_cutLawful_of_coatom_cap <;>
    assumption

/-- `ProfileTower.Lvl.GoodAt.cappedLift_catS_of_catStep` over a good level. -/
theorem Lvl.Good.cappedLift_catS_of_catStep (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hAbot : ∀ W : Prof I, A (withCut W ⊥))
    (hstep : L.CatStep A x) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  apply (hL.goodAt fun _ ↦ True).cappedLift_catS_of_catStep <;>
    first | assumption | exact fun _ _ ↦ trivial

/-- `ProfileTower.Lvl.GoodAt.cappedLift_catS_of_steps` over a good level. -/
theorem Lvl.Good.cappedLift_catS_of_steps (hL : L.Good) (hgm : g + 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hA0 : A fun _ ↦ ⊥) (hbot : L.CatStepBot A x)
    (hstep : L.CatStep A x) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  apply (hL.goodAt fun _ ↦ True).cappedLift_catS_of_steps <;>
    first | assumption | exact fun _ _ ↦ trivial

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Extension.ProfileTowerCompletion
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TowerCatalogueLayer

/-!
# The completion below the full grade at every arity

Roadmap, Layer 3, 3.1, (R6), checkpoint 2.7 (the completion below the full grade, at every arity
`m ≥ 3`, `m = 3` included; `VaughtConjecture.Extension.TowerProfileCompletion` is the first
instance, at `m = 3`, kept as a test, and `Seed.nonempty_completionBelowFullGrade` does not import
it; the generic extension from the boundary through a field layer,
`Scheme.extendsFromBoundary_fieldLayer_of_fill`, is in `VaughtConjecture.Extension.FieldLayer`).

Let `I` be a seed on `m + 2` points and `N` a good level at the grade `m` (a level satisfying the
invariant `ProfileTower.Lvl.Good`, `VaughtConjecture.Extension.ProfileTower`) that extends at `⊥`
from the two coatoms at the grade `m` (`ProfileTower.Lvl.HasBotExtension`).  **The top layer**
(`ProfileTower.Lvl.top`) is the canonical field layer at the grade `m + 1` over `N` (one cell of
full scope and grade `m + 1` for each orbit-canonical labelling lawful below the full face at that
grade, with its field row; `Scheme.fieldLayer`); no bottom apex is assumed.  Every field of
`CompletionBelowFullGrade` is proved (`ProfileTower.Lvl.Good.completion`); compiled in this
repository (theorem named):

* the old cells: a lower embedding keeping scopes and rows, every cell of proper scope old, the
  faces those of the amalgam (`ProfileTower.Lvl.Good.isLowerEmbedding_top`,
  `ProfileTower.Lvl.Good.comap_rows_top`, `ProfileTower.Lvl.Good.mem_range_topEmbed`);
* **legality below the full grade** (`ProfileTower.Lvl.Good.isLegalBelowFullGrade_top`): well
  formed, coded and consistent, complete below the grade `m + 2`
  (`ProfileTower.Lvl.Good.exists_gradedIndex_eq_top`), and bountiful
  (`ProfileTower.Lvl.Good.isBountiful_top`, `CellScheme.Rows.isBountiful_of_coatoms`): off the full
  face the lifts are those of the amalgam; from either coatom into the full face, at the grades
  `j ≤ m` the lifts of the level, and at the grade `m + 1` the one-grade lift
  (`ProfileTower.Lvl.Good.cappedLift_top_succ`) with the extension at `⊥`
  (`ProfileTower.Lvl.Good.extendsFromBoundary_bot_top`) and, at the caps short at `m + 1`, the
  extension that lifts within the other coatom from the grade `m`, the common face on `m` points
  carrying no cell of the grade `m + 1` (`ProfileTower.Lvl.Good.extendsFromBoundary_top`,
  `Seed.exists_lift_union_of_le`);
* the lawful labelling extending the glued one (`ProfileTower.Lvl.Good.exists_isLawful_top`).

The level at the grade `m ≥ 3` is the next level of the good level at `m - 1`, so it is good and
extends at `⊥` (`ProfileTower.Lvl.Good.next`, `ProfileTower.Lvl.Good.hasBotExtension_next`).  Hence
**every seed on `m + 2 ≥ 5` points has a completion below the full grade**
(`ProfileTower.nonempty_completionBelowFullGrade_of_three_le`), and with the completion of the tower
at `m ≤ 2`, **every seed has one** (`Seed.nonempty_completionBelowFullGrade`).  So **the coatom
extension property with apex holds at every stage that is zero or a limit**
(`StageType.hasApexCoatomExtensions`, through
`StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`); compiled in this repository
(theorem named), with the single hypothesis `Order.IsSuccPrelimit α`.

## Placement

Checkpoint 2.7 of the completion of the coatom extension construction (`roadmap/README.md`, Layer 3,
3.1, under "(R6)").
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The top layer** over a level at the grade `m`: the canonical field layer at the grade `m + 1`.
-/
noncomputable abbrev Lvl.top (N : Lvl I m) : Scheme.{u} (m + 2) := N.S.fieldLayer (m + 1) N.not_le

section Top

variable {N : Lvl I m} {S : Prof I → Prop}

/-- **The boundary labelling at the grade `m + 1`, completed on a good level at the grade `m`.** Let
`C = univ.erase x`, `D = univ.erase y` be the two coatoms, `w` a labelling of the level lawful below
`(C, m + 1)` and `(univ, m)`, and `a` a lawful section of it agreeing with `w` capped at `h`
(self-visible at `m + 1`) on the cells below `(C, m + 1)` or `(univ, m)`.  Some labelling lawful
below `(univ, m + 1)` is `w` on those cells and agrees with `a` capped at `h` below `(univ, m + 1)`:
below `(D, m + 1)` there are only old cells, where the boundary labelling is lifted within `D` from
the grade `m` (`Seed.exists_lift_union_of_le`: the common face carries no cell of the grade
`m + 1`), and the three pieces are glued (`CellScheme.Rows.IsLawfulBelow.glue₃`,
`Lvl.Good.mem_below_cover`). -/
theorem Lvl.GoodAt.exists_isLawfulBelow_top (hN : N.GoodAt S) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hy : y ∈ (Pts : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {w : Fin N.S.card → Label.{u}}
    (hwU : N.S.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ w d)
    (hwV : N.S.rows.IsLawfulBelow (univ, m) fun d ↦ w d)
    {a : Fin N.S.card → Label.{u}} (ha : N.S.rows.IsLawful a) {h : Label.{u}}
    (hh : IsSelfVisible (m + 1) h)
    (hag : ∀ e, e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
      e ∈ N.S.toCellScheme.below (univ, m) → min (w e) h = min (a e) h) :
    ∃ g : Fin N.S.card → Label.{u},
      N.S.rows.IsLawfulBelow (univ, m + 1) (fun d ↦ g d) ∧
      (∀ e, e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
        e ∈ N.S.toCellScheme.below (univ, m) → g e = w e) ∧
      ∀ e ∈ N.S.toCellScheme.below (univ, m + 1), min (g e) h = min (a e) h := by
  classical
  have hDne := Seed.ne_univ_erase y
  have hmemD {d : Fin I.amalgam.card} {X : Finset (Fin (m + 2)) × ℕ} :
      N.embed d ∈ N.S.toCellScheme.below X ↔ d ∈ I.amalgam.toCellScheme.below X := by
    rw [CellScheme.mem_below, CellScheme.mem_below, hN.gradedIndex_embed]
  -- The lift within the other coatom, read on the amalgam.
  obtain ⟨v, hv, hvw, hva⟩ := I.exists_lift_union_of_le hx hy hxy (j := m) le_rfl hh
    (a := fun d ↦ a (N.embed d))
    ((hN.isLawfulBelow_old_iff (w := a) hDne).mp (ha.isLawfulBelow _))
    (w := fun d ↦ w (N.embed d))
    ((hN.isLawfulBelow_old_iff (w := w) hDne).mp
      (hwV.mono (X := (univ.erase y, m)) ⟨subset_univ _, le_rfl⟩))
    fun d hd ↦ hag _ (.inr (hmemD.mpr ⟨hd.1.trans (subset_univ _), hd.2⟩))
  -- The lift, carried to the level.
  have P := hN.isSourcePrefix (Y := (univ.erase y, m + 1)) hDne
  obtain ⟨v', hv', hv'v⟩ := P.exists_isLawfulBelow le_rfl (s := v)
    (by rw [hN.comap_rows]; exact hv)
  have hv't (t : I.amalgam.toCellScheme.below (univ.erase y, m + 1)) :
      v' ⟨N.embed t, hmemD.mpr t.2⟩ = v t := hv'v t
  have hold (e : Fin N.S.card) (he : e ∈ N.S.toCellScheme.below (univ.erase y, m + 1)) :
      ∃ t : I.amalgam.toCellScheme.below (univ.erase y, m + 1), N.embed t = e := by
    obtain ⟨t, rfl⟩ := hN.mem_range e fun hsc ↦ hDne (univ_subset_iff.mp (hsc.ge.trans he.1))
    exact ⟨⟨t, hmemD.mp he⟩, rfl⟩
  obtain ⟨g, hgb, hgo⟩ : ∃ g : Fin N.S.card → Label.{u},
      (∀ e, e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
        e ∈ N.S.toCellScheme.below (univ, m) → g e = w e) ∧
      ∀ e (he : e ∈ N.S.toCellScheme.below (univ.erase y, m + 1)),
        ¬ (e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
          e ∈ N.S.toCellScheme.below (univ, m)) → g e = v' ⟨e, he⟩ :=
    ⟨fun e ↦ if e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
        e ∈ N.S.toCellScheme.below (univ, m) then w e
      else Rows.extendBot (univ.erase y, m + 1) v' e,
      fun e hb ↦ ite_eq_left hb, fun e he hb ↦ (ite_eq_right hb).trans
        (Rows.extendBot_of_mem v' he)⟩
  have hgD (e : Fin N.S.card) (he : e ∈ N.S.toCellScheme.below (univ.erase y, m + 1)) :
      g e = v' ⟨e, he⟩ := by
    by_cases hb : e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
        e ∈ N.S.toCellScheme.below (univ, m)
    · rw [hgb e hb]
      obtain ⟨t, rfl⟩ := hold e he
      rw [hv't t]
      refine (hvw t ?_).symm
      rcases hb with hb | hb
      · exact .inl ⟨subset_inter (hmemD.mp hb).1 t.2.1, t.2.2⟩
      · exact .inr ⟨t.2.1, (hmemD.mp hb).2⟩
    · exact hgo e he hb
  refine ⟨g, Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, m + 1)) (V := (univ, m))
    (W := (univ.erase y, m + 1)) ?_ ?_ ?_ (hN.mem_below_cover hx hy hxy), hgb, fun e he ↦ ?_⟩
  · convert hwU using 1
    exact funext fun e ↦ hgb e (.inl e.2)
  · convert hwV using 1
    exact funext fun e ↦ hgb e (.inr e.2)
  · convert hv' using 1
    exact funext fun e ↦ hgD e e.2
  · rcases hN.mem_below_cover hx hy hxy e he with hb | hb | hb
    · rw [hgb e (.inl hb)]
      exact hag e (.inl hb)
    · rw [hgb e (.inr hb)]
      exact hag e (.inr hb)
    · rw [hgD e hb]
      obtain ⟨t, rfl⟩ := hold e hb
      rw [hv't t]
      exact hva t

/-- **Extension from the boundary at the grade `m + 1`, at a short positive cap**, along the row of
every cell of the top layer: the boundary labelling is completed on the level
(`Lvl.Good.exists_isLawfulBelow_top`) and extended through the new cells
(`Scheme.extendsFromBoundary_fieldLayer_of_fill`). -/
theorem Lvl.GoodAt.extendsFromBoundary_top (hN : N.GoodAt S) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hy : y ∈ (Pts : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {u : Fin N.top.card}
    (hu : N.top.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), m + 1))
    {h : Label.{u}} (hh : IsSelfVisible (m + 1) h) (hs : IsShort (m + 1) h) (hbot : ⊥ < h) :
    N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ, m) (univ, m + 1) h
      (N.top.rows.rowBelow u hu) :=
  Scheme.extendsFromBoundary_fieldLayer_of_fill N.S (m + 1)
    (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1)) (fun h ↦ absurd h.2 (by simp))
    le_rfl (by simp) hh hs hbot
    (fun _ ha _ hwU hwV hag ↦ hN.exists_isLawfulBelow_top hx hy hxy hwU hwV
      (Scheme.mem_catalogue.mp ha).1 hh hag) hu

/-- **Extension at the cap `⊥` through the top layer** from the two coatoms at the grade `m + 1`:
the restriction to the level is extended below `(univ, m)` (`Lvl.HasBotExtension`), glued with the
old cells of the grade `m + 1`, and extended through the top layer
(`Scheme.exists_isLawfulBelow_fieldLayer`). -/
theorem Lvl.GoodAt.extendsFromBoundary_bot_top (hN : N.GoodAt S) (hB : N.HasBotExtension)
    {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y) :
    N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ.erase y, m + 1) (univ, m + 1) ⊥
      fun _ ↦ ⊥ := by
  classical
  intro w hwx hwy _
  have hU (z : Fin (m + 2)) : ¬ ((univ : Finset (Fin (m + 2))), m + 1) ≤ (univ.erase z, m + 1) :=
    fun h ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h.1)
  have hw₁ (z : Fin (m + 2))
      (hwz : N.top.rows.IsLawfulBelow (univ.erase z, m + 1) fun d ↦ w d) :
      N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := N.S) (k := m + 1)
      (r := fun i ↦ N.S.fieldRow (m + 1) (N.S.catalogueEntry (m + 1) i))
      (h := N.not_le) (v := w) (hU z)).mp hwz
  have hwC := hw₁ _ hwx
  have hwD := hw₁ _ hwy
  have hdown (z : Fin (m + 2))
      (hwz : N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ w (Fin.castAdd _ e)) :
      N.S.rows.IsLawfulBelow (univ.erase z, m) fun e ↦ w (Fin.castAdd _ e) :=
    hwz.mono (X := (univ.erase z, m)) ⟨subset_rfl, by omega⟩
  obtain ⟨hcC, hcD⟩ := lawful_pair (R := N.S.rows) (w := fun e ↦ w (Fin.castAdd _ e)) hx hy hxy
    (hdown _ hwC) (hdown _ hwD)
  obtain ⟨r₃, hr₃, hr₃w⟩ := hB (fun e ↦ w (Fin.castAdd _ e)) hcC hcD
  obtain ⟨g, hg_def⟩ : ∃ g : Fin N.S.card → Label.{u}, g = fun e ↦
      if he : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m) then r₃ ⟨e, he⟩
      else w (Fin.castAdd _ e) := ⟨_, rfl⟩
  have hgw (e : Fin N.S.card) (he : N.S.toCellScheme.scope e ≠ univ) :
      g e = w (Fin.castAdd _ e) := by
    rw [hg_def]
    beta_reduce
    by_cases h3 : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m)
    · rw [dite_eq_left h3]; exact hr₃w ⟨e, h3⟩ he
    · exact dite_eq_right h3
  have hgz (z : Fin (m + 2)) (hwz : N.S.rows.IsLawfulBelow (univ.erase z, m + 1)
      fun e ↦ w (Fin.castAdd _ e)) :
      N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ g e :=
    (Rows.isLawfulBelow_congr (R := N.S.rows) (X := (univ.erase z, m + 1)) (w := g)
      (w' := fun e ↦ w (Fin.castAdd (N.S.catalogue (m + 1)).card e)) fun e he ↦ hgw e fun hs ↦
      Seed.ne_univ_erase z (univ_subset_iff.mp (hs.ge.trans he.1))).mpr hwz
  have hg3 : N.S.rows.IsLawfulBelow (univ, m) fun e ↦ g e := by
    convert hr₃ using 1
    exact funext fun e ↦ by rw [hg_def]; exact dite_eq_left e.2
  have hg : N.S.rows.IsLawfulBelow (univ, m + 1) fun e ↦ g e :=
    Rows.IsLawfulBelow.glue₃ (hgz x hwC) hg3 (hgz y hwD) (hN.mem_below_cover hx hy hxy)
  obtain ⟨r, hr, hrg⟩ := Scheme.exists_isLawfulBelow_fieldLayer (S := N.S) (k := m + 1)
    (hS := N.not_le) (p := g) hg
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_castAdd_eq_of_boundary (S := N.S) (k := m + 1)
    (hS := N.not_le) (hU x) (hU y) hd
  rw [hrg e he]
  refine hgw e fun hs ↦ hd.elim (fun h ↦ ?_) fun h ↦ ?_
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme N.S (m + 1) _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase x (univ_subset_iff.mp this)
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme N.S (m + 1) _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase y (univ_subset_iff.mp this)

/-! ### The lifts of the top layer
-/

/-- **Lifts below a pair not above `(univ, m + 1)`** are those of the level. -/
theorem Lvl.cappedLift_top_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), m + 1) ≤ Y) :
    N.top.rows.CappedLift hXY ↔ N.S.rows.CappedLift hXY := by
  have h := Scheme.isSourcePrefix_fieldLayer N.S (m + 1) N.not_le hY
  rw [← h.cappedLift_iff hXY le_rfl, Scheme.comap_rows_fieldLayer]

/-- **Lifts between graded faces off the ground set** are lifts of the amalgam. -/
theorem Lvl.GoodAt.cappedLift_top_old (hN : N.GoodAt S) {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (h : X ≤ Y) (hY1 : Y.1 ≠ univ) : N.top.rows.CappedLift h :=
  (Lvl.cappedLift_top_iff h fun h' ↦ hY1 (univ_subset_iff.mp h'.1)).mpr
    (hN.cappedLift_old hX hY hY1 h)

/-- **The lifts at the grades `j ≤ m`**, from either coatom into `(univ, j)` (`Lvl.Good.lift`). -/
theorem Lvl.GoodAt.cappedLift_top_le (hN : N.GoodAt S) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {j : ℕ} (hj : j ≤ m) :
    N.top.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩ :=
  (Lvl.cappedLift_top_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr (hN.lift x hx j hj)

/-- **The lift at the grade `m + 1`**, from either coatom into `(univ, m + 1)`, by the one-grade
lift with the boundary triples of the top step of the tower: at `⊥`, the two coatoms and their
common face (`Lvl.Good.extendsFromBoundary_bot_top`); at the positive caps, `U = (C, m + 1)`,
`V = (univ, m)`, `O = (C, m)`, with the lift at the grade `m` (`Lvl.Good.cappedLift_top_le`) and the
extension that lifts within the other coatom (`Lvl.Good.extendsFromBoundary_top`). -/
theorem Lvl.GoodAt.cappedLift_top_succ (hN : N.GoodAt S) (hB : N.HasBotExtension) (hm : 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    N.top.rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hx hy hxy
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hlift := hN.cappedLift_top_le hx le_rfl
  have hwf := (Scheme.isWellFormed_fieldLayer (S := N.S) (k := m + 1) (hS := N.not_le)
    hN.wf (by omega) (by omega)).isWellFormed
  -- A cell at `(univ, m + 1)`.
  obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
    (S := N.S) (k := m + 1) (p := fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _))
  -- A cell at `(univ.erase x, m + 1)`.
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq (univ.erase x, m + 1)
    ⟨I.erase_mem_faces hx, by omega, show m + 1 ≤ #(univ.erase x) by rw [hcard]⟩
    (Seed.ne_univ_erase x)
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := m)
    (U₀ := (univ.erase x, m + 1)) (V₀ := (univ.erase y, m + 1))
    (O₀ := (univ.erase x ∩ univ.erase y, m))
    (U := (univ.erase x, m + 1)) (V := (univ, m)) (O := (univ.erase x, m))
    (erase_subset _ _) ⟨Fin.castAdd _ (N.embed c), ?_⟩ hlift le_rfl
    ⟨inter_subset_left, by omega⟩ ⟨inter_subset_right, by omega⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨erase_subset _ _, le_rfl⟩ (fun d hdU hdV ↦ ⟨subset_inter hdU.1 hdV.1, ?_⟩)
    (Rows.cappedLift_refl _) ?_ (hN.extendsFromBoundary_bot_top hB hx hy hxy)
    le_rfl ⟨subset_rfl, by omega⟩ ⟨subset_univ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨subset_rfl, by omega⟩ (fun d hdU hdV ↦ ⟨hdU.1, hdV.2⟩) (Rows.cappedLift_refl _) hlift
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hN.gradedIndex_embed, hc]
  · -- A cell below both coatoms has grade at most the size of the common face.
    have h1 : N.top.toCellScheme.grade d ≤ #(N.top.toCellScheme.scope d) :=
      hwf.grade_le_card d
    have h2 : #(N.top.toCellScheme.scope d) ≤ m :=
      (card_le_card (subset_inter hdU.1 hdV.1)).trans hOcard.le
    -- The second component of the graded index is the grade.
    change N.top.toCellScheme.grade d ≤ m
    omega
  · exact hN.cappedLift_top_old ⟨hOf, by omega, by rw [hOcard]⟩
      ⟨I.erase_mem_faces hy, by omega, by rw [hcard]⟩ _ (Seed.ne_univ_erase y)
  · obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := N.S) (k := m + 1) (hS := N.not_le) hu
    exact ⟨Scheme.isConsistent_fieldLayer (hS := N.not_le) hN.consistent _,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := N.not_le) i _).1,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := N.not_le) i _).2,
      fun h hh hs hbot ↦ hN.extendsFromBoundary_top hx hy hxy hu hh hs hbot⟩

/-! ### Legality below the full grade
-/

/-- **The top layer is bountiful** (`CellScheme.Rows.isBountiful_of_coatoms`). -/
theorem Lvl.GoodAt.isBountiful_top (hN : N.GoodAt S) (hB : N.HasBotExtension) (hm : 1 ≤ m) :
    N.top.rows.IsBountiful := by
  have hfull {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
      (j : ℕ) (hj : j ≤ #(univ.erase x)) :
      N.top.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rw [Seed.card_erase] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hN.cappedLift_top_le hx (by omega)
    · exact hN.cappedLift_top_succ hB hm hx
  have hfaces : N.top.toCellScheme.faces = I.amalgam.toCellScheme.faces := hN.faces
  have hgf : N.top.toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
    unfold CellScheme.gradedFaces
    rw [hfaces]
  exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last (m + 1))
    (b := Fin.castSucc (Fin.last m)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (hfaces ▸ hB) hne)
    (hfaces ▸ I.erase_last_mem_faces)
    (hfaces ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ hN.cappedLift_top_old (hgf ▸ hX) (hgf ▸ hY) h hYne)
    (hfull (by simp)) (hfull (by simp))

/-- Every cell of a good level has grade below `m + 2`. -/
theorem Lvl.GoodAt.grade_lt (hN : N.GoodAt S) (z : Fin N.S.card) :
    N.S.toCellScheme.grade z < m + 2 := by
  rcases N.inv z with h | h
  · omega
  · obtain ⟨d, rfl⟩ := hN.mem_range z h
    rw [hN.lowerEmb.grade_eq]
    exact I.grade_lt d

/-- Every cell of the top layer has grade below `m + 2`. -/
theorem Lvl.GoodAt.grade_top_lt (hN : N.GoodAt S) (z : Fin N.top.card) :
    N.top.toCellScheme.grade z < m + 2 := by
  induction z using Fin.addCases with
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  | left z => rw [Scheme.appendFullCellsScheme_grade_castAdd]; exact hN.grade_lt z

/-- **Completeness below the full grade**: every graded face of grade below `m + 2` carries a cell:
an old cell off the ground set, at `(univ, j)` for `j ≤ m` a cell of the level
(`Lvl.Good.complete`), and at `(univ, m + 1)` a cell of the top layer. -/
theorem Lvl.GoodAt.exists_gradedIndex_eq_top (hN : N.GoodAt S) (X : Finset (Fin (m + 2)) × ℕ)
    (hX : X ∈ N.top.toCellScheme.gradedFaces) (hX2 : X.2 < m + 2) :
    ∃ d, N.top.toCellScheme.gradedIndex d = X := by
  obtain ⟨B, j⟩ := X
  have hgi (e : Fin N.S.card) :
      N.top.toCellScheme.gradedIndex (Fin.castAdd _ e) = N.S.toCellScheme.gradedIndex e :=
    Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _
  by_cases hB : B = univ
  · subst hB
    have hj0 : 0 < j := hX.2.1
    simp only at hX2
    rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · obtain ⟨t, ht⟩ := hN.complete j hj0 (by omega)
      exact ⟨_, (hgi t).trans ht⟩
    · obtain rfl : j = m + 1 := by omega
      obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq
        (Scheme.orbitCode_splice_bot_mem_catalogue (S := N.S) (k := m + 1) (p := fun _ ↦ ⊥)
          (Rows.isLawfulBelow_const_bot _))
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩
  · have hfaces : N.top.toCellScheme.faces = I.amalgam.toCellScheme.faces := hN.faces
    obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (B, j) ⟨hfaces ▸ hX.1, hX.2⟩ hB
    exact ⟨Fin.castAdd _ (N.embed d), (hgi _).trans ((hN.gradedIndex_embed d).trans hd)⟩

/-- **The top layer is legal below the full grade.** -/
theorem Lvl.GoodAt.isLegalBelowFullGrade_top (hN : N.GoodAt S) (hB : N.HasBotExtension)
    (hm : 1 ≤ m) :
    N.top.IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_fieldLayer hN.wf (by omega) (by omega)
  isCoded := Scheme.isCoded_fieldLayer hN.coded
  isConsistent := Scheme.isConsistent_fieldLayer hN.consistent
  isBountiful := hN.isBountiful_top hB hm
  grade_lt := hN.grade_top_lt
  exists_gradedIndex_eq := hN.exists_gradedIndex_eq_top

/-! ### The completion
-/

/-- The old cells of the top layer. -/
noncomputable def Lvl.topEmbed (N : Lvl I m) : Fin I.amalgam.card ↪o Fin N.top.card :=
  N.embed.trans (Fin.castAddOrderEmb _)

@[simp] theorem Lvl.topEmbed_apply (d : Fin I.amalgam.card) :
    N.topEmbed d = Fin.castAdd _ (N.embed d) := rfl

/-- The old cells of the top layer form a lower embedding of the amalgam. -/
theorem Lvl.GoodAt.isLowerEmbedding_top (hN : N.GoodAt S) :
    I.amalgam.toCellScheme.IsLowerEmbedding N.top.toCellScheme N.topEmbed :=
  (Scheme.isLowerEmbedding_fieldLayer N.S (m + 1) N.not_le).comp hN.lowerEmb

/-- The rows of the top layer pull back to those of the amalgam. -/
theorem Lvl.GoodAt.comap_rows_top (hN : N.GoodAt S) :
    N.top.rows.comap hN.isLowerEmbedding_top = I.amalgam.rows := by
  have h := Rows.comap_comap N.top.rows
    (Scheme.isLowerEmbedding_fieldLayer N.S (m + 1) N.not_le) hN.lowerEmb
  rw [Scheme.comap_rows_fieldLayer, hN.comap_rows] at h
  exact h.symm

/-- The old cells of the top layer keep their graded indices. -/
theorem Lvl.GoodAt.gradedIndex_topEmbed (hN : N.GoodAt S) (d : Fin I.amalgam.card) :
    N.top.toCellScheme.gradedIndex (N.topEmbed d) = I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (hN.gradedIndex_embed d)

/-- Every cell of the top layer of scope other than the ground set is old. -/
theorem Lvl.GoodAt.mem_range_topEmbed (hN : N.GoodAt S) (z : Fin N.top.card)
    (hz : N.top.toCellScheme.scope z ≠ univ) : z ∈ Set.range N.topEmbed := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
  | left z =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hz
    obtain ⟨d, rfl⟩ := hN.mem_range z hz
    exact ⟨d, rfl⟩

/-- **The glued labelling extends to a lawful section of the top layer**, unchanged at the old
cells: the extension at `⊥` from the two coatoms at the grade `m + 1`
(`Lvl.Good.extendsFromBoundary_bot_top`) of the glued labelling, every cell lying below
`(univ, m + 1)`. -/
theorem Lvl.GoodAt.exists_isLawful_top (hN : N.GoodAt S) (hB : N.HasBotExtension) :
    ∃ q : Fin N.top.card → Label.{u}, N.top.rows.IsLawful q ∧
      ∀ d, q (N.topEmbed d) = I.amalgam.label d := by
  classical
  set w : Fin N.top.card → Label.{u} :=
    Function.extend N.topEmbed I.amalgam.label fun _ ↦ ⊥ with hw
  have hwe (d : Fin I.amalgam.card) : w (N.topEmbed d) = I.amalgam.label d :=
    N.topEmbed.injective.extend_apply _ _ d
  have hlaw (z : Fin (m + 2)) :
      N.top.rows.IsLawfulBelow (univ.erase z, m + 1) fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (S := N.S) (k := m + 1)
      (r := fun i ↦ N.S.fieldRow (m + 1) (N.S.catalogueEntry (m + 1) i))
      (h := N.not_le) (v := w)
      (fun h' ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h'.1))).mpr ?_
    refine (hN.isLawfulBelow_old_iff (w := fun e ↦ w (Fin.castAdd _ e))
      (Seed.ne_univ_erase z)).mpr ?_
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase z, m + 1))
      (w := I.amalgam.label) (w' := fun d ↦ w (Fin.castAdd _ (N.embed d)))
      fun d _ ↦ (hwe d).symm).mp (I.amalgam.isLawful.isLawfulBelow _)
  obtain ⟨r, hr, hrw, -⟩ := hN.extendsFromBoundary_bot_top hB (x := Fin.last (m + 1))
    (y := Fin.castSucc (Fin.last m)) (by simp) (by simp) Seed.last_ne_castSucc w
    (hlaw _) (hlaw _) fun _ _ ↦ by simp
  have hall (z : Fin N.top.card) : z ∈ N.top.toCellScheme.below (univ, m + 1) :=
    ⟨subset_univ _, by
      have := hN.grade_top_lt z
      -- The second component of the graded index is the grade.
      change N.top.toCellScheme.grade z ≤ m + 1
      omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_⟩
  rw [← hwe d]
  refine hrw ⟨N.topEmbed d, hall _⟩ ?_
  rcases I.scope_subset_or (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m)) (by simp)
    (by simp) Seed.last_ne_castSucc d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hN.gradedIndex_topEmbed]
    exact ⟨h, by have := (hall (N.topEmbed d)).2; rwa [hN.gradedIndex_topEmbed] at this⟩
  · refine .inr ?_
    rw [CellScheme.mem_below, hN.gradedIndex_topEmbed]
    exact ⟨h, by have := (hall (N.topEmbed d)).2; rwa [hN.gradedIndex_topEmbed] at this⟩

/-- **The completion below the full grade over a good level at the grade `m`** that extends at `⊥`:
the level and the canonical field layer at the grade `m + 1`, with the glued labelling extended
(`Lvl.Good.exists_isLawful_top`). -/
noncomputable def Lvl.GoodAt.completion (hN : N.GoodAt S) (hB : N.HasBotExtension) (hm : 1 ≤ m) :
    CompletionBelowFullGrade I where
  scheme := N.top
  embed := N.topEmbed
  isLowerEmbedding := hN.isLowerEmbedding_top
  scope_embed d := congrArg Prod.fst (hN.gradedIndex_topEmbed d)
  comap_rows := hN.comap_rows_top
  mem_range_embed := hN.mem_range_topEmbed
  faces_eq := hN.faces
  isLegalBelowFullGrade := hN.isLegalBelowFullGrade_top hB hm
  label := (hN.exists_isLawful_top hB).choose
  isLawful := (hN.exists_isLawful_top hB).choose_spec.1
  label_embed := (hN.exists_isLawful_top hB).choose_spec.2

/-! ### The top layer over a level good on a set of profiles

Over a level carrying an admitted layer, the extension at `⊥` from the two coatoms
(`ProfileTower.Lvl.HasBotExtension`) asks too much: it extends every labelling lawful below both
coatoms, admitted or not.  It is asked here only for the labellings whose amalgam profile lies in
`S` (`ProfileTower.Lvl.HasBotExtensionOn`), and the lift at the cap `⊥` from a coatom is reduced
to a **bottom step at the top**: a labelling lawful below the coatom is completed below the other
coatom with its amalgam profile in `S`
(`ProfileTower.Lvl.GoodAt.extendsFromBoundary_bot_top_of_step`).
-/

theorem Lvl.GoodAt.exists_isLawfulBelow_top_of_coatoms (hN : N.GoodAt S)
    (hB : N.HasBotExtensionOn S) {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y) (w : Fin N.top.card → Label.{u})
    (hwx : N.top.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ w d)
    (hwy : N.top.rows.IsLawfulBelow (univ.erase y, m + 1) fun d ↦ w d)
    (hwS : S fun d ↦ w (Fin.castAdd _ (N.embed d))) :
    ∃ r : N.top.toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 1) → Label.{u},
      N.top.rows.IsLawfulBelow (univ, m + 1) r ∧
      ∀ d : N.top.toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 1),
        (d : Fin N.top.card) ∈ N.top.toCellScheme.below (univ.erase x, m + 1) ∨
          (d : Fin N.top.card) ∈ N.top.toCellScheme.below (univ.erase y, m + 1) → r d = w d := by
  classical
  have hU (z : Fin (m + 2)) : ¬ ((univ : Finset (Fin (m + 2))), m + 1) ≤ (univ.erase z, m + 1) :=
    fun h ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h.1)
  have hw₁ (z : Fin (m + 2))
      (hwz : N.top.rows.IsLawfulBelow (univ.erase z, m + 1) fun d ↦ w d) :
      N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ w (Fin.castAdd _ e) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (S := N.S) (k := m + 1)
      (r := fun i ↦ N.S.fieldRow (m + 1) (N.S.catalogueEntry (m + 1) i))
      (h := N.not_le) (v := w) (hU z)).mp hwz
  have hwC := hw₁ _ hwx
  have hwD := hw₁ _ hwy
  have hdown (z : Fin (m + 2))
      (hwz : N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ w (Fin.castAdd _ e)) :
      N.S.rows.IsLawfulBelow (univ.erase z, m) fun e ↦ w (Fin.castAdd _ e) :=
    hwz.mono (X := (univ.erase z, m)) ⟨subset_rfl, by omega⟩
  obtain ⟨hcC, hcD⟩ := lawful_pair (R := N.S.rows) (w := fun e ↦ w (Fin.castAdd _ e)) hx hy hxy
    (hdown _ hwC) (hdown _ hwD)
  obtain ⟨r₃, hr₃, hr₃w⟩ := hB (fun e ↦ w (Fin.castAdd _ e)) hcC hcD hwS
  obtain ⟨g, hg_def⟩ : ∃ g : Fin N.S.card → Label.{u}, g = fun e ↦
      if he : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m) then r₃ ⟨e, he⟩
      else w (Fin.castAdd _ e) := ⟨_, rfl⟩
  have hgw (e : Fin N.S.card) (he : N.S.toCellScheme.scope e ≠ univ) :
      g e = w (Fin.castAdd _ e) := by
    rw [hg_def]
    beta_reduce
    by_cases h3 : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m)
    · rw [dite_eq_left h3]; exact hr₃w ⟨e, h3⟩ he
    · exact dite_eq_right h3
  have hgz (z : Fin (m + 2)) (hwz : N.S.rows.IsLawfulBelow (univ.erase z, m + 1)
      fun e ↦ w (Fin.castAdd _ e)) :
      N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ g e :=
    (Rows.isLawfulBelow_congr (R := N.S.rows) (X := (univ.erase z, m + 1)) (w := g)
      (w' := fun e ↦ w (Fin.castAdd (N.S.catalogue (m + 1)).card e)) fun e he ↦ hgw e fun hs ↦
      Seed.ne_univ_erase z (univ_subset_iff.mp (hs.ge.trans he.1))).mpr hwz
  have hg3 : N.S.rows.IsLawfulBelow (univ, m) fun e ↦ g e := by
    convert hr₃ using 1
    exact funext fun e ↦ by rw [hg_def]; exact dite_eq_left e.2
  have hg : N.S.rows.IsLawfulBelow (univ, m + 1) fun e ↦ g e :=
    Rows.IsLawfulBelow.glue₃ (hgz x hwC) hg3 (hgz y hwD) (hN.mem_below_cover hx hy hxy)
  obtain ⟨r, hr, hrg⟩ := Scheme.exists_isLawfulBelow_fieldLayer (S := N.S) (k := m + 1)
    (hS := N.not_le) (p := g) hg
  refine ⟨r, hr, fun d hd ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_castAdd_eq_of_boundary (S := N.S) (k := m + 1)
    (hS := N.not_le) (hU x) (hU y) hd
  rw [hrg e he]
  refine hgw e fun hs ↦ hd.elim (fun h ↦ ?_) fun h ↦ ?_
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme N.S (m + 1) _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase x (univ_subset_iff.mp this)
  · have := h.1
    -- The scope of the old cell `e` in the top layer.
    change (Scheme.appendFullCellsScheme N.S (m + 1) _).scope (Fin.castAdd _ e) ⊆ _ at this
    rw [Scheme.appendFullCellsScheme_scope_castAdd, hs] at this
    exact Seed.ne_univ_erase y (univ_subset_iff.mp this)

/-- **The extension at `⊥` from a coatom at the grade `m + 1`, from a bottom step**: if every
labelling lawful below the coatom `univ.erase x` at the grade `m + 1` agrees there with one lawful
below both coatoms whose amalgam profile lies in `S`, the top layer extends from that coatom at the
cap `⊥` (`ProfileTower.Lvl.GoodAt.exists_isLawfulBelow_top_of_coatoms`). -/
theorem Lvl.GoodAt.extendsFromBoundary_bot_top_of_step (hN : N.GoodAt S)
    (hB : N.HasBotExtensionOn S) {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y)
    (hstep : ∀ w : Fin N.top.card → Label.{u},
      N.top.rows.IsLawfulBelow (univ.erase x, m + 1) (fun d ↦ w d) →
      ∃ w' : Fin N.top.card → Label.{u},
        N.top.rows.IsLawfulBelow (univ.erase x, m + 1) (fun d ↦ w' d) ∧
        N.top.rows.IsLawfulBelow (univ.erase y, m + 1) (fun d ↦ w' d) ∧
        (∀ d ∈ N.top.toCellScheme.below (univ.erase x, m + 1), w' d = w d) ∧
        S fun d ↦ w' (Fin.castAdd _ (N.embed d))) :
    N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ.erase x, m + 1) (univ, m + 1) ⊥
      fun _ ↦ ⊥ := by
  intro w hw _ _
  obtain ⟨w', hw'x, hw'y, hw'w, hw'S⟩ := hstep w hw
  obtain ⟨r, hr, hrw⟩ := hN.exists_isLawfulBelow_top_of_coatoms hB hx hy hxy w' hw'x hw'y hw'S
  refine ⟨r, hr, fun d hd ↦ ?_, fun _ ↦ by simp⟩
  have hdx : (d : Fin N.top.card) ∈ N.top.toCellScheme.below (univ.erase x, m + 1) :=
    hd.elim id id
  rw [hrw d (.inl hdx), hw'w _ hdx]

/-- **The lift at the grade `m + 1` from a coatom, with the bottom step at the cap `⊥`**: the
one-grade lift with the degenerate triple of the coatom at `⊥` and the triple of the top step at the
positive caps (`ProfileTower.Lvl.GoodAt.extendsFromBoundary_top`). -/
theorem Lvl.GoodAt.cappedLift_top_succ_of_bot (hN : N.GoodAt S) (hm : 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hbot : N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ.erase x, m + 1)
      (univ, m + 1) ⊥ fun _ ↦ ⊥) :
    N.top.rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hlift := hN.cappedLift_top_le hx le_rfl
  -- A cell at `(univ, m + 1)`.
  obtain ⟨i₀, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
    (S := N.S) (k := m + 1) (p := fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _))
  -- A cell at `(univ.erase x, m + 1)`.
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq (univ.erase x, m + 1)
    ⟨I.erase_mem_faces hx, by omega, show m + 1 ≤ #(univ.erase x) by rw [hcard]⟩
    (Seed.ne_univ_erase x)
  refine Rows.cappedLift_of_boundaries_short (C := univ.erase x) (B := univ) (j := m)
    (U₀ := (univ.erase x, m + 1)) (V₀ := (univ.erase x, m + 1))
    (O₀ := (univ.erase x, m + 1))
    (U := (univ.erase x, m + 1)) (V := (univ, m)) (O := (univ.erase x, m))
    (erase_subset _ _) ⟨Fin.castAdd _ (N.embed c), ?_⟩ hlift le_rfl le_rfl le_rfl
    ⟨erase_subset _ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩ (fun d hdU _ ↦ hdU)
    (Rows.cappedLift_refl _) (Rows.cappedLift_refl _) hbot
    le_rfl ⟨subset_rfl, by omega⟩ ⟨subset_univ _, le_rfl⟩ ⟨erase_subset _ _, le_rfl⟩
    ⟨subset_rfl, by omega⟩ (fun d hdU hdV ↦ ⟨hdU.1, hdV.2⟩) (Rows.cappedLift_refl _) hlift
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  · rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hN.gradedIndex_embed, hc]
  · obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := N.S) (k := m + 1) (hS := N.not_le) hu
    exact ⟨Scheme.isConsistent_fieldLayer (hS := N.not_le) hN.consistent _,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := N.not_le) i _).1,
      fun d ↦ (Scheme.isShort_ne_top_row_fieldLayer (hS := N.not_le) i _).2,
      fun h hh hs hbot ↦ hN.extendsFromBoundary_top hx hy hxy hu hh hs hbot⟩

variable (S) in
/-- **The bottom step at the top**: from either coatom at the grade `m + 1`, every labelling lawful
below it agrees there with one lawful below both coatoms whose amalgam profile lies in `S`. -/
def Lvl.TopBotStep (N : Lvl I m) : Prop :=
  ∀ x ∈ (Pts : Finset (Fin (m + 2))), ∀ y ∈ (Pts : Finset (Fin (m + 2))), x ≠ y →
    ∀ w : Fin N.top.card → Label.{u},
      N.top.rows.IsLawfulBelow (univ.erase x, m + 1) (fun d ↦ w d) →
      ∃ w' : Fin N.top.card → Label.{u},
        N.top.rows.IsLawfulBelow (univ.erase x, m + 1) (fun d ↦ w' d) ∧
        N.top.rows.IsLawfulBelow (univ.erase y, m + 1) (fun d ↦ w' d) ∧
        (∀ d ∈ N.top.toCellScheme.below (univ.erase x, m + 1), w' d = w d) ∧
        S fun d ↦ w' (Fin.castAdd _ (N.embed d))

/-- **The lift at the grade `m + 1` from a coatom from the bottom step.** -/
theorem Lvl.GoodAt.cappedLift_top_succ_of_step (hN : N.GoodAt S) (hB : N.HasBotExtensionOn S)
    (hstep : N.TopBotStep S) (hm : 1 ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    N.top.rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  exact hN.cappedLift_top_succ_of_bot hm hx
    (hN.extendsFromBoundary_bot_top_of_step hB hx hy hxy (hstep x hx y hy hxy))

/-- **The top layer over a level good on `S` is bountiful**, from the extension at `⊥` on `S` and
the bottom step at the top. -/
theorem Lvl.GoodAt.isBountiful_top_of_step (hN : N.GoodAt S) (hB : N.HasBotExtensionOn S)
    (hstep : N.TopBotStep S) (hm : 1 ≤ m) :
    N.top.rows.IsBountiful := by
  have hfull {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
      (j : ℕ) (hj : j ≤ #(univ.erase x)) :
      N.top.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rw [Seed.card_erase] at hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hN.cappedLift_top_le hx (by omega)
    · exact hN.cappedLift_top_succ_of_step hB hstep hm hx
  have hfaces : N.top.toCellScheme.faces = I.amalgam.toCellScheme.faces := hN.faces
  have hgf : N.top.toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
    unfold CellScheme.gradedFaces
    rw [hfaces]
  exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last (m + 1))
    (b := Fin.castSucc (Fin.last m)) (mem_univ _) (mem_univ _)
    (fun B hB hne ↦ I.subset_or_subset B (hfaces ▸ hB) hne)
    (hfaces ▸ I.erase_last_mem_faces)
    (hfaces ▸ I.erase_castSucc_mem_faces)
    (fun X Y hX hY h hYne ↦ hN.cappedLift_top_old (hgf ▸ hX) (hgf ▸ hY) h hYne)
    (hfull (by simp)) (hfull (by simp))

/-- **The top layer over a level good on `S` is legal below the full grade.** -/
theorem Lvl.GoodAt.isLegalBelowFullGrade_top_of_step (hN : N.GoodAt S)
    (hB : N.HasBotExtensionOn S) (hstep : N.TopBotStep S) (hm : 1 ≤ m) :
    N.top.IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_fieldLayer hN.wf (by omega) (by omega)
  isCoded := Scheme.isCoded_fieldLayer hN.coded
  isConsistent := Scheme.isConsistent_fieldLayer hN.consistent
  isBountiful := hN.isBountiful_top_of_step hB hstep hm
  grade_lt := hN.grade_top_lt
  exists_gradedIndex_eq := hN.exists_gradedIndex_eq_top

/-- **The glued labelling extends to a lawful section of the top layer**, when its amalgam profile
lies in `S`. -/
theorem Lvl.GoodAt.exists_isLawful_top_on (hN : N.GoodAt S) (hB : N.HasBotExtensionOn S)
    (hlab : S I.amalgam.label) :
    ∃ q : Fin N.top.card → Label.{u}, N.top.rows.IsLawful q ∧
      ∀ d, q (N.topEmbed d) = I.amalgam.label d := by
  classical
  set w : Fin N.top.card → Label.{u} :=
    Function.extend N.topEmbed I.amalgam.label fun _ ↦ ⊥ with hw
  have hwe (d : Fin I.amalgam.card) : w (N.topEmbed d) = I.amalgam.label d :=
    N.topEmbed.injective.extend_apply _ _ d
  have hlaw (z : Fin (m + 2)) :
      N.top.rows.IsLawfulBelow (univ.erase z, m + 1) fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (S := N.S) (k := m + 1)
      (r := fun i ↦ N.S.fieldRow (m + 1) (N.S.catalogueEntry (m + 1) i))
      (h := N.not_le) (v := w)
      (fun h' ↦ Seed.ne_univ_erase z (univ_subset_iff.mp h'.1))).mpr ?_
    refine (hN.isLawfulBelow_old_iff (w := fun e ↦ w (Fin.castAdd _ e))
      (Seed.ne_univ_erase z)).mpr ?_
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase z, m + 1))
      (w := I.amalgam.label) (w' := fun d ↦ w (Fin.castAdd _ (N.embed d)))
      fun d _ ↦ (hwe d).symm).mp (I.amalgam.isLawful.isLawfulBelow _)
  obtain ⟨r, hr, hrw⟩ := hN.exists_isLawfulBelow_top_of_coatoms hB (x := Fin.last (m + 1))
    (y := Fin.castSucc (Fin.last m)) (by simp) (by simp) Seed.last_ne_castSucc w
    (hlaw _) (hlaw _) (by convert hlab using 1; funext d; exact hwe d)
  have hall (z : Fin N.top.card) : z ∈ N.top.toCellScheme.below (univ, m + 1) :=
    ⟨subset_univ _, by
      have := hN.grade_top_lt z
      -- The second component of the graded index is the grade.
      change N.top.toCellScheme.grade z ≤ m + 1
      omega⟩
  refine ⟨fun z ↦ r ⟨z, hall z⟩, hr.isLawful hall, fun d ↦ ?_⟩
  rw [← hwe d]
  refine hrw ⟨N.topEmbed d, hall _⟩ ?_
  rcases I.scope_subset_or (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m)) (by simp)
    (by simp) Seed.last_ne_castSucc d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hN.gradedIndex_topEmbed]
    exact ⟨h, by have := (hall (N.topEmbed d)).2; rwa [hN.gradedIndex_topEmbed] at this⟩
  · refine .inr ?_
    rw [CellScheme.mem_below, hN.gradedIndex_topEmbed]
    exact ⟨h, by have := (hall (N.topEmbed d)).2; rwa [hN.gradedIndex_topEmbed] at this⟩

/-- **The completion below the full grade over a level good on `S`** at the grade `m`, from the
extension at `⊥` on `S`, the bottom step at the top, and the glued labelling in `S`. -/
noncomputable def Lvl.GoodAt.completion_of_step (hN : N.GoodAt S) (hB : N.HasBotExtensionOn S)
    (hstep : N.TopBotStep S) (hlab : S I.amalgam.label) (hm : 1 ≤ m) :
    CompletionBelowFullGrade I where
  scheme := N.top
  embed := N.topEmbed
  isLowerEmbedding := hN.isLowerEmbedding_top
  scope_embed d := congrArg Prod.fst (hN.gradedIndex_topEmbed d)
  comap_rows := hN.comap_rows_top
  mem_range_embed := hN.mem_range_topEmbed
  faces_eq := hN.faces
  isLegalBelowFullGrade := hN.isLegalBelowFullGrade_top_of_step hB hstep hm
  label := (hN.exists_isLawful_top_on hB hlab).choose
  isLawful := (hN.exists_isLawful_top_on hB hlab).choose_spec.1
  label_embed := (hN.exists_isLawful_top_on hB hlab).choose_spec.2

/-! ### The same over good levels -/

/-- `ProfileTower.Lvl.GoodAt.exists_isLawfulBelow_top` over a good level. -/
theorem Lvl.Good.exists_isLawfulBelow_top (hN : N.Good) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hy : y ∈ (Pts : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {w : Fin N.S.card → Label.{u}}
    (hwU : N.S.rows.IsLawfulBelow (univ.erase x, m + 1) fun d ↦ w d)
    (hwV : N.S.rows.IsLawfulBelow (univ, m) fun d ↦ w d)
    {a : Fin N.S.card → Label.{u}} (ha : N.S.rows.IsLawful a) {h : Label.{u}}
    (hh : IsSelfVisible (m + 1) h)
    (hag : ∀ e, e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
      e ∈ N.S.toCellScheme.below (univ, m) → min (w e) h = min (a e) h) :
    ∃ g : Fin N.S.card → Label.{u},
      N.S.rows.IsLawfulBelow (univ, m + 1) (fun d ↦ g d) ∧
      (∀ e, e ∈ N.S.toCellScheme.below (univ.erase x, m + 1) ∨
        e ∈ N.S.toCellScheme.below (univ, m) → g e = w e) ∧
      ∀ e ∈ N.S.toCellScheme.below (univ, m + 1), min (g e) h = min (a e) h :=
  (hN.goodAt fun _ ↦ True).exists_isLawfulBelow_top hx hy hxy hwU hwV ha hh hag

/-- `ProfileTower.Lvl.GoodAt.extendsFromBoundary_top` over a good level. -/
theorem Lvl.Good.extendsFromBoundary_top (hN : N.Good) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hy : y ∈ (Pts : Finset (Fin (m + 2))))
    (hxy : x ≠ y) {u : Fin N.top.card}
    (hu : N.top.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), m + 1))
    {h : Label.{u}} (hh : IsSelfVisible (m + 1) h) (hs : IsShort (m + 1) h) (hbot : ⊥ < h) :
    N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ, m) (univ, m + 1) h
      (N.top.rows.rowBelow u hu) :=
  (hN.goodAt fun _ ↦ True).extendsFromBoundary_top hx hy hxy hu hh hs hbot

/-- `ProfileTower.Lvl.GoodAt.extendsFromBoundary_bot_top` over a good level. -/
theorem Lvl.Good.extendsFromBoundary_bot_top (hN : N.Good) (hB : N.HasBotExtension)
    {x y : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hy : y ∈ (Pts : Finset (Fin (m + 2)))) (hxy : x ≠ y) :
    N.top.rows.ExtendsFromBoundary (univ.erase x, m + 1) (univ.erase y, m + 1) (univ, m + 1) ⊥
      fun _ ↦ ⊥ :=
  (hN.goodAt fun _ ↦ True).extendsFromBoundary_bot_top hB hx hy hxy

/-- `ProfileTower.Lvl.GoodAt.cappedLift_top_old` over a good level. -/
theorem Lvl.Good.cappedLift_top_old (hN : N.Good) {X Y : Finset (Fin (m + 2)) × ℕ}
    (hX : X ∈ I.amalgam.toCellScheme.gradedFaces) (hY : Y ∈ I.amalgam.toCellScheme.gradedFaces)
    (h : X ≤ Y) (hY1 : Y.1 ≠ univ) : N.top.rows.CappedLift h :=
  (hN.goodAt fun _ ↦ True).cappedLift_top_old hX hY h hY1

/-- `ProfileTower.Lvl.GoodAt.cappedLift_top_le` over a good level. -/
theorem Lvl.Good.cappedLift_top_le (hN : N.Good) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {j : ℕ} (hj : j ≤ m) :
    N.top.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩ :=
  (hN.goodAt fun _ ↦ True).cappedLift_top_le hx hj

/-- `ProfileTower.Lvl.GoodAt.cappedLift_top_succ` over a good level. -/
theorem Lvl.Good.cappedLift_top_succ (hN : N.Good) (hB : N.HasBotExtension) (hm : 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    N.top.rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  (hN.goodAt fun _ ↦ True).cappedLift_top_succ hB hm hx

/-- `ProfileTower.Lvl.GoodAt.isBountiful_top` over a good level. -/
theorem Lvl.Good.isBountiful_top (hN : N.Good) (hB : N.HasBotExtension) (hm : 1 ≤ m) :
    N.top.rows.IsBountiful :=
  (hN.goodAt fun _ ↦ True).isBountiful_top hB hm

/-- `ProfileTower.Lvl.GoodAt.grade_lt` over a good level. -/
theorem Lvl.Good.grade_lt (hN : N.Good) (z : Fin N.S.card) : N.S.toCellScheme.grade z < m + 2 :=
  (hN.goodAt fun _ ↦ True).grade_lt z

/-- `ProfileTower.Lvl.GoodAt.grade_top_lt` over a good level. -/
theorem Lvl.Good.grade_top_lt (hN : N.Good) (z : Fin N.top.card) :
    N.top.toCellScheme.grade z < m + 2 :=
  (hN.goodAt fun _ ↦ True).grade_top_lt z

/-- `ProfileTower.Lvl.GoodAt.exists_gradedIndex_eq_top` over a good level. -/
theorem Lvl.Good.exists_gradedIndex_eq_top (hN : N.Good) (X : Finset (Fin (m + 2)) × ℕ)
    (hX : X ∈ N.top.toCellScheme.gradedFaces) (hX2 : X.2 < m + 2) :
    ∃ d, N.top.toCellScheme.gradedIndex d = X :=
  (hN.goodAt fun _ ↦ True).exists_gradedIndex_eq_top X hX hX2

/-- `ProfileTower.Lvl.GoodAt.isLegalBelowFullGrade_top` over a good level. -/
theorem Lvl.Good.isLegalBelowFullGrade_top (hN : N.Good) (hB : N.HasBotExtension) (hm : 1 ≤ m) :
    N.top.IsLegalBelowFullGrade :=
  (hN.goodAt fun _ ↦ True).isLegalBelowFullGrade_top hB hm

/-- `ProfileTower.Lvl.GoodAt.isLowerEmbedding_top` over a good level. -/
theorem Lvl.Good.isLowerEmbedding_top (hN : N.Good) :
    I.amalgam.toCellScheme.IsLowerEmbedding N.top.toCellScheme N.topEmbed :=
  (hN.goodAt fun _ ↦ True).isLowerEmbedding_top

/-- `ProfileTower.Lvl.GoodAt.comap_rows_top` over a good level. -/
theorem Lvl.Good.comap_rows_top (hN : N.Good) :
    N.top.rows.comap hN.isLowerEmbedding_top = I.amalgam.rows :=
  (hN.goodAt fun _ ↦ True).comap_rows_top

/-- `ProfileTower.Lvl.GoodAt.gradedIndex_topEmbed` over a good level. -/
theorem Lvl.Good.gradedIndex_topEmbed (hN : N.Good) (d : Fin I.amalgam.card) :
    N.top.toCellScheme.gradedIndex (N.topEmbed d) = I.amalgam.toCellScheme.gradedIndex d :=
  (hN.goodAt fun _ ↦ True).gradedIndex_topEmbed d

/-- `ProfileTower.Lvl.GoodAt.mem_range_topEmbed` over a good level. -/
theorem Lvl.Good.mem_range_topEmbed (hN : N.Good) (z : Fin N.top.card)
    (hz : N.top.toCellScheme.scope z ≠ univ) : z ∈ Set.range N.topEmbed :=
  (hN.goodAt fun _ ↦ True).mem_range_topEmbed z hz

/-- `ProfileTower.Lvl.GoodAt.exists_isLawful_top` over a good level. -/
theorem Lvl.Good.exists_isLawful_top (hN : N.Good) (hB : N.HasBotExtension) :
    ∃ q : Fin N.top.card → Label.{u}, N.top.rows.IsLawful q ∧
      ∀ d, q (N.topEmbed d) = I.amalgam.label d :=
  (hN.goodAt fun _ ↦ True).exists_isLawful_top hB

/-- `ProfileTower.Lvl.GoodAt.completion` over a good level. -/
noncomputable def Lvl.Good.completion (hN : N.Good) (hB : N.HasBotExtension) (hm : 1 ≤ m) :
    CompletionBelowFullGrade I :=
  (hN.goodAt fun _ ↦ True).completion hB hm

end Top

/-! ### Every seed has a completion below the full grade
-/

/-- **Every seed on `m + 2 ≥ 5` points has a completion below the full grade**: the level at the
grade `m` (`ProfileTower.lvl`, good by `ProfileTower.lvl_good` and `Lvl.Good.next`, extending at `⊥`
by `Lvl.Good.hasBotExtension_next`) and the canonical field layer at the grade `m + 1`
(`Lvl.Good.completion`). -/
theorem nonempty_completionBelowFullGrade_of_three_le (I : Seed.{u} α m) (hm : 3 ≤ m) :
    Nonempty (CompletionBelowFullGrade I) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hL := lvl_good (I := I) (by omega) j (by omega)
  exact ⟨(hL.next (by omega)).completion hL.hasBotExtension_next (by omega)⟩

end VaughtConjecture.ProfileTower

namespace VaughtConjecture

/-- **Every seed has a completion below the full grade**, at every arity `m`: the completion of the
tower at `m ≤ 2` (`Seed.nonempty_completionBelowFullGrade_of_le_two`), and the levels of
rank-normalized profiles with the top field layer at `m ≥ 3`
(`ProfileTower.nonempty_completionBelowFullGrade_of_three_le`). -/
theorem Seed.nonempty_completionBelowFullGrade {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) :
    Nonempty (CompletionBelowFullGrade I) := by
  rcases le_or_gt m 2 with hm | hm
  · exact I.nonempty_completionBelowFullGrade_of_le_two hm
  · exact ProfileTower.nonempty_completionBelowFullGrade_of_three_le I hm

/-- **The coatom extension property with apex at every stage that is zero or a limit**
(`StageType.HasApexCoatomExtensions.of_completionBelowFullGrade`,
`Seed.nonempty_completionBelowFullGrade`). -/
theorem StageType.hasApexCoatomExtensions {α : Ordinal.{u}} (hα : Order.IsSuccPrelimit α) :
    StageType.HasApexCoatomExtensions.{u} α :=
  StageType.HasApexCoatomExtensions.of_completionBelowFullGrade hα
    fun _ _ _ _ _ _ _ _ ↦ Seed.nonempty_completionBelowFullGrade _

end VaughtConjecture

end

-- VaughtConjecture.Extension.ProfileBotKeeping
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.BotKeeping
-- import VaughtConjecture.Extension.ProfileTowerCompletion

/-!
# Level bot-keeping of the profile tower

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade at every arity).

Every seed has a bot-keeping completion below the full grade
(`CompletionBelowFullGrade.BotKeeping`), through the profile tower.  Compiled in this repository
(theorem named):

* **The tower section keeps the bottoms** (`Seed.towerSection_rowAt_eq_bot`): at a cell of full
  scope of `T j` where the tower section of `w` is not `⊥`, the row reads every old cell where `w`
  is `⊥` as `⊥`.  The decoded layer is the upper decoder (which sends `⊥` to `⊥`,
  `Label.upperDecoderAt_bot`) at the agreement height of the orbit code of the splice with the
  catalogue entry, `⊥` when the two differ in their bottoms
  (`Label.eq_bot_of_agreementHeight_ne_bot`); the row of the new cell at an old cell is the entry.
* **Section bot-keeping of the levels** (`ProfileTower.Lvl.SectionBotKeeping`,
  `ProfileTower.base_sectionBotKeeping`, `ProfileTower.Lvl.Good.sectionBotKeeping_next`,
  `ProfileTower.lvl_sectionBotKeeping`): for every profile `P`, at a cell of full scope where the
  section of `P` is not `⊥`, the row reads every old cell where `P` is `⊥` as `⊥`.  At the next
  level the section at an old cell of the level is the upper decoder of the section of the code
  of `P` (whose bottoms contain those of `P`, `ProfileTower.code_eq_bot`), and at a new cell the
  upper decoder of an agreement height; the row of a new cell at an old cell is its profile (the
  section is literal at the old cells).
* **Level bot-keeping** (`ProfileTower.Lvl.Good.exists_botKeeping`): a good level at the grade
  `m` with section bot-keeping has a lawful section literal on the amalgam that is bot-keeping:
  the section of the amalgam labelling at the cells of grade at most `m`, and the amalgam labels at
  the old cells of the grade `m + 1`, glued over the two coatoms at the grade `m + 1` and
  `(univ, m)` (`CellScheme.Rows.IsLawfulBelow.glue₃`).
* **Every seed has a bot-keeping completion** (`Seed.exists_botKeeping`): at `m ≤ 2` the tower
  (`Seed.exists_botKeeping_of_le_two`), at `m ≥ 3` the completion over the good level
  (`ProfileTower.exists_botKeeping_of_three_le`, through
  `CompletionBelowFullGrade.exists_botKeeping_of_eq_fieldLayer`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

/-! ### The tower section keeps the bottoms -/

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) (B : ℕ)

/-- **The tower section keeps the bottoms**: at a cell of full scope of `T j` where the tower
section of `w` is not `⊥`, the row reads every old cell where `w` is `⊥` as `⊥`. -/
theorem towerSection_rowAt_eq_bot : ∀ (j : ℕ) (w : Fin I.amalgam.card → Label.{u})
    (u : Fin (I.tower j).card) (d : Fin I.amalgam.card),
    (I.tower j).toCellScheme.scope u = univ → I.towerSection B j w u ≠ ⊥ → w d = ⊥ →
      (I.tower j).rowAt u (I.towerEmbed j d) = ⊥
  | 0, _, u, _, hsu, _, _ => absurd hsu (I.scope_ne_univ u)
  | j + 1, w, u, d, hsu, hu, hd => by
    change Fin ((I.tower j).card + ((I.tower j).catalogue (j + 1)).card) at u
    rw [towerEmbed_succ]
    induction u using Fin.addCases with
    | left u' =>
      rw [towerSection_castAdd] at hu
      have hsu' : (I.tower j).toCellScheme.scope u' = univ :=
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ u').symm.trans hsu
      change ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).rowAt
        (Fin.castAdd _ u') (Fin.castAdd _ (I.towerEmbed j d)) = ⊥
      exact (Scheme.rowAt_appendFullCells_castAdd u' _).trans
        (towerSection_rowAt_eq_bot j w u' d hsu' hu hd)
    | right i =>
      rw [towerSection_natAdd] at hu
      have hah : agreementHeight ((I.tower j).fieldGrid (j + 1))
          (orbitCode (j + 1) (I.layerSplice j (I.towerSection B j w)))
          ((I.tower j).catalogueEntry (j + 1) i) ≠ ⊥ := fun h ↦ hu (by
        unfold layerSection
        rw [h]
        exact upperDecoderAt_bot)
      change ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).rowAt
        (Fin.natAdd _ i) (Fin.castAdd _ (I.towerEmbed j d)) = ⊥
      by_cases hm : (Fin.castAdd _ (I.towerEmbed j d) :
          Fin ((I.tower j).card + ((I.tower j).catalogue (j + 1)).card)) ∈
          ((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).toCellScheme.below
            (((I.tower j).fieldLayer (j + 1) (I.not_univ_succ_le_tower j)).toCellScheme.gradedIndex
              (Fin.natAdd _ i))
      · rw [Scheme.rowAt_of_mem hm, Scheme.fieldLayer_row_natAdd, Scheme.fieldRow_castAdd]
        refine Label.eq_bot_of_agreementHeight_ne_bot (bot_mem_grid _ _) hah ?_
        rw [orbitCode_eq_bot_iff]
        change CellScheme.splice _ (j + 1) (fun _ ↦ ⊥) (I.towerSection B j w)
          (I.towerEmbed j d) = ⊥
        unfold CellScheme.splice
        split_ifs
        · rw [towerSection_towerEmbed]
          exact hd
        · rfl
      · exact Scheme.rowAt_of_notMem hm

end Seed

/-! ### Section bot-keeping of the levels -/

namespace ProfileTower

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **Section bot-keeping** of a level: for every profile `P`, at a cell of full scope where the
section of `P` is not `⊥`, the row reads every old cell where `P` is `⊥` as `⊥`. -/
def Lvl.SectionBotKeeping {g : ℕ} (L : Lvl I g) : Prop :=
  ∀ (P : Prof I) (u : Fin L.S.card) (d : Fin I.amalgam.card), L.S.toCellScheme.scope u = univ →
    L.σ P u ≠ ⊥ → P d = ⊥ → L.S.rowAt u (L.embed d) = ⊥

variable (I) in
/-- The base level has section bot-keeping (`Seed.towerSection_rowAt_eq_bot`). -/
theorem base_sectionBotKeeping : (base I).SectionBotKeeping :=
  fun P u d hsu hu hd ↦ I.towerSection_rowAt_eq_bot (bound I) 2 P u d hsu hu hd

/-- The code of a profile has the bottoms of the profile. -/
theorem code_eq_bot {k : ℕ} {P : Prof I} {d : Fin I.amalgam.card} (hd : P d = ⊥) :
    code k P d = ⊥ := by
  rw [orbitCode_eq_bot_iff]
  unfold hat CellScheme.splice
  split_ifs
  · exact hd
  · rfl

/-- **The next level of a good level keeps section bot-keeping.** -/
theorem Lvl.Good.sectionBotKeeping_next {g : ℕ} {L : Lvl I g} (hL : L.Good)
    (hS : L.SectionBotKeeping) : L.next.SectionBotKeeping := by
  intro P u d hsu hu hd
  change Fin (L.S.card + (cat I (g + 1)).card) at u
  rw [Lvl.next_embed_apply]
  change L.nextS.rowAt u (Fin.castAdd _ (L.embed d)) = ⊥
  induction u using Fin.addCases with
  | left u' =>
    have hsu' : L.S.toCellScheme.scope u' = univ :=
      (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ u').symm.trans hsu
    have hg : L.S.toCellScheme.grade u' ≤ g := (L.inv u').resolve_right (not_not.mpr hsu')
    have hu' : L.σ (code (g + 1) P) u' ≠ ⊥ := by
      intro h
      apply hu
      change L.nextσ P (Fin.castAdd _ u') = ⊥
      have hg' : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade
          (Fin.castAdd _ u') ≤ g + 1 := by
        rw [Scheme.appendFullCellsScheme_grade_castAdd]
        omega
      unfold Lvl.nextσ
      rw [ite_eq_left hg']
      unfold Lvl.Φ
      rw [Fin.append_left, h, upperDecoderAt_bot]
    exact (Scheme.rowAt_appendFullCells_castAdd u' _).trans
      (hS _ u' d hsu' hu' (code_eq_bot hd))
  | right i =>
    have hah : agreementHeight (grid (g + 1) (bound I)) (code (g + 1) P) (entry I (g + 1) i)
        ≠ ⊥ := by
      intro h
      apply hu
      change L.nextσ P (Fin.natAdd _ i) = ⊥
      have hg' : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade
          (Fin.natAdd _ i) ≤ g + 1 := by
        rw [Scheme.appendFullCellsScheme_grade_natAdd]
      unfold Lvl.nextσ
      rw [ite_eq_left hg']
      unfold Lvl.Φ
      rw [Fin.append_right, h, upperDecoderAt_bot]
    have hentry : entry I (g + 1) i d = ⊥ :=
      Label.eq_bot_of_agreementHeight_ne_bot (bot_mem_grid _ _) hah (code_eq_bot hd)
    by_cases hm : (Fin.castAdd _ (L.embed d) : Fin (L.S.card + (cat I (g + 1)).card)) ∈
        L.nextS.toCellScheme.below (L.nextS.toCellScheme.gradedIndex (Fin.natAdd _ i))
    · rw [Scheme.rowAt_of_mem hm, Scheme.appendFullCells_row_natAdd]
      unfold Lvl.Φ
      rw [Fin.append_left, hL.literal]
      exact hentry
    · exact Scheme.rowAt_of_notMem hm

variable (I) in
/-- **Every good level up to the grade `m` has section bot-keeping.** -/
theorem lvl_sectionBotKeeping (hm : 2 ≤ m) : (j : ℕ) → j + 2 ≤ m → (lvl I j).SectionBotKeeping
  | 0, _ => base_sectionBotKeeping I
  | j + 1, hj => (lvl_good hm j (by omega)).sectionBotKeeping_next
      (lvl_sectionBotKeeping hm j (by omega))

/-! ### Level bot-keeping -/

/-- **Level bot-keeping**: a good level at the grade `m` with section bot-keeping has a lawful
section, literal on the amalgam, that is bot-keeping: the section of the amalgam labelling at the
cells of grade at most `m`, the amalgam labels at the old cells of the grade `m + 1`. -/
theorem Lvl.Good.exists_botKeeping {N : Lvl I m} (hN : N.Good) (hS : N.SectionBotKeeping) :
    ∃ p : Fin N.S.card → Label.{u}, N.S.rows.IsLawful p ∧
      (∀ d, p (N.embed d) = I.amalgam.label d) ∧ N.S.BotKeeping p := by
  classical
  set P₀ : Prof I := I.amalgam.label
  set p : Fin N.S.card → Label.{u} := fun z ↦
    if N.S.toCellScheme.grade z ≤ m then N.σ P₀ z
    else Function.extend N.embed I.amalgam.label (fun _ ↦ ⊥) z with hp_def
  have hpe (d : Fin I.amalgam.card) : p (N.embed d) = I.amalgam.label d := by
    by_cases hg : N.S.toCellScheme.grade (N.embed d) ≤ m
    · rw [hp_def]
      simp only [hg, ite_true]
      exact hN.literal P₀ d
    · rw [hp_def]
      simp only [hg, ite_false]
      exact N.embed.injective.extend_apply _ _ d
  have hcut : IsCutLawful I m P₀ :=
    ⟨I.amalgam.isLawful.isLawfulBelow _, I.amalgam.isLawful.isLawfulBelow _⟩
  have hold (z : Fin (m + 2)) :
      N.S.rows.IsLawfulBelow (univ.erase z, m + 1) fun e ↦ p e := by
    refine (hN.isLawfulBelow_old_iff (w := p) (Seed.ne_univ_erase z)).mpr ?_
    exact (CellScheme.Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase z, m + 1))
      (w := I.amalgam.label) (w' := fun d ↦ p (N.embed d)) fun d _ ↦ (hpe d).symm).mp
      (I.amalgam.isLawful.isLawfulBelow _)
  have hlow : N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), m) fun e ↦ p e := by
    refine (CellScheme.Rows.isLawfulBelow_congr (R := N.S.rows)
      (X := ((univ : Finset (Fin (m + 2))), m)) (w := fun z ↦ N.σ P₀ z) (w' := p)
      fun z hz ↦ ?_).mp (hN.lawful P₀ hcut)
    have hz' : N.S.toCellScheme.grade z ≤ m := hz.2
    rw [hp_def]
    simp only [hz', ite_true]
  have hglue : N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), m + 1) fun e ↦ p e :=
    CellScheme.Rows.IsLawfulBelow.glue₃ (U := (univ.erase (Fin.last (m + 1)), m + 1))
      (V := ((univ : Finset (Fin (m + 2))), m))
      (W := (univ.erase (Fin.castSucc (Fin.last m)), m + 1)) (hold _) hlow (hold _)
      (hN.mem_below_cover (by simp) (by simp) Seed.last_ne_castSucc)
  have hall (z : Fin N.S.card) :
      z ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 1) :=
    ⟨subset_univ _, by
      have := hN.grade_lt z
      change N.S.toCellScheme.grade z ≤ m + 1
      omega⟩
  refine ⟨p, hglue.isLawful hall, hpe, fun u y hsu hu hsy hy ↦ ?_⟩
  have hg : N.S.toCellScheme.grade u ≤ m := (N.inv u).resolve_right (not_not.mpr hsu)
  have hu' : N.σ P₀ u ≠ ⊥ := by
    rw [hp_def] at hu
    simpa only [hg, ite_true] using hu
  obtain ⟨d, rfl⟩ := hN.mem_range y hsy
  rw [hpe] at hy
  exact hS P₀ u d hsu hu' hy

/-- **Every seed on `m + 2 ≥ 5` points has a bot-keeping completion below the full grade**: the
completion over the good level at the grade `m` (`ProfileTower.Lvl.Good.completion`), relabelled
through its top field layer (`CompletionBelowFullGrade.exists_botKeeping_of_eq_fieldLayer`). -/
theorem exists_botKeeping_of_three_le (I : Seed.{u} α m) (hm : 3 ≤ m) :
    ∃ F : CompletionBelowFullGrade I, F.BotKeeping := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hL := lvl_good (I := I) (by omega) j (by omega)
  have hN := hL.next (by omega)
  have hS := hL.sectionBotKeeping_next (lvl_sectionBotKeeping I (by omega) j (by omega))
  obtain ⟨p, hp, hpe, hpb⟩ := hN.exists_botKeeping hS
  exact (hN.completion hL.hasBotExtension_next (by omega)).exists_botKeeping_of_eq_fieldLayer
    (hS := (lvl I j).next.not_le) rfl hp hpb fun d x hx ↦ by
      obtain rfl : x = (lvl I j).next.embed d := Fin.ext hx.symm
      exact hpe d

end ProfileTower

/-- **Every seed has a bot-keeping completion below the full grade.** -/
theorem Seed.exists_botKeeping {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m) :
    ∃ F : CompletionBelowFullGrade I, F.BotKeeping := by
  rcases le_or_gt m 2 with hm | hm
  · exact I.exists_botKeeping_of_le_two hm
  · exact ProfileTower.exists_botKeeping_of_three_le I hm

end VaughtConjecture

end

-- VaughtConjecture.Continuation.TiedRootCapRootBottom
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.TiedRootCapRootBottomBase
-- import VaughtConjecture.Extension.ProfileBotKeeping
-- import VaughtConjecture.Realization.Model

/-!
# Acquisition of caps respecting the root bottoms, from bot-keeping completions

Roadmap, Layer 3 ((R3) of the table of 3.4) and Layer 4 (cover-hollowness).

`Realization.RootBottomAcquisition` is hollow acquisition of the marked-cap contexts with root
offsets below the grade of the cap and the cap reading the root cells labelled `⊥` as `⊥`
(`TiedRootCapRelabel.MarkedCapContextBelow'`).  This file proves it from one explicit hypothesis:
every seed has a bot-keeping completion below the full grade
(`CompletionBelowFullGrade.BotKeeping`).

* **Synchronization with forcing** (`Realization.IsModel.exists_forcing_floor`, compiled in this
  repository (theorem named)): every occurrence is a literal face of an occurrence of top grade
  above `x.arity + 1` and above a given `K`, at which the threshold `x.arity + 1` is forced at
  every root cell labelled `⊤` (by covering, unbounded growth and cover-hollowness,
  `Realization.IsTopAnchor`).
* **The bottom pattern of a bot-keeping coface** (`StageType.markedCapContextBelow'_of_botKeeping`,
  compiled): over a legal `p₀` with a root face `p` along `h₀`, forcing at the root tops, and a cell
  labelled `⊤` of a grade `G` above `n + 1` and above the root offsets, every coface `q` of `p₀`
  with the scheme and bottom pattern of a coface `qs` whose cells of full scope that are its apex
  or not labelled `⊥` read the cells of proper scope labelled `⊥` as `⊥`, is in
  `MarkedCapContextBelow'` along `h₀.trans Fin.castSuccEmb`.  A top cap of `q` has full scope and
  grade at least `G`; it is `⊤`, so not `⊥` in `qs` below the full grade (the bottom pattern); the
  marker inequality at the root tops passes by forcing
  (`StageType.IsMarker.visibilityReplace_le_of_forcesThreshold`).
* **Acquisition** (`Realization.rootBottomAcquisition_of_botKeeping`, compiled): under
  `hcomp : ∀ α m (I : Seed α m), ∃ F : CompletionBelowFullGrade I, F.BotKeeping`,
  `Realization.RootBottomAcquisition` holds.  Synchronize the root to an occurrence `Z`
  (forcing, top grade above `n + 1` and the root offsets); extend `Z` by one point (high-arity
  dominance at `0`) to `Z₁` of type `q₀`, a coface of the type of `Z`; take a bot-keeping
  completion of the seed of `q₀` with itself; realize, over `Z₁`, a member of the bottom-pattern
  instance of its completion (clause 4(a)ii).  The extension by one point first makes the face
  along `Fin.castSuccEmb` of the seed exist (a coatom of the type of `Z` need not be a face).

**Status.**  `hcomp` is compiled at every arity (`Seed.exists_botKeeping`, through the tower at
`m ≤ 2` and the profile tower at `m ≥ 3`), so `Realization.RootBottomAcquisition` holds with no
hypothesis (`Realization.rootBottomAcquisition`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

/-! ### The bottom pattern of a bot-keeping coface -/

namespace StageType

variable {β α' : Ordinal.{u}} {k n : ℕ}

/-- **The bottom pattern of a bot-keeping coface gives a context respecting the root bottoms.** -/
theorem markedCapContextBelow'_of_botKeeping (hβ : Order.IsSuccLimit β) (hα' : β + ω ≤ α')
    {p₀ : StageType.{u} β k} {qs : StageType.{u} β (k + 1)} (hqs : qs ∈ p₀.cofaces)
    (hclean : ∀ u y, qs.toCellScheme.scope u = univ →
      (qs.toCellScheme.grade u = k + 1 ∨ qs.label u ≠ ⊥) → qs.toCellScheme.scope y ≠ univ →
        qs.label y = ⊥ → qs.rowAt u y = ⊥)
    {q : StageType.{u} β (k + 1)} (hq : q ∈ p₀.cofaces ∩ bottomPatternFamily qs.toScheme qs.label)
    {h₀ : Fin n ↪ Fin k} {p : StageType.{u} β n} (hp : restrictFace h₀ p₀ = some p)
    {K : ℕ} (hK : ∀ d (μ : Ordinal.{u}) (f : ℕ), Order.IsSuccPrelimit μ →
      p.label d = ((μ + f : Ordinal.{u}) : Label.{u}) → f ≤ K)
    (hforce : ∀ d, p.label d = ⊤ → ForcesThreshold α' hβ.isSuccPrelimit p₀ h₀ p d (n + 1))
    {e : Fin p₀.card} (he : p₀.label e = ⊤) (hne : n + 1 < p₀.toCellScheme.grade e)
    (hKe : K < p₀.toCellScheme.grade e) :
    TiedRootCapRelabel.MarkedCapContextBelow' q (h₀.trans Fin.castSuccEmb) := by
  obtain ⟨-, -⟩ := hqs
  obtain ⟨S, ℓ, hw, hcod, hl, hat⟩ := q
  obtain ⟨⟨hql, hq₁⟩, hS, hpat⟩ := hq
  change S = qs.toScheme at hS
  subst hS
  set q : StageType.{u} β (k + 1) := ⟨qs.toScheme, ℓ, hw, hcod, hl, hat⟩ with hqdef
  have hroot : restrictFace (h₀.trans Fin.castSuccEmb) q = some p := by
    rw [← restrictFace_trans _ _ _ hq₁]
    exact hp
  have hforce' (d : Fin p.card) (hd : p.label d = ⊤) :
      ForcesThreshold α' hβ.isSuccPrelimit q (h₀.trans Fin.castSuccEmb) p d (n + 1) :=
    (hforce d hd).trans_face hq₁
  -- a cell of `q` labelled `⊤` of the grade of `e`
  set e' : Fin q.card := faceCell hq₁ e
  have he' : q.label e' = ⊤ := (label_faceCell hq₁ e).trans he
  have he'g : q.toCellScheme.grade e' = p₀.toCellScheme.grade e := grade_faceCell hq₁ e
  have hnt : ¬ q.IsTopFree := fun htf ↦ by
    rw [← StageType.topGrade_eq_zero_iff] at htf
    have := grade_le_topGrade he'
    omega
  obtain ⟨c, hc⟩ := StageType.exists_isTopCap hql hnt
  obtain ⟨r, hr⟩ := StageType.exists_isMarker hc.2.1
  have hcg : p₀.toCellScheme.grade e ≤ q.toCellScheme.grade c := he'g ▸ hc.2.2 e' he'
  refine ⟨c, r, ⟨hc, hr, by omega,
    hr.visibilityReplace_le_of_forcesThreshold hβ hα' hql hroot hc hforce'⟩,
    fun y hy μ f hμ hf ↦ ?_, fun y hy hyb ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_eq hroot hy
    rw [label_faceCell] at hf
    have := hK z μ f hμ hf
    omega
  · obtain ⟨z, rfl⟩ := exists_faceCell_eq hroot hy
    have hn : n ≤ k := by simpa using Fintype.card_le_of_embedding h₀
    have hyg : q.toCellScheme.grade (faceCell hroot z) ≤ k :=
      (grade_faceCell hroot z).trans_le ((p.grade_le z).trans hn)
    refine hclean c _ hc.1 ?_ ?_ ((hpat _ _ rfl hyg).mp hyb)
    · rcases Nat.lt_or_ge (q.toCellScheme.grade c) (k + 1) with hlt | hge
      · exact .inr fun hb ↦ top_ne_bot (hc.2.1.symm.trans ((hpat c c rfl (by omega)).mpr hb))
      · exact .inl (le_antisymm (q.grade_le c) hge)
    · change q.toCellScheme.scope (faceCell hroot z) ≠ univ
      rw [scope_faceCell]
      intro h
      have hlast : Fin.last k ∈ (p.toCellScheme.scope z).map (h₀.trans Fin.castSuccEmb) :=
        h ▸ mem_univ _
      obtain ⟨i, -, hi⟩ := mem_map.mp hlast
      exact Fin.castSucc_ne_last _ hi

end StageType

/-! ### Synchronization with forcing -/

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **Synchronization with forcing**: in a model at a block stage, cover-hollow, with unbounded
growth, every occurrence `x` is a literal face, along some `g`, of an occurrence `Z` of top grade
above `x.arity + 1` and above `K`, at which `x.arity + 1` is forced at every cell of `x` labelled
`⊤`. -/
theorem IsModel.exists_forcing_floor (hR : R.IsModel) (hhol : R.IsCoverHollow)
    (htop : R.topGradeSup = ⊤) (K : ℕ) (x : R.Occurrence) :
    ∃ (Z : R.Occurrence) (g : Fin x.arity ↪ Fin Z.arity), g.trans Z.tuple = x.tuple ∧
      x.arity + 1 < Z.type.topGrade ∧ K < Z.type.topGrade ∧ ∀ a, x.type.label a = ⊤ →
        StageType.ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) Z.type g
          x.type a (x.arity + 1) := by
  classical
  have hO (a : Fin x.type.card) : ∃ O : R.Occurrence, x.type.label a = ⊤ →
      ∃ g : Fin x.arity ↪ Fin O.arity, g.trans O.tuple = x.tuple ∧
        StageType.ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) O.type g
          x.type a (x.arity + 1) := by
    by_cases ha : x.type.label a = ⊤
    · have hno : ¬ R.IsTopAnchor x a (x.arity + 1) := fun hA ↦ hhol ⟨x, a, x.arity + 1, hA⟩
      simp only [IsTopAnchor, not_and, not_forall, not_not] at hno
      obtain ⟨⟨m, q, g⟩, ⟨s, hs, hsq⟩, hforce⟩ := hno ha
      refine ⟨⟨m, ⟨s, hsq.injective⟩, q, hsq.eval_eq⟩, fun _ ↦ ⟨g, ?_, hforce⟩⟩
      exact Function.Embedding.ext fun i ↦ congrFun hs i
    · exact ⟨x, fun h ↦ absurd h ha⟩
  choose O hO using hO
  have hw (N : ℕ) : ∃ w : R.Occurrence, N < w.type.topGrade := by
    have hlt : ((N : ℕ) : ℕ∞) < R.topGradeSup := htop ▸ ENat.natCast_lt_top _
    obtain ⟨w, hw⟩ := lt_iSup_iff.mp hlt
    exact ⟨w, by exact_mod_cast hw⟩
  obtain ⟨w₁, hw₁⟩ := hw (x.arity + 1)
  obtain ⟨w₂, hw₂⟩ := hw K
  obtain ⟨Z, hZ⟩ := hR.isCovering.exists_subset_support
    (x.support ∪ w₁.support ∪ w₂.support ∪ univ.biUnion fun a ↦ (O a).support)
  have hxZ : x ≤ Z := subset_union_left.trans (subset_union_left.trans
    (subset_union_left.trans hZ))
  have hw₁Z : w₁ ≤ Z := subset_union_right.trans (subset_union_left.trans
    (subset_union_left.trans hZ))
  have hw₂Z : w₂ ≤ Z := subset_union_right.trans (subset_union_left.trans hZ)
  have hOZ (a : Fin x.type.card) : O a ≤ Z :=
    (subset_biUnion_of_mem (fun a ↦ (O a).support) (mem_univ a)).trans
      (subset_union_right.trans hZ)
  obtain ⟨g, hg, -⟩ := (Occurrence.le_iff_exists_restrictFace hR.isConsistent).mp hxZ
  refine ⟨Z, g, hg, hw₁.trans_le (Occurrence.topGrade_mono hR.isConsistent hw₁Z),
    hw₂.trans_le (Occurrence.topGrade_mono hR.isConsistent hw₂Z), fun a ha ↦ ?_⟩
  obtain ⟨g', hg', hfa⟩ := hO a ha
  obtain ⟨ga, hga, hgar⟩ := (Occurrence.le_iff_exists_restrictFace hR.isConsistent).mp (hOZ a)
  have heq : g'.trans ga = g := by
    refine Function.Embedding.ext fun i ↦ Z.tuple.injective ?_
    have h₁ := DFunLike.congr_fun (congrArg (fun e ↦ g'.trans e) hga) i
    have h₂ := DFunLike.congr_fun hg' i
    have h₃ := DFunLike.congr_fun hg i
    simp only [Function.Embedding.trans_apply] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
  exact heq ▸ hfa.trans_face hgar

end Realization

/-! ### Acquisition -/

namespace Realization

/-- **Acquisition of caps respecting the root bottoms, from bot-keeping completions.**  If every
seed has a bot-keeping completion below the full grade, `Realization.RootBottomAcquisition`
holds. -/
theorem rootBottomAcquisition_of_botKeeping
    (hcomp : ∀ ⦃α : Ordinal.{u}⦄ (m : ℕ) (I : Seed.{u} α m),
      ∃ F : CompletionBelowFullGrade I, F.BotKeeping) :
    RootBottomAcquisition.{u, w} where
  exists_context α M R hα hR hH htop n t c hc := by
    obtain ⟨ξ, rfl, hhol⟩ := hH
    have hβ := isSuccLimit_blockStage ξ
    have hα' : blockStage ξ + ω ≤ blockStage (ξ + 1) := (blockStage_add_one ξ).ge
    set x : R.Occurrence := ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩
    obtain ⟨K, hK⟩ := StageType.exists_offset_bound t
    obtain ⟨Z, g, hg, hNZ, hKZ, hforce⟩ := hR.exists_forcing_floor hhol htop K x
    have htZ : StageType.restrictFace g Z.type = some t :=
      Occurrence.restrictFace_eq_some_of_trans_eq hR.isConsistent hg
    -- a top cap of the type of `Z`
    have hnt : ¬ Z.type.IsTopFree := fun htf ↦ by
      rw [← StageType.topGrade_eq_zero_iff] at htf
      omega
    obtain ⟨cc, hcc⟩ := StageType.exists_isTopCap (hR.isLegal _ _ Z.eval_tuple) hnt
    -- one point more, by high-arity dominance at `0`
    obtain ⟨u, hu, q₀, ⟨⟨hq₀l, hq₀f⟩, -⟩, he₀⟩ :=
      (hR.dominance Z 0 hβ.bot_lt).inter_cofaces hR.isConsistent hR.isLegal
    set Z₁ : R.Occurrence := ⟨Z.arity + 1, u, q₀, he₀⟩
    -- the bot-keeping completion of the seed of `q₀` with itself
    obtain ⟨F, hF⟩ := hcomp Z.arity (Seed.ofCoatoms hq₀l hq₀l hq₀f hq₀f)
    set qs := F.completion hβ.isSuccPrelimit
    have hqs : qs ∈ q₀.cofaces :=
      ⟨F.isLegal_completion _, F.restrictFace_left_completion hβ.isSuccPrelimit⟩
    have hne : (Z₁.type.cofaces ∩ StageType.bottomPatternFamily qs.toScheme qs.label).Nonempty :=
      ⟨qs, hqs, rfl, fun i j hij _ ↦ by obtain rfl : i = j := Fin.ext hij; rfl⟩
    obtain ⟨v, hv, q, hq, hev⟩ :=
      (hR.bottomPattern Z₁ qs.toScheme qs.label hne).inter_cofaces hR.isConsistent hR.isLegal
    -- the root along `g` followed by the first points
    have hp : StageType.restrictFace (g.trans Fin.castSuccEmb) q₀ = some t := by
      rw [← StageType.restrictFace_trans _ _ _ hq₀f]
      exact htZ
    refine ⟨Z.arity + 2, q, v, (g.trans Fin.castSuccEmb).trans Fin.castSuccEmb,
      covers_of_eval _ hev, ?_, ?_⟩
    · funext i
      have h₁ := DFunLike.congr_fun hv (Fin.castSucc (g i))
      have h₂ := DFunLike.congr_fun hu (g i)
      have h₃ := DFunLike.congr_fun hg i
      simp only [Function.Embedding.trans_apply, Fin.coe_castSuccEmb] at h₁ h₂ h₃ ⊢
      change v (Fin.castSucc (Fin.castSucc (g i))) = c i
      rw [h₁, h₂, h₃]
      rfl
    · exact StageType.markedCapContextBelow'_of_botKeeping hβ hα' hqs
        (fun u y hsu hu hys hyb ↦ hF.rowAt_completion_eq_bot hβ.isSuccPrelimit u y hsu hu hys hyb)
        hq hp hK (fun d hd ↦ (hforce d hd).trans_face hq₀f) (e := StageType.faceCell hq₀f cc)
        ((StageType.label_faceCell hq₀f cc).trans hcc.2.1)
        (by rw [StageType.grade_faceCell, hcc.grade_eq_topGrade]; exact hNZ)
        (by rw [StageType.grade_faceCell, hcc.grade_eq_topGrade]; exact hKZ)

/-- **Acquisition of marked-cap contexts respecting the root bottoms**, with no hypothesis. -/
theorem rootBottomAcquisition : Realization.RootBottomAcquisition.{u, w} :=
  rootBottomAcquisition_of_botKeeping fun _ _ I ↦ I.exists_botKeeping

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Realization.GrowthCarrier
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Model

/-!
# Growth carriers and their recovery

Roadmap, Layer 3 (the growth carrier of (R3) and (R4)).  One finite object serves both growth
statements: a legal scheme `E` on the points of an actual private context and one new point, with
the context as its face along the first points and a donor as its face along a root followed by
the new point.  It is realized **once**, in the original model, by generalized saturation, and the
donor's labels are then **read from an evaluator** on the realized occurrence.  The evaluator may
be the actual labels (for (R3)) or the stable labels (for (R4)); it need not come from a model,
and its values need not lie below the stage.

## Main definitions

* `Realization.OccurrenceLabelling`: an **evaluator of actual occurrences** of a realization `R`: a
  labelling `label u t` of the cells of `t` at every tuple `u` of type `t`, lawful for the rows of
  `t` and compatible with restriction to closed faces.  Nothing else is asked: no saturation, no
  modelhood, no bound by the stage.
* `Realization.typeLabelling`: the labels of the types themselves.
* `GrowthCarrier C P e`: a legal scheme on `J + 1` points whose face along the first `J` points is
  the context scheme `C` and whose face along `extendByLast e` is the donor scheme `P`.
* `GrowthCarrier.Recovers σ ρ`: the **recovery** of the carrier: every lawful section of its rows
  that agrees with `σ` on the context face satisfies the relation `ρ` on the donor face.  The
  sections are arbitrary lawful sections, with no stage bound; this quantifier is what lets one
  carrier be evaluated by several labellings.

## Main statements

* `GrowthCarrier.mem_cofaces_displayType`, **legality of the carrier**: a lawful display of the
  carrier at the stage, agreeing with an actual context type on the context face, is a legal
  coface of that type on the carrier, so the instance of generalized saturation at the carrier is
  nonempty (`GrowthCarrier.nonempty_cofaces_inter_saturationFamily`).
* `GrowthCarrier.exists_recovered_of_eval`, **the evaluation**: at any tuple realizing the carrier
  over the context, the evaluator's labels at the donor face satisfy the recovered relation.
* `GrowthCarrier.exists_recovered`, **the recovery in a model** (the growth engine): realizing the
  carrier once by generalized saturation, some point extends the root, fresh over the context,
  to a tuple whose type is on the donor scheme and whose evaluated labels satisfy the relation.
* `GrowthCarrier.exists_eval_eq_of_recovers_eq`, **exact receiving from exact recovery**: with
  the actual labels and the relation `ℓ = D j`, the type of the received tuple is `D` itself,
  the formal top included.

The carrier's construction is not part of this file: it is an input.  No coding bound on rows
beyond the native law (`Scheme.IsCoded`, values below `ω ^ 2`) is used.

## References

Generalized saturation is [Kni26, Definition 3.2.1, clause 4(a)i]; restriction of stage types is
[Kni26, Definition 3.1.2]; the growth construction is that of [Kni26, §4] for the continuation of
a model at a limit stage.
-/

universe u v

namespace VaughtConjecture

open Finset StageType

namespace Realization

variable {α : Ordinal.{u}} {M : Type v} {n m : ℕ}

/-! ### Evaluators of actual occurrences -/

/-- An **evaluator of the actual occurrences** of `R`: at every tuple `u` of type `t`, a
labelling of the cells of `t`, lawful for the rows of `t`, and literally compatible with the
restriction to every closed face.  No saturation, no modelhood, and no bound by the stage is
required: its values are arbitrary labels. -/
structure OccurrenceLabelling (R : Realization.{u, v} α M) where
  /-- The label of a cell of `t` at the tuple `u`. -/
  label {n : ℕ} : (Fin n ↪ M) → (t : StageType.{u} α n) → Fin t.card → Label.{u}
  /-- At a tuple of type `t`, the labelling is a lawful section of the rows of `t`. -/
  isLawful ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} α n) :
    R.eval u = some t → t.rows.IsLawful (label u t)
  /-- Restriction to a closed face reads the labels of the visible cells. -/
  label_comap ⦃n m : ℕ⦄ (w : Fin m ↪ M) (q : StageType.{u} α m) (f : Fin n ↪ Fin m)
    (hf : univ.map f ∈ q.toCellScheme.faces) (i : Fin (q.comap f hf).card) :
    R.eval w = some q → label (f.trans w) (q.comap f hf) i = label w q (q.cellMap f i)

variable {R : Realization.{u, v} α M}

/-- The labels of an evaluator agree at equal tuples, equal types and cells at equal positions. -/
theorem OccurrenceLabelling.label_congr (L : R.OccurrenceLabelling) {u u' : Fin n ↪ M} (hu : u = u')
    {t t' : StageType.{u} α n} (ht : t = t') {i : Fin t.card} {j : Fin t'.card}
    (hij : (i : ℕ) = j) : L.label u t i = L.label u' t' j := by
  subst hu ht
  rw [Fin.ext hij]

variable (R) in
/-- The **actual labels**: the labels of the types themselves. -/
def typeLabelling : R.OccurrenceLabelling where
  label _ t := t.label
  isLawful _ _ t _ := t.isLawful
  label_comap _ _ _ _ _ _ _ _ := rfl

@[simp] theorem typeLabelling_label (u : Fin n ↪ M) (t : StageType.{u} α n) :
    (typeLabelling R).label u t = t.label :=
  rfl

end Realization

/-! ### Growth carriers -/

/-- A **growth carrier** for the context scheme `C` on `J` points and the donor scheme `P` on
`n + 1` points attached along `e : Fin n ↪ Fin J`: a legal scheme on `J + 1` points whose face
along the first `J` points is `C` and whose face along `e` followed by the new point is `P`. -/
structure GrowthCarrier {J n : ℕ} (C : Scheme.{u} J) (P : Scheme.{u} (n + 1))
    (e : Fin n ↪ Fin J) where
  /-- The carrier scheme. -/
  scheme : Scheme.{u} (J + 1)
  /-- The carrier is legal. -/
  isLegal : scheme.IsLegal
  /-- The context face is closed. -/
  context_mem : univ.map Fin.castSuccEmb ∈ scheme.toCellScheme.faces
  /-- The context face is the context scheme. -/
  comap_context : scheme.comap Fin.castSuccEmb = C
  /-- The donor face is closed. -/
  donor_mem : univ.map (extendByLast e) ∈ scheme.toCellScheme.faces
  /-- The donor face is the donor scheme. -/
  comap_donor : scheme.comap (extendByLast e) = P

namespace GrowthCarrier

variable {α : Ordinal.{u}} {J n : ℕ} {C : Scheme.{u} J} {P : Scheme.{u} (n + 1)}
  {e : Fin n ↪ Fin J} (G : GrowthCarrier C P e)

/-- The **recovery** of a growth carrier, from the context section `σ`, of the relation `ρ`: every
lawful section of the carrier's rows that is `σ` on the context face satisfies `ρ` at every cell of
the donor face.  The sections are arbitrary lawful sections: no stage bound. -/
def Recovers (σ : Fin C.card → Label.{u}) (ρ : Fin P.card → Label.{u} → Prop) : Prop :=
  ∀ v : Fin G.scheme.card → Label.{u}, G.scheme.rows.IsLawful v →
    (∀ (i : Fin (G.scheme.comap Fin.castSuccEmb).card) (j : Fin C.card), (i : ℕ) = j →
      v (G.scheme.cellMap Fin.castSuccEmb i) = σ j) →
    ∀ (i : Fin (G.scheme.comap (extendByLast e)).card) (j : Fin P.card), (i : ℕ) = j →
      ρ j (v (G.scheme.cellMap (extendByLast e) i))

/-- Recovery of a relation gives recovery of every weaker relation. -/
theorem Recovers.mono {σ : Fin C.card → Label.{u}} {ρ ρ' : Fin P.card → Label.{u} → Prop}
    (h : G.Recovers σ ρ) (hρ : ∀ j ℓ, ρ j ℓ → ρ' j ℓ) : G.Recovers σ ρ' :=
  fun v hv hc i j hij ↦ hρ j _ (h v hv hc i j hij)

/-! ### Legality of the carrier -/

/-- The **display type** of a growth carrier: the stage type at `α` on the carrier scheme with a
lawful display `w` at the stage. -/
def displayType (w : Fin G.scheme.card → Label.{u}) (hw : G.scheme.rows.IsLawful w)
    (hst : ∀ d, Label.AtStage α (w d)) : StageType.{u} α (J + 1) where
  toScheme := G.scheme
  label := w
  isWellFormed := G.isLegal.isWellFormed
  isCoded := G.isLegal.isCoded
  isLawful := hw
  atStage := hst

/-- **Legality of the carrier**: a lawful display of the carrier at the stage that agrees, on the
context face, with a stage type `t` on the context scheme is a legal coface of `t`. -/
theorem mem_cofaces_displayType {w : Fin G.scheme.card → Label.{u}}
    (hw : G.scheme.rows.IsLawful w) (hst : ∀ d, Label.AtStage α (w d))
    {t : StageType.{u} α J} (ht : t.toScheme = C)
    (hctx : ∀ (i : Fin (G.scheme.comap Fin.castSuccEmb).card) (j : Fin t.card), (i : ℕ) = j →
      w (G.scheme.cellMap Fin.castSuccEmb i) = t.label j) :
    G.displayType w hw hst ∈ t.cofaces := by
  refine ⟨G.isLegal, (restrictFace_of_mem _ _ G.context_mem).trans (congrArg some ?_)⟩
  exact StageType.ext (G.comap_context.trans ht.symm) hctx

/-- A lawful display of the carrier gives a nonempty instance of generalized saturation at the
carrier over every stage type it displays on the context face. -/
theorem nonempty_cofaces_inter_saturationFamily {w : Fin G.scheme.card → Label.{u}}
    (hw : G.scheme.rows.IsLawful w) (hst : ∀ d, Label.AtStage α (w d))
    {t : StageType.{u} α J} (ht : t.toScheme = C)
    (hctx : ∀ (i : Fin (G.scheme.comap Fin.castSuccEmb).card) (j : Fin t.card), (i : ℕ) = j →
      w (G.scheme.cellMap Fin.castSuccEmb i) = t.label j) :
    (t.cofaces ∩ saturationFamily G.scheme).Nonempty :=
  ⟨_, G.mem_cofaces_displayType hw hst ht hctx, rfl⟩

/-- **Legality suffices for realization**: at a stage that is zero or a limit, a legal carrier
carries a coface of every stage type on its context scheme
(`StageType.nonempty_cofaces_inter_saturationFamily`, [Kni26, Lemma 4.4.1]); no display is
needed. -/
theorem nonempty_cofaces_inter_saturationFamily_of_isSuccPrelimit
    (hα : Order.IsSuccPrelimit α) {t : StageType.{u} α J} (ht : t.toScheme = C) :
    (t.cofaces ∩ saturationFamily G.scheme).Nonempty :=
  StageType.nonempty_cofaces_inter_saturationFamily hα G.isLegal G.context_mem
    (G.comap_context.trans ht.symm)

/-! ### The evaluation on a realized carrier -/

variable {M : Type v} {R : Realization.{u, v} α M}

/-- **The evaluation on a realized carrier**: let `w` realize the carrier over an occurrence `x`
(its first points are `x`, its type `r` is on the carrier scheme).  If the carrier recovers `ρ`
from the evaluator's labels of `x`, then the face of `w` along `e` followed by the new point has
a type on the donor scheme at which the evaluator's labels satisfy `ρ`.  Only exact consistency
of `R` is used. -/
theorem exists_recovered_of_eval (hR : R.IsConsistent) (L : R.OccurrenceLabelling)
    {x : R.Occurrence} {e : Fin n ↪ Fin x.arity} (G : GrowthCarrier x.type.toScheme P e)
    {ρ : Fin P.card → Label.{u} → Prop} (hrec : G.Recovers (L.label x.tuple x.type) ρ)
    {w : Fin (x.arity + 1) ↪ M} (hw : Fin.castSuccEmb.trans w = x.tuple)
    {r : StageType.{u} α (x.arity + 1)} (hr : R.eval w = some r) (hrE : r.toScheme = G.scheme) :
    ∃ s : StageType.{u} α (n + 1), R.eval ((extendByLast e).trans w) = some s ∧
      s.toScheme = P ∧ ∀ (i : Fin s.card) (j : Fin P.card), (i : ℕ) = j →
        ρ j (L.label ((extendByLast e).trans w) s i) := by
  obtain ⟨S, lab, hwf, hcod, hlaw, hst⟩ := r
  change S = G.scheme at hrE
  subst hrE
  set r : StageType.{u} α (x.arity + 1) := ⟨G.scheme, lab, hwf, hcod, hlaw, hst⟩
  have hc : univ.map Fin.castSuccEmb ∈ r.toCellScheme.faces := G.context_mem
  have hd : univ.map (extendByLast e) ∈ r.toCellScheme.faces := G.donor_mem
  have hctx : r.comap Fin.castSuccEmb hc = x.type := by
    have h := (hR w r _ hr).symm.trans (hw ▸ x.eval_tuple)
    rw [restrictFace_of_mem r _ hc] at h
    exact Option.some_injective _ h
  refine ⟨r.comap (extendByLast e) hd, (hR w r _ hr).trans (restrictFace_of_mem r _ hd),
    G.comap_donor, fun i j hij ↦ ?_⟩
  rw [L.label_comap w r _ hd i hr]
  refine hrec (L.label w r) (L.isLawful w r hr) (fun i' j' hij' ↦ ?_) i j hij
  rw [← L.label_comap w r _ hc i' hr]
  exact L.label_congr hw hctx hij'

/-- The new point of a tuple realizing the carrier over `x` is off the tuple of `x`. -/
theorem last_notMem_range {x : R.Occurrence} {e : Fin n ↪ Fin x.arity} {w : Fin (x.arity + 1) ↪ M}
    (hw : Fin.castSuccEmb.trans w = x.tuple) :
    ((extendByLast e).trans w) (Fin.last n) ∉ Set.range x.tuple := by
  rintro ⟨i, hi⟩
  rw [← hw, Function.Embedding.trans_apply, Function.Embedding.trans_apply,
    extendByLast_last] at hi
  exact (Fin.castSucc_lt_last i).ne (w.injective hi)

/-- The face of a tuple realizing the carrier along `e` followed by the new point keeps the root:
its first points are the root `e` of `x`. -/
theorem castSuccEmb_trans_extendByLast_trans {x : R.Occurrence} {e : Fin n ↪ Fin x.arity}
    {w : Fin (x.arity + 1) ↪ M} (hw : Fin.castSuccEmb.trans w = x.tuple) :
    Fin.castSuccEmb.trans ((extendByLast e).trans w) = e.trans x.tuple := by
  rw [← Function.Embedding.trans_assoc, castSuccEmb_trans_extendByLast,
    Function.Embedding.trans_assoc, hw]

/-! ### The growth engine -/

/-- **The growth engine**: in a model, if a growth carrier over an occurrence `x` has a nonempty
instance of generalized saturation over `x` (`nonempty_cofaces_inter_saturationFamily`) and
recovers `ρ` from the evaluator's labels of `x`, then some point, fresh over `x`, extends the root
`e` of `x` to a tuple whose type is on the donor scheme and at which the evaluator's labels satisfy
`ρ`.  The carrier is realized once, in `R`; the relation is read from the evaluator on the
realized tuple.  The evaluator need not be the labels of a model. -/
theorem exists_recovered (hR : R.IsModel) (L : R.OccurrenceLabelling) (x : R.Occurrence)
    {e : Fin n ↪ Fin x.arity} (G : GrowthCarrier x.type.toScheme P e)
    (hsat : (x.type.cofaces ∩ saturationFamily G.scheme).Nonempty)
    {ρ : Fin P.card → Label.{u} → Prop} (hrec : G.Recovers (L.label x.tuple x.type) ρ) :
    ∃ u : Fin (n + 1) ↪ M, Fin.castSuccEmb.trans u = e.trans x.tuple ∧
      u (Fin.last n) ∉ Set.range x.tuple ∧ ∃ s : StageType.{u} α (n + 1), R.eval u = some s ∧
        s.toScheme = P ∧ ∀ (i : Fin s.card) (j : Fin P.card), (i : ℕ) = j →
          ρ j (L.label u s i) := by
  obtain ⟨w, hw, r, hrE, hr⟩ := hR.saturation x G.scheme hsat
  exact ⟨_, castSuccEmb_trans_extendByLast_trans hw, last_notMem_range hw,
    G.exists_recovered_of_eval hR.isConsistent L hrec hw hr hrE⟩

/-- **Exact receiving from exact recovery**: if a growth carrier over `x`, with a nonempty
saturation instance, recovers the labels of a stage type `D` exactly from the actual labels of
`x`, then some point, fresh over `x`, extends the root `e` of `x` to a tuple of type `D`, the
formal top included. -/
theorem exists_eval_eq_of_recovers_eq (hR : R.IsModel) (x : R.Occurrence)
    {e : Fin n ↪ Fin x.arity} {D : StageType.{u} α (n + 1)}
    (G : GrowthCarrier x.type.toScheme D.toScheme e)
    (hsat : (x.type.cofaces ∩ saturationFamily G.scheme).Nonempty)
    (hrec : G.Recovers x.type.label fun j ℓ ↦ ℓ = D.label j) :
    ∃ u : Fin (n + 1) ↪ M, Fin.castSuccEmb.trans u = e.trans x.tuple ∧
      u (Fin.last n) ∉ Set.range x.tuple ∧ R.eval u = some D := by
  obtain ⟨u, hu, hnew, s, hs, hsD, hl⟩ :=
    G.exists_recovered hR (Realization.typeLabelling R) x hsat hrec
  exact ⟨u, hu, hnew, hs.trans (congrArg some (StageType.ext hsD hl))⟩

end GrowthCarrier

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Classification
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Hollow
-- import VaughtConjecture.Continuation.Terminal
-- import VaughtConjecture.Realization.BlockStages
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Realization.Model

/-!
# Terminal properties, their countability, and the cover of the terminal models

Roadmap, Layer 4 (the terminal classification: rigid finite core, eventual top grade, hollow
unbounded growth; condition 2, the countable successor losses; output 3 of higher-stage
reconstruction, the continuation criterion); semantic contract, item 8.

Throughout, `ξ : Ordinal.{0}`, `λ_ξ = blockStage ξ` is the block stage, and `λ_{ξ+1}` is the next
one.  Realizations at `λ_ξ` are on a carrier `M : Type w`.

**Terminal properties.**  The index `TerminalProperty ξ` is the sum of three families:

* a stage type `p` at `λ_ξ` on `n` points (`inl ⟨n, p⟩`): the type of a globally rigid core;
* a natural number `K` (`inr (inl K)`): the eventual top grade of a model with no rigid core;
* a single point (`inr (inr ())`): hollow unbounded growth.

For `ξ < ω₁` it is countable (`countable_terminalProperty`): then `λ_ξ < ω₁`
(`blockStage_lt_omega_one`), and at a countable stage there are countably many stage types on
each number of points (`StageType.countable_of_lt_omega_one`).  No ordinal parameter enters, and
`K` is a natural number since grades are.

**Having a property** (`Realization.HasTerminalProperty`).  A realization `R` at `λ_ξ` has

* `inl ⟨n, p⟩` when some cover of `p` in `R` is a globally rigid core
  (`Realization.IsGloballyRigidCore`);
* `inr (inl K)` when no cover is a globally rigid core and the top-grade supremum
  (`Realization.topGradeSup`) is `K`;
* `inr (inr ())` when `R` is cover-hollow (`Realization.IsCoverHollow`) and its top-grade
  supremum is `⊤`.

A realization may have several properties: the definitions do not exclude a cover-hollow model
with unbounded growth that also has a globally rigid core, and the top-free witness of
`Continuation.ClassificationExamples` has the rigid-core property both on no points and on one
point.  There is no canonical property of a model, and no disjointness is claimed.

**The continuation criterion** (`ContinuationCriterion`) is output 3 of higher-stage
reconstruction in its sufficiency direction, and is **still to be proved**; here it is a
hypothesis.  It states that a model at `λ_ξ`, for `ξ < ω₁`, that is not cover-hollow and has
top-grade supremum `⊤` is the stage reduction of a model at `λ_{ξ+1}` on the same carrier.  It is
derived (`ContinuationCriterion.of_stableCappedReceiving`, in
`VaughtConjecture.Continuation.Continuation`) from:

* (R4) of the table of Layer 3, with its empty-root base case;
* the apex coatom extension property at `λ_{ξ+1}`, through the coface instances there.

Neither of these is proved.  Output 1b, the lawfulness of the stable candidate at `λ_{ξ+1}`, is
proved for every model (`Realization.IsModel.isStablyLawful`, in
`VaughtConjecture.Continuation.Candidate`).  The converse of the criterion (H1) is neither stated
nor used.

**The cover of the terminal models** (`exists_hasTerminalProperty`).  Under the continuation
criterion, every model at `λ_ξ` that is terminal at `ξ` (`Realization.IsTerminalAt`) has some
terminal property.  The top-grade supremum lies in `ℕ∞`, so it is `⊤` or a natural number `K`,
and no attainment lemma is needed:

* if it is `⊤`, the model is cover-hollow: otherwise the criterion makes it the reduction of a
  model at `λ_{ξ+1}`, against terminality;
* if it is `K`, either some cover is a globally rigid core, or none is.

The criterion is used once, contrapositively.  Positivity of `K` in the residual property is
derived (`Realization.topGradeSup_ne_zero_of_residual`): for a model with top-grade supremum `0`,
the empty tuple covers a stage type on no points (`Realization.IsModel.exists_covers_zero`) and
is a globally rigid core (`Realization.IsModel.isGloballyRigidCore_empty_iff`).

**Top-free models.**  A model whose actual types are top-free has the property `inl ⟨0, p⟩`,
for the stage type `p` on no points, unique by `StageType.eq_of_zero`
(`Realization.hasTerminalProperty_inl_zero_of_isTopFree`), and does not have the hollow property
`inr (inr ())`, since its top-grade supremum is `0`, not `⊤`
(`Realization.not_hasTerminalProperty_hollow_of_isTopFree`), although it is cover-hollow
vacuously (`Realization.isCoverHollow_of_isTopFree`).

**Transport** (`hasTerminalProperty_map_iff`).  The terminal properties are invariant under
transport along a bijection of carriers: so are covers, globally rigid cores, the top-grade
supremum and cover-hollowness.

Nothing here uses uniqueness or normalization of expansions, global termination, a canonical
choice of property, or characteristic arity.  Cover-hollowness enters only through the
continuation criterion and the hollow property; its equivalence with the original anchor
definition of hollowness (roadmap, Layer 4; semantic contract, item 8) is still to be proved.
The countability of the successor losses needs, besides this cover, terminality of the
expansions of a class in a loss (`Realization.IsExpansionOf.isTerminalAt`) and the comparison of
two expansions sharing a property (`VaughtConjecture.Continuation.Comparison`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal Cardinal

/-- The **terminal properties** at the block `ξ`: the type of a globally rigid core (a stage type
at `λ_ξ` on finitely many points), the eventual top grade `K` of a model with no rigid core, and
hollow unbounded growth. -/
abbrev TerminalProperty (ξ : Ordinal.{0}) :=
  (Σ n, StageType.{0} (blockStage ξ) n) ⊕ ℕ ⊕ Unit

/-- **The terminal properties are countable** at every countable block. -/
theorem countable_terminalProperty {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Countable (TerminalProperty ξ) :=
  have := StageType.countable_of_lt_omega_one (blockStage_lt_omega_one hξ)
  inferInstance

namespace Realization

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

variable (R) in
/-- A realization at `λ_ξ` **has the terminal property** `P`:

* `inl ⟨n, p⟩`: some cover of `p` is a globally rigid core;
* `inr (inl K)`: no cover is a globally rigid core, and the top-grade supremum is `K`;
* `inr (inr ())`: the realization is cover-hollow, and the top-grade supremum is `⊤`. -/
def HasTerminalProperty : TerminalProperty ξ → Prop
  | .inl ⟨_, p⟩ => ∃ c, R.Covers p c ∧ R.IsGloballyRigidCore c
  | .inr (.inl K) => (¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
      R.Covers p c ∧ R.IsGloballyRigidCore c) ∧ R.topGradeSup = K
  | .inr (.inr ()) => R.IsCoverHollow ∧ R.topGradeSup = ⊤

end Realization

/-- **The continuation criterion**, output 3 of higher-stage reconstruction in its sufficiency
direction, still to be proved: a model at `λ_ξ`, for `ξ < ω₁`, that is not cover-hollow and has
top-grade supremum `⊤` is the stage reduction of a model at `λ_{ξ+1}` on the same carrier.  It
follows from (R4) of the table of Layer 3 with its empty-root base case and the apex coatom
extension property at `λ_{ξ+1}`; (R4) is still to be proved, and the apex property is compiled in
this repository (theorem named) (`StageType.hasApexCoatomExtensions_blockStage`; with it,
`ContinuationCriterion.of_stableCappedReceiving'`); the lawfulness of the stable candidate (output
1b) is proved for every model.  The converse is not part of the criterion. -/
structure ContinuationCriterion : Prop where
  /-- A model that is not cover-hollow and has unbounded top-grade growth is the reduction of a
  model at the next block stage. -/
  exists_model ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) :
    ξ < ω₁ → R.IsModel → ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
      ∃ R' : Realization.{0, w} (blockStage (ξ + 1)) M, R'.IsModel ∧
        R'.reduce (isSuccPrelimit_blockStage ξ) = R

namespace Realization

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

/-- **The cover of the terminal models**: under the continuation criterion, every model at `λ_ξ`,
for `ξ < ω₁`, that is terminal at `ξ` has some terminal property.  With unbounded growth it is
cover-hollow, since otherwise the criterion contradicts terminality; with top-grade supremum `K`
it has a globally rigid core or is residual. -/
theorem exists_hasTerminalProperty (hcont : ContinuationCriterion.{w}) (hξ : ξ < ω₁)
    (hR : R.IsModel) (ht : R.IsTerminalAt ξ) : ∃ P, R.HasTerminalProperty P := by
  by_cases htop : R.topGradeSup = ⊤
  · refine ⟨.inr (.inr ()), not_not.mp fun hhol ↦ ?_, htop⟩
    obtain ⟨R', hR', hred⟩ := hcont.exists_model R hξ hR hhol htop
    exact ht R' hR' hred
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp htop
  by_cases hcore : ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
      R.Covers p c ∧ R.IsGloballyRigidCore c
  · obtain ⟨k, p, hp⟩ := hcore
    exact ⟨.inl ⟨k, p⟩, hp⟩
  · exact ⟨.inr (.inl K), hcore, hK.symm⟩

/-- **Positivity of the residual top grade**: in a model with the residual property `K`, `K ≠ 0`.
For top-grade supremum `0`, the empty tuple covers a stage type on no points and is a globally
rigid core. -/
theorem topGradeSup_ne_zero_of_residual (hR : R.IsModel) {K : ℕ}
    (h : R.HasTerminalProperty (.inr (.inl K))) : K ≠ 0 := by
  rintro rfl
  obtain ⟨p, hp⟩ := hR.exists_covers_zero
  exact h.1 ⟨0, p, ![], hp,
    (hR.isGloballyRigidCore_empty_iff (isSuccLimit_blockStage ξ)).mpr (by exact_mod_cast h.2)⟩

/-- **Top-free models have the rigid-core property on no points**: a model whose actual types are
top-free has the property `inl ⟨0, p⟩` for the stage type `p` on no points. -/
theorem hasTerminalProperty_inl_zero_of_isTopFree (hR : R.IsModel)
    (h : ∀ x : R.Occurrence, x.type.IsTopFree) (p : StageType.{0} (blockStage ξ) 0) :
    R.HasTerminalProperty (.inl ⟨0, p⟩) := by
  obtain ⟨q, hq⟩ := hR.exists_covers_zero
  exact ⟨![], StageType.eq_of_zero q p ▸ hq, isGloballyRigidCore_of_forall_isTopFree h _⟩

/-- **Top-free realizations do not have the hollow property**: their top-grade supremum is `0`,
not `⊤`, although they are cover-hollow vacuously. -/
theorem not_hasTerminalProperty_hollow_of_isTopFree (h : ∀ x : R.Occurrence, x.type.IsTopFree) :
    ¬ R.HasTerminalProperty (.inr (.inr ())) := fun hP ↦ by
  simp [HasTerminalProperty, topGradeSup_eq_zero_iff.mpr h] at hP

/-- **Terminal properties are invariant under transport** along a bijection of carriers: covers,
globally rigid cores (`isGloballyRigidCore_map_iff`), the top-grade supremum (`topGradeSup_map`)
and cover-hollowness (`isCoverHollow_map_iff`) are. -/
@[simp] theorem hasTerminalProperty_map_iff {N : Type*} (e : M ≃ N) {P : TerminalProperty ξ} :
    (R.map e).HasTerminalProperty P ↔ R.HasTerminalProperty P := by
  have hcore : (∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → N),
      (R.map e).Covers p c ∧ (R.map e).IsGloballyRigidCore c) ↔
      ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
        R.Covers p c ∧ R.IsGloballyRigidCore c := by
    refine exists_congr fun k ↦ exists_congr fun p ↦ ?_
    simp only [covers_map_iff, isGloballyRigidCore_map_iff]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨_, h⟩, fun ⟨c, h⟩ ↦ ⟨e ∘ c, by
      rwa [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]⟩⟩
  rcases P with ⟨k, p⟩ | K | ⟨⟩
  · simp only [HasTerminalProperty, covers_map_iff, isGloballyRigidCore_map_iff]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨_, h⟩, fun ⟨c, h⟩ ↦ ⟨e ∘ c, by
      rwa [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]⟩⟩
  · simp only [HasTerminalProperty, hcore, topGradeSup_map]
  · simp only [HasTerminalProperty, isCoverHollow_map_iff, topGradeSup_map]

/-- **A terminal property transports** along a bijection of carriers. -/
theorem HasTerminalProperty.map {N : Type*} {P : TerminalProperty ξ}
    (h : R.HasTerminalProperty P) (e : M ≃ N) : (R.map e).HasTerminalProperty P :=
  (hasTerminalProperty_map_iff e).mpr h

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.RestrictedHollow
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Classification
-- import VaughtConjecture.Continuation.Comparison

/-!
# Cover-hollowness without a globally rigid core, and the restricted terminal properties

Roadmap, Layer 3 ((R3) of the table of 3.4, exact hollow-growth receiving) and Layer 4 (the
terminal classification and the hollow comparison); semantic contract, item 8.

**The predicate.**  A realization `R` at a block stage `λ_ξ` is **cover-hollow without a globally
rigid core** (`Realization.IsCoverHollowWithoutRigidCore`) when it is cover-hollow
(`Realization.IsCoverHollow`) and no cover in it is a globally rigid core
(`Realization.IsGloballyRigidCore`).  As (R3) takes a predicate on realizations at every stage, a
realization at `α` is **cover-hollow without a globally rigid core at a block stage**
(`Realization.IsCoverHollowWithoutRigidCoreAtBlock`) when it is cover-hollow at a block stage
(`Realization.IsCoverHollowAtBlock`) and no cover in it is a globally rigid core; at `λ_ξ` this is
the predicate above (`Realization.isCoverHollowWithoutRigidCoreAtBlock_iff`).  Cover-hollowness
itself, and the hollow property of `Realization.HasTerminalProperty`, are unchanged.  For a model
whose actual types are top-free, the two predicates differ: such a model is cover-hollow, and the
empty tuple is a globally rigid core of it
(`VaughtConjecture.Continuation.RestrictedHollowExamples`; under the coatom extension property
with apex, the reconstruction of an ultrahomogeneous structure whose age is the age of top-free
charts is such a model).  The existence of a model on which the two predicates differ is not
claimed unconditionally.

**The restricted terminal properties** (`Realization.HasRestrictedTerminalProperty`).  The index
is that of the terminal properties (`TerminalProperty ξ`), and the rigid-core and residual clauses
are those of `Realization.HasTerminalProperty`.  The hollow clause asks, besides unbounded
top-grade growth, for cover-hollowness without a globally rigid core.  So:

* a restricted property is a property
  (`Realization.HasRestrictedTerminalProperty.hasTerminalProperty`);
* the restricted hollow property is the hollow property together with the absence of a globally
  rigid core (`Realization.hasRestrictedTerminalProperty_hollow_iff`), and a realization with a
  globally rigid core does not have it
  (`Realization.not_hasRestrictedTerminalProperty_hollow_of_isGloballyRigidCore`).

**The cover survives.**  A realization with some terminal property has some restricted one
(`Realization.exists_hasRestrictedTerminalProperty_of_hasTerminalProperty`, with no hypothesis):
the rigid-core and residual properties are restricted properties; a realization with the hollow
property and a globally rigid core covering `p` on `k` points has the rigid-core property
`inl ⟨k, p⟩`; and one with the hollow property and no globally rigid core has the restricted
hollow property.  Composed with the cover of the terminal models
(`Realization.exists_hasTerminalProperty`), every model at `λ_ξ`, `ξ < ω₁`, that is terminal at
`ξ` has some restricted terminal property, under the continuation criterion
(`Realization.exists_hasRestrictedTerminalProperty`).  The models moved from the hollow property
to a rigid-core property are compared by the rigid-core comparison
(`Realization.nonempty_equiv_of_isGloballyRigidCore`), which uses finite-extension receiving only,
that is, (R1).

**(R3) for the restricted predicate.**  With the restricted properties, the hollow comparison is
needed only for cover-hollow models without a globally rigid core, that is, (R3) for the
predicate `Realization.IsCoverHollowWithoutRigidCoreAtBlock`:
`Realization.HollowReceiving IsCoverHollowWithoutRigidCoreAtBlock`.  (R3) for cover-hollowness at a
block stage implies it (`Realization.HollowReceiving.withoutRigidCore`): the restricted hypothesis
is weaker than or equal to the unrestricted one.  That it is strictly weaker is not shown.  The
countable losses and the main theorem under the restricted hypothesis are in
`VaughtConjecture.Expansion.Losses` and `VaughtConjecture.MainTheorem.ModelExpansionDomains`.

**A risk for the unrestricted form (informal, not compiled).**  Under (R3) for cover-hollowness at
a block stage, in a cover-hollow model with unbounded growth, a globally rigid core covering a
stage type `t` receives every one-point coface `D` of `t` exactly, and its rigidity then makes the
root rigid in `D`.  So if every legal stage type at a block stage had a legal one-point coface in
which the root is not rigid, (R3) for cover-hollowness would force every cover-hollow model with
unbounded growth to have no globally rigid core.  Neither that property of the legal stage types
nor its consequence is proved; (R3) for cover-hollowness is not claimed to be false.  The
restricted form does not depend on this argument.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Ordinal

namespace Realization

/-! ### The predicate -/

section Predicate

variable {ξ : Ordinal.{u}} {M : Type w}

variable (R : Realization.{u, w} (blockStage ξ) M) in
/-- A realization at `λ_ξ` is **cover-hollow without a globally rigid core** when it is
cover-hollow and no cover in it is a globally rigid core. -/
def IsCoverHollowWithoutRigidCore : Prop :=
  R.IsCoverHollow ∧ ¬ ∃ (k : ℕ) (p : StageType.{u} (blockStage ξ) k) (c : Fin k → M),
    R.Covers p c ∧ R.IsGloballyRigidCore c

/-- A realization at `α` is **cover-hollow without a globally rigid core at a block stage** when
it is cover-hollow at a block stage and no cover in it is a globally rigid core. -/
def IsCoverHollowWithoutRigidCoreAtBlock {α : Ordinal.{u}} {M : Type w}
    (R : Realization.{u, w} α M) : Prop :=
  R.IsCoverHollowAtBlock ∧ ¬ ∃ (k : ℕ) (p : StageType.{u} α k) (c : Fin k → M),
    R.Covers p c ∧ R.IsGloballyRigidCore c

/-- At a block stage, cover-hollowness without a globally rigid core at a block stage is
cover-hollowness without a globally rigid core. -/
theorem isCoverHollowWithoutRigidCoreAtBlock_iff {R : Realization.{u, w} (blockStage ξ) M} :
    R.IsCoverHollowWithoutRigidCoreAtBlock ↔ R.IsCoverHollowWithoutRigidCore :=
  and_congr_left' isCoverHollowAtBlock_iff

/-- Cover-hollowness without a globally rigid core at a block stage gives cover-hollowness at a
block stage. -/
theorem IsCoverHollowWithoutRigidCoreAtBlock.isCoverHollowAtBlock {α : Ordinal.{u}}
    {R : Realization.{u, w} α M} (h : R.IsCoverHollowWithoutRigidCoreAtBlock) :
    R.IsCoverHollowAtBlock :=
  h.1

end Predicate

/-! ### (R3) for the restricted predicate -/

/-- **(R3) for cover-hollowness at a block stage gives (R3) for cover-hollowness without a
globally rigid core at a block stage**: the predicate is stronger, so the receiving statement for
it is weaker than or equal to the one for cover-hollowness. -/
theorem HollowReceiving.withoutRigidCore (hhol : HollowReceiving.{u, w} IsCoverHollowAtBlock) :
    HollowReceiving.{u, w} IsCoverHollowWithoutRigidCoreAtBlock where
  exists_covers _ _ _ hα hR hH htop := hhol.exists_covers hα hR hH.1 htop

/-! ### The restricted terminal properties -/

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

variable (R) in
/-- A realization at `λ_ξ` **has the restricted terminal property** `P`:

* `inl ⟨n, p⟩`: some cover of `p` is a globally rigid core;
* `inr (inl K)`: no cover is a globally rigid core, and the top-grade supremum is `K`;
* `inr (inr ())`: the realization is cover-hollow without a globally rigid core, and the
  top-grade supremum is `⊤`.

The first two clauses are those of `HasTerminalProperty`; the third also excludes a globally
rigid core. -/
def HasRestrictedTerminalProperty : TerminalProperty ξ → Prop
  | .inl ⟨_, p⟩ => ∃ c, R.Covers p c ∧ R.IsGloballyRigidCore c
  | .inr (.inl K) => (¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
      R.Covers p c ∧ R.IsGloballyRigidCore c) ∧ R.topGradeSup = K
  | .inr (.inr ()) => R.IsCoverHollowWithoutRigidCore ∧ R.topGradeSup = ⊤

/-- **A restricted terminal property is a terminal property.** -/
theorem HasRestrictedTerminalProperty.hasTerminalProperty {P : TerminalProperty ξ}
    (h : R.HasRestrictedTerminalProperty P) : R.HasTerminalProperty P := by
  rcases P with ⟨_, p⟩ | K | ⟨⟩
  · exact h
  · exact h
  · exact ⟨h.1.1, h.2⟩

/-- **The restricted hollow property** is the hollow property together with the absence of a
globally rigid core. -/
theorem hasRestrictedTerminalProperty_hollow_iff :
    R.HasRestrictedTerminalProperty (.inr (.inr ())) ↔
      R.HasTerminalProperty (.inr (.inr ())) ∧
        ¬ ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
          R.Covers p c ∧ R.IsGloballyRigidCore c :=
  ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- **A realization with a globally rigid core does not have the restricted hollow property.** -/
theorem not_hasRestrictedTerminalProperty_hollow_of_isGloballyRigidCore {k : ℕ}
    {p : StageType.{0} (blockStage ξ) k} {c : Fin k → M} (hc : R.Covers p c)
    (hcore : R.IsGloballyRigidCore c) : ¬ R.HasRestrictedTerminalProperty (.inr (.inr ())) :=
  fun h ↦ h.1.2 ⟨k, p, c, hc, hcore⟩

/-- **A realization with a terminal property has a restricted one**, with no hypothesis: the
rigid-core and residual properties are restricted ones; with the hollow property, a globally
rigid core covering `p` on `k` points gives the rigid-core property `inl ⟨k, p⟩`, and otherwise
the restricted hollow property holds. -/
theorem exists_hasRestrictedTerminalProperty_of_hasTerminalProperty {P : TerminalProperty ξ}
    (h : R.HasTerminalProperty P) : ∃ P', R.HasRestrictedTerminalProperty P' := by
  rcases P with ⟨k, p⟩ | K | ⟨⟩
  · exact ⟨.inl ⟨k, p⟩, h⟩
  · exact ⟨.inr (.inl K), h⟩
  · by_cases hcore : ∃ (k : ℕ) (p : StageType.{0} (blockStage ξ) k) (c : Fin k → M),
        R.Covers p c ∧ R.IsGloballyRigidCore c
    · obtain ⟨k, p, hp⟩ := hcore
      exact ⟨.inl ⟨k, p⟩, hp⟩
    · exact ⟨.inr (.inr ()), hasRestrictedTerminalProperty_hollow_iff.mpr ⟨h, hcore⟩⟩

/-- **The cover of the terminal models by the restricted properties**: under the continuation
criterion, every model at `λ_ξ`, for `ξ < ω₁`, that is terminal at `ξ` has some restricted
terminal property.  A model with the hollow property and a globally rigid core has a rigid-core
property. -/
theorem exists_hasRestrictedTerminalProperty (hcont : ContinuationCriterion.{w}) (hξ : ξ < ω₁)
    (hR : R.IsModel) (ht : R.IsTerminalAt ξ) : ∃ P, R.HasRestrictedTerminalProperty P :=
  let ⟨_, hP⟩ := exists_hasTerminalProperty hcont hξ hR ht
  exists_hasRestrictedTerminalProperty_of_hasTerminalProperty hP

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Counting.Domains
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Set.Countable
-- import Mathlib.Order.SuccPred.Basic

/-!
# Domains with countable complements, disjoint successor losses, and subsingleton covers

Roadmap, the reduction of the main theorem to expansion domains, and Layers 5–6; the general
results of Layer 0 (subsingleton covers); semantic contract item 9.  Three general facts, with no
topology, measurability, or rank function: two about domains `D ⊆ Q` in a type `Q` of isomorphism
classes, and one about covers.

* `countable_split_of_uniform_domain`: a predicate constant on a domain with countable complement
  has a countable truth side or a countable false side.  With the countable complements given by
  InfinitaryLogic's `InfinitaryLogic.compl_countable_of_loss` and the uniformity by logical
  agreement on a domain, this yields countable sentence splits for InfinitaryLogic's
  `Descriptive/CountableSplits` and `Descriptive/SentenceSplits` interfaces.  A countable truth
  side or false side for every sentence is sentence minimality, the hypothesis of
  `MainTheorem.isThinOnNatModels_of_countable_truth_sides` (cf. [Mon, Definition XII.4]).
* `exists_injective_mem_sdiff_succ`: the successor losses `D ξ \ D (succ ξ)` of an antitone family
  are pairwise disjoint, so a choice of one point from each nonempty loss is injective.  This is
  the lower-bound choice; it uses neither countability of losses nor logical comparison.  For
  ordinals `Order.succ ξ` is definitionally `ξ + 1`, the form used by `compl_countable_of_loss`.
* `countable_of_subsingleton_cover`: a set covered by countably many subsingletons is countable;
  the subsingletons need not be disjoint.  This is the counting step of the countable successor
  losses (`VaughtConjecture.Expansion.Losses`), where the subsingletons are the sets of classes
  with a given terminal property.

Countable complements from countable successor losses is InfinitaryLogic's
`InfinitaryLogic.compl_countable_of_loss`, not restated here.  (InfinitaryLogic's
`mk_eq_aleph_one_of_domains` assumes that every point leaves some domain below `ω₁`, a global
eventual-departure hypothesis that the main theorem does not assume; it is not the route to the
cardinality bound here.)

## References

Minimally unbounded sentences are [Mon, Definition XII.4], for A. Montalbán, *Computable
Structure Theory: Beyond the arithmetic* (draft, 22 April 2025).
-/

namespace VaughtConjecture.Counting

/-- **Countable split from a uniform domain.**  If `D` has countable complement and `P` takes the
same truth value at all points of `D`, then `P` is true at only countably many points or false at
only countably many points. -/
theorem countable_split_of_uniform_domain {Q : Type*} {D : Set Q} (P : Q → Prop)
    (hsmall : Dᶜ.Countable) (huniform : ∀ q ∈ D, ∀ s ∈ D, P q ↔ P s) :
    {q | P q}.Countable ∨ {q | ¬ P q}.Countable := by
  by_cases hex : ∃ q ∈ D, P q
  · obtain ⟨q, hq, hp⟩ := hex
    refine .inr (hsmall.mono ?_)
    exact fun s hs hsD ↦ hs ((huniform q hq s hsD).1 hp)
  · refine .inl (hsmall.mono ?_)
    exact fun q hq hqD ↦ hex ⟨q, hqD, hq⟩

/-- **Injective choice from nonempty successor losses.**  For an antitone family `D` indexed by a
linear successor order and a set `S` of indices whose successor losses `D ξ \ D (succ ξ)` are
nonempty, some injective map sends each `ξ ∈ S` into its own loss. -/
theorem exists_injective_mem_sdiff_succ {α Q : Type*} [LinearOrder α] [SuccOrder α]
    {D : α → Set Q} (hD : Antitone D) {S : Set α}
    (hne : ∀ ξ ∈ S, (D ξ \ D (Order.succ ξ)).Nonempty) :
    ∃ f : S → Q, Function.Injective f ∧ ∀ ξ : S, f ξ ∈ D ξ \ D (Order.succ ξ) := by
  choose f hf using fun ξ : S ↦ hne ξ ξ.2
  refine ⟨f, fun ξ η hξη ↦ ?_, hf⟩
  have key : ∀ ξ η : S, ξ.1 < η.1 → f ξ ≠ f η := fun ξ η hlt heq ↦
    (hf ξ).2 (heq ▸ hD (Order.succ_le_of_lt hlt) (hf η).1)
  rcases lt_trichotomy ξ.1 η.1 with h | h | h
  · exact (key ξ η h hξη).elim
  · exact Subtype.ext h
  · exact (key η ξ h hξη.symm).elim

/-- **A set covered by countably many subsingletons is countable.**  The subsingletons need not be
disjoint. -/
theorem countable_of_subsingleton_cover {X I : Type*} [Countable I] {L : Set X} (S : I → Set X)
    (hS : ∀ i, (S i).Subsingleton) (hcov : L ⊆ ⋃ i, S i) : L.Countable :=
  (Set.countable_iUnion fun i ↦ (hS i).countable).mono hcov

end VaughtConjecture.Counting

end

-- VaughtConjecture.Comparison.GradedMatchingApplications
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Scott.GradedMatching

/-!
# The two applications of graded matching

InfinitaryLogic's `FirstOrder.Language.bfEquiv_of_gradedMatching` (`Scott/GradedMatching`) turns
a family `R α n a b` of relations between `n`-tuples of `M` and of `N`, graded by ordinals, that
is atomic at level `0`, lowers (`β ≤ α ≤ height`), and has the forth and back properties from
level `α + 1 ≤ height` to level `α`, into back-and-forth equivalence: a pair related at a level
`α ≤ height` (the *initial match*) is `BFEquiv α`.  Its relation is defined at every ordinal,
while the relations of the two applications below are defined only up to a level.  Each
application therefore puts the height guard `α ≤ η` and a selection of coordinates inside `R`,
and uses height `η`.  The ordinal induction is the upstream one; there is none here.

**(A) Approximate comparison of full presentations** (`roadmap/README.md`, "Reduction to full
presentations").  `FullPresentation.LevelObservations` are countable level sets `S η n` with
projections `τ` that compose exactly; an `ObservedPresentation` of `M` gives its closed tuples
(enumerations of finite closed sets), a closed extension of every closed tuple containing any
given point, and the observations of closed tuples at the levels up to its own.
`ApproxExtension H H' η` is the approximate extension property (AE) at `η`, and
`AtomicAtZero L H H'` the atomic agreement of equal observations at level `0`.  The relation is
`FullPresentation.ObsMatch`: `ObsMatch H H' hη hη' α m a' b'` holds when `α ≤ η` and there are
closed tuples `a`, `b` of one length `n` with equal observations at `α` and a selection
`s : Fin m → Fin n` of coordinates, repetitions allowed, with `a ∘ s = a'` and `b ∘ s = b'`.
The initial match is the given pair of closed tuples with equal observations at `η`, with the
given selection.  `FullPresentation.bfEquiv_comp_of_obs_eq` is the resulting comparison.

**(B) Condition 3 of the reduction to expansion domains, abstract form** (`roadmap/README.md`,
"Condition 3 from back-and-forth").  An `ExpansionMatchData L M N η` records, at each level `α`,
model expansions of the two fixed base structures `M` and `N` to the stage `λ_α`
(`ExpansionM α`, `ExpansionN α`), charts on `k` points (`Chart α k`, the stage types at `λ_α`),
and the *covers*: `coversM e t c` says that the tuple `c` of `M` enumerates an actual occurrence
of the chart `t` in the expansion `e`.  Its four laws are atomic agreement at level `0`,
lowering, forth, and back, each required only at levels at most the height `η`.  The relation
is `ExpansionMatchData.Match`: `D.Match α n a b` holds when `α ≤ η` and there are expansions of
`M` and `N` at `α`, a common chart `t` on `k` points, a cover of `t` in each expansion, and a
selector `s : Fin n → Fin k`, repetitions and the empty tuple allowed, through which `a` and `b`
factor.  The initial match is the common empty chart, from two separate hypotheses: the
existence of an occurrence of an empty chart in each expansion at the height, and the
compatibility of the two empty charts.  `ExpansionMatchData.bfEquiv_of_expansionMatch` concludes
`BFEquiv η 0 ![] ![]`.

This is on abstract hypotheses: nothing here constructs the model expansions, the charts, or the
covers, and nothing proves the laws.  Their instantiation to the expansion domains of the
construction (stage reduction for lowering, the one-block transfer for forth and back, the
closedness of the empty set for existence, `StageType.eq_of_zero` for compatibility) is the work
of Layer 5 and is not elaborated here.

**The initial match is a separate premise.**  The laws are closure conditions, satisfied by the
empty relation, so they relate no pair by themselves (the examples at the end).

**Language.**  Neither `BFEquiv` nor `bfEquiv_of_gradedMatching` assumes `[L.IsRelational]`, and
neither theorem here does.  For a language with function symbols, `SameAtomicType` compares
equalities and relations between coordinates, not terms, so `BFEquiv` is weaker than the usual
back-and-forth equivalence; the base language of both applications is relational, as the
passage to sentences (`BFEquiv_implies_agreeQR`) requires.  The levels are in `Ordinal.{0}`, the
universe of quantifier ranks of `L_{ω₁ω}` formulas.

## Main declarations

* `FullPresentation.ObsMatch` and `FullPresentation.bfEquiv_comp_of_obs_eq`: approximate
  comparison.
* `ExpansionMatchData`, `ExpansionMatchData.Match`, `ExpansionMatchData.bfEquiv_of_match`, and
  `ExpansionMatchData.bfEquiv_of_expansionMatch`: condition 3 in back-and-forth form.

## Placement

This file belongs to Layer 0 of `roadmap/README.md`.
-/

namespace VaughtConjecture.Comparison

open FirstOrder Language

universe u v w w' rM rN rC

/-! ### (A) Approximate comparison of full presentations -/

namespace FullPresentation

/-- **Level observations**: countable sets `S η n` of observed invariants of `n`-tuples at each
level `η`, with projections `τ` from a higher level to a lower one that compose exactly. -/
structure LevelObservations where
  /-- The observed invariants of `n`-tuples at level `η`. -/
  S : Ordinal.{0} → ℕ → Type
  /-- Each level set is countable. -/
  countable : ∀ η n, Countable (S η n)
  /-- The projection from level `ξ` down to a level `η ≤ ξ`. -/
  τ : ∀ {η ξ : Ordinal.{0}}, η ≤ ξ → ∀ {n : ℕ}, S ξ n → S η n
  /-- The projection to the same level is the identity. -/
  τ_refl : ∀ {η : Ordinal.{0}} {n : ℕ} (s : S η n), τ le_rfl s = s
  /-- Projections compose. -/
  τ_comp : ∀ {η ξ ζ : Ordinal.{0}} (h₁ : η ≤ ξ) (h₂ : ξ ≤ ζ) {n : ℕ} (s : S ζ n),
    τ h₁ (τ h₂ s) = τ (h₁.trans h₂) s

/-- An **observed presentation** of `M` at level `level`: its closed tuples, with a closed
extension of every closed tuple containing any given point, and the level observations of closed
tuples, coherent under the projections up to `level`.  Observations are defined only on closed
tuples and only at the levels `η ≤ level`; no observation type is required to be inhabited
outside that domain.  Fullness is not part of this structure. -/
structure ObservedPresentation (O : LevelObservations) (M : Type w) where
  /-- The level of the presentation. -/
  level : Ordinal.{0}
  /-- The closed tuples: enumerations of finite closed sets. -/
  IsClosed : ∀ {n : ℕ}, (Fin n → M) → Prop
  /-- Every point lies in a closed extension of every closed tuple. -/
  exists_closed_extension : ∀ {n : ℕ} (a : Fin n → M), IsClosed a → ∀ x : M,
    ∃ (k : ℕ) (c : Fin k → M) (j : Fin (n + k)),
      IsClosed (Fin.append a c) ∧ Fin.append a c j = x
  /-- The observation of a closed tuple at a level `η ≤ level`. -/
  obs : ∀ (η : Ordinal.{0}), η ≤ level → ∀ {n : ℕ} (a : Fin n → M), IsClosed a → O.S η n
  /-- The observations of a closed tuple are coherent under the projections. -/
  obs_τ : ∀ {η ξ : Ordinal.{0}} (h : η ≤ ξ) (hξ : ξ ≤ level) {n : ℕ} (a : Fin n → M)
    (ha : IsClosed a), O.τ h (obs ξ hξ a ha) = obs η (h.trans hξ) a ha

variable {L : Language.{u, v}}
variable {O : LevelObservations} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

variable (L) in
/-- **Atomic recovery at level `0`**, across the two structures: closed tuples with equal
observations at level `0` have the same atomic type in the base language. -/
def AtomicAtZero (H : ObservedPresentation O M) (H' : ObservedPresentation O N) : Prop :=
  ∀ {n : ℕ} (a : Fin n → M) (b : Fin n → N) (ha : H.IsClosed a) (hb : H'.IsClosed b),
    H.obs 0 zero_le a ha = H'.obs 0 zero_le b hb →
      SameAtomicType (L := L) a b

/-- **The approximate extension property (AE) at level `η`**, from `H` to `H'`: for closed tuples
`a` and `b` with equal observations at `η + 1`, every closed extension `a ++ c` in `H` is matched
by a closed extension `b ++ d` in `H'` of the same length, with equal observations at `η`.  The
target tuple `b` is kept literally; only the enlarged tuples are compared, one level down.  It is
asserted when both levels are at least `η + 1`.  (AE) in both directions is this property for
`(H, H')` and for `(H', H)`. -/
def ApproxExtension (H : ObservedPresentation O M) (H' : ObservedPresentation O N)
    (η : Ordinal.{0}) : Prop :=
  ∀ (hH : Order.succ η ≤ H.level) (hH' : Order.succ η ≤ H'.level) {n : ℕ} (a : Fin n → M)
    (b : Fin n → N) (ha : H.IsClosed a) (hb : H'.IsClosed b),
    H.obs (Order.succ η) hH a ha = H'.obs (Order.succ η) hH' b hb →
    ∀ {k : ℕ} (c : Fin k → M) (hc : H.IsClosed (Fin.append a c)),
      ∃ (d : Fin k → N) (hd : H'.IsClosed (Fin.append b d)),
        H.obs η ((Order.le_succ η).trans hH) (Fin.append a c) hc =
          H'.obs η ((Order.le_succ η).trans hH') (Fin.append b d) hd

/-- **The match of approximate comparison** at height `η`: `ObsMatch H H' hη hη' α m a' b'`
holds when `α ≤ η` and `a'` and `b'` are corresponding selections `a ∘ s` and `b ∘ s`,
repetitions allowed, of closed tuples `a` of `H` and `b` of `H'` with equal observations at `α`.
The height guard and the selection are part of the relation because observations are defined
only up to the levels of the presentations. -/
def ObsMatch (H : ObservedPresentation O M) (H' : ObservedPresentation O N) {η : Ordinal.{0}}
    (hη : η ≤ H.level) (hη' : η ≤ H'.level) (α : Ordinal.{0}) (m : ℕ) (a' : Fin m → M)
    (b' : Fin m → N) : Prop :=
  ∃ hα : α ≤ η, ∃ (n : ℕ) (a : Fin n → M) (b : Fin n → N) (ha : H.IsClosed a)
    (hb : H'.IsClosed b), H.obs α (hα.trans hη) a ha = H'.obs α (hα.trans hη') b hb ∧
      ∃ s : Fin m → Fin n, a ∘ s = a' ∧ b ∘ s = b'

/-- Equal observations at a level `ξ` give equal observations at every level `ζ ≤ ξ`, by the
coherence of the observations under the projections. -/
theorem obs_eq_of_le (H : ObservedPresentation O M) (H' : ObservedPresentation O N)
    {ζ ξ : Ordinal.{0}} (h : ζ ≤ ξ) (hξ : ξ ≤ H.level) (hξ' : ξ ≤ H'.level) {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} {ha : H.IsClosed a} {hb : H'.IsClosed b}
    (hobs : H.obs ξ hξ a ha = H'.obs ξ hξ' b hb) :
    H.obs ζ (h.trans hξ) a ha = H'.obs ζ (h.trans hξ') b hb :=
  (H.obs_τ h hξ a ha).symm.trans ((congrArg (O.τ h) hobs).trans (H'.obs_τ h hξ' b hb))

/-- The forth law of `ObsMatch`, from (AE) at `α` from `H` to `H'`: include the requested point
with the closed tuple in one closed extension, match it by (AE), and select the coordinates. -/
theorem ObsMatch.forth {H : ObservedPresentation O M} {H' : ObservedPresentation O N}
    {η : Ordinal.{0}} {hη : η ≤ H.level} {hη' : η ≤ H'.level} {α : Ordinal.{0}}
    (hae : ApproxExtension H H' α) (hα : α + 1 ≤ η) {m : ℕ} {a' : Fin m → M} {b' : Fin m → N}
    (hR : ObsMatch H H' hη hη' (α + 1) m a' b') (x : M) :
    ∃ y : N, ObsMatch H H' hη hη' α (m + 1) (Fin.snoc a' x) (Fin.snoc b' y) := by
  obtain ⟨_, n, a, b, ha, hb, hobs, s, rfl, rfl⟩ := hR
  obtain ⟨k, c, j, hc, rfl⟩ := H.exists_closed_extension a ha x
  -- `Order.succ α` is definitionally `α + 1`, so `hα` and `hobs` serve (AE) at `α` as they are.
  obtain ⟨d, hd, hcd⟩ := hae (hα.trans hη) (hα.trans hη') a b ha hb hobs c hc
  refine ⟨Fin.append b d j, (Order.le_succ α).trans hα, n + k, _, _, hc, hd, hcd,
    Fin.snoc (Fin.castAdd k ∘ s) j, ?_, ?_⟩ <;>
  · rw [Fin.comp_snoc, ← Function.comp_assoc]
    congr 2
    exact funext (Fin.append_left _ _)

/-- The back law of `ObsMatch`, from (AE) at `α` from `H'` to `H`. -/
theorem ObsMatch.back {H : ObservedPresentation O M} {H' : ObservedPresentation O N}
    {η : Ordinal.{0}} {hη : η ≤ H.level} {hη' : η ≤ H'.level} {α : Ordinal.{0}}
    (hae : ApproxExtension H' H α) (hα : α + 1 ≤ η) {m : ℕ} {a' : Fin m → M} {b' : Fin m → N}
    (hR : ObsMatch H H' hη hη' (α + 1) m a' b') (y : N) :
    ∃ x : M, ObsMatch H H' hη hη' α (m + 1) (Fin.snoc a' x) (Fin.snoc b' y) := by
  obtain ⟨_, n, a, b, ha, hb, hobs, s, rfl, rfl⟩ := hR
  obtain ⟨k, d, j, hd, rfl⟩ := H'.exists_closed_extension b hb y
  -- `Order.succ α` is definitionally `α + 1`, so `hα` and `hobs` serve (AE) at `α` as they are.
  obtain ⟨c, hc, hcd⟩ := hae (hα.trans hη') (hα.trans hη) b a hb ha hobs.symm d hd
  refine ⟨Fin.append a c j, (Order.le_succ α).trans hα, n + k, _, _, hc, hd, hcd.symm,
    Fin.snoc (Fin.castAdd k ∘ s) j, ?_, ?_⟩ <;>
  · rw [Fin.comp_snoc, ← Function.comp_assoc]
    congr 2
    exact funext (Fin.append_left _ _)

/-- **Approximate comparison.**  If two presentations of levels at least `η` satisfy the atomic
condition at `0` and (AE) in both directions at every level below `η`, then closed tuples with
equal observations at `η` are back-and-forth equivalent at `η` in the base structures, and so is
every corresponding selection `s` of their coordinates, repetitions allowed (`m = 0` compares the
structures).  The proof applies InfinitaryLogic's `bfEquiv_of_gradedMatching` with height `η` to
the relation `ObsMatch`; the initial match is the given pair `a`, `b` with the selection `s`.
The library's `SameAtomicType` covers relations and equalities on variables, not terms: for a
language with function symbols the conclusion is weaker than the usual `≡_η`; the base language
of the application is relational. -/
theorem bfEquiv_comp_of_obs_eq (H : ObservedPresentation O M) (H' : ObservedPresentation O N)
    (hzero : AtomicAtZero L H H') {η : Ordinal.{0}}
    (hae : ∀ ζ, ζ < η → ApproxExtension H H' ζ ∧ ApproxExtension H' H ζ)
    (hη : η ≤ H.level) (hη' : η ≤ H'.level)
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) (ha : H.IsClosed a) (hb : H'.IsClosed b)
    (hobs : H.obs η hη a ha = H'.obs η hη' b hb) {m : ℕ} (s : Fin m → Fin n) :
    BFEquiv (L := L) η m (a ∘ s) (b ∘ s) :=
  bfEquiv_of_gradedMatching (ObsMatch H H' hη hη') (height := η)
    (fun ⟨_, _, _, _, ha, hb, hobs, s, hs, hs'⟩ ↦
      hs ▸ hs' ▸ (hzero _ _ ha hb hobs).relabel s)
    (fun hβα _ ⟨hα, _, _, _, ha, hb, hobs, s, hs, hs'⟩ ↦
      ⟨hβα.trans hα, _, _, _, ha, hb, obs_eq_of_le H H' hβα _ _ hobs, s, hs, hs'⟩)
    -- (AE) is stated with `Order.succ α`, definitionally `α + 1`; `α + 1 ≤ η` gives `α < η`.
    (fun hα hR x ↦ hR.forth (hae _ (Order.add_one_le_iff.mp hα)).1 hα x)
    (fun hα hR y ↦ hR.back (hae _ (Order.add_one_le_iff.mp hα)).2 hα y)
    le_rfl ⟨le_rfl, n, a, b, ha, hb, hobs, s, rfl, rfl⟩

end FullPresentation

/-! ### (B) Condition 3 of the reduction to expansion domains, abstract form -/

/-- **Expansion-match data at height `η`** between `L`-structures `M` and `N`: at each level `α`,
the model expansions of `M` and of `N` to the stage `λ_α`, the charts on `k` points at `α` (the
stage types at `λ_α`), and the covers of a chart in an expansion (`coversM e t c`: the tuple `c`
of `M` enumerates an actual occurrence of `t` in `e`), with four laws, each only at levels at
most `η`: atomic agreement at level `0`, lowering, forth, and back.  These are abstract
hypotheses: nothing here constructs the expansions or proves the laws. -/
structure ExpansionMatchData (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M]
    [L.Structure N] (η : Ordinal.{0}) where
  /-- The model expansions of `M` to the stage `λ_α`. -/
  ExpansionM : Ordinal.{0} → Type rM
  /-- The model expansions of `N` to the stage `λ_α`. -/
  ExpansionN : Ordinal.{0} → Type rN
  /-- The charts on `k` points at level `α` (stage types at `λ_α` on `k` points). -/
  Chart : Ordinal.{0} → ℕ → Type rC
  /-- `coversM e t c`: the tuple `c` enumerates an actual occurrence of the chart `t` in the
  expansion `e` of `M`. -/
  coversM : ∀ {α : Ordinal.{0}} {k : ℕ}, ExpansionM α → Chart α k → (Fin k → M) → Prop
  /-- `coversN f t d`: the tuple `d` enumerates an actual occurrence of the chart `t` in the
  expansion `f` of `N`. -/
  coversN : ∀ {α : Ordinal.{0}} {k : ℕ}, ExpansionN α → Chart α k → (Fin k → N) → Prop
  /-- **Atomic agreement at level `0`**: two covers of one chart at level `0` have the same
  atomic type in the base language. -/
  atomic : ∀ {k : ℕ} {e : ExpansionM 0} {f : ExpansionN 0} {t : Chart 0 k} {c : Fin k → M}
    {d : Fin k → N}, coversM e t c → coversN f t d → SameAtomicType (L := L) c d
  /-- **Lowering**: for `β ≤ α ≤ η`, two covers of one chart at level `α` are covers, by the same
  tuples, of one chart at level `β` in some expansions at `β` (in the application, the
  reductions of the expansions and of the chart; no uniqueness of expansions is used). -/
  lower : ∀ {α β : Ordinal.{0}}, β ≤ α → α ≤ η → ∀ {k : ℕ} {e : ExpansionM α}
    {f : ExpansionN α} {t : Chart α k} {c : Fin k → M} {d : Fin k → N},
    coversM e t c → coversN f t d →
      ∃ (e' : ExpansionM β) (f' : ExpansionN β) (t' : Chart β k), coversM e' t' c ∧ coversN f' t' d
  /-- **Forth**: for `α + 1 ≤ η`, two covers `c` and `d` of one chart at level `α + 1` and a point
  `x` of `M` give covers `c'` and `d'` of one chart at level `α` that extend `c` and `d` along a
  common map `j`, with `x` among the coordinates of `c'` (in the application, the one-block
  transfer, with a closed extension containing `x`). -/
  forth : ∀ {α : Ordinal.{0}}, α + 1 ≤ η → ∀ {k : ℕ} {e : ExpansionM (α + 1)}
    {f : ExpansionN (α + 1)} {t : Chart (α + 1) k} {c : Fin k → M} {d : Fin k → N},
    coversM e t c → coversN f t d → ∀ x : M,
      ∃ (e' : ExpansionM α) (f' : ExpansionN α) (k' : ℕ) (t' : Chart α k') (c' : Fin k' → M)
        (d' : Fin k' → N) (j : Fin k → Fin k') (i : Fin k'),
        coversM e' t' c' ∧ coversN f' t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ c' i = x
  /-- **Back**: the forth law with the roles of `M` and `N` exchanged, for a point `y` of `N`. -/
  back : ∀ {α : Ordinal.{0}}, α + 1 ≤ η → ∀ {k : ℕ} {e : ExpansionM (α + 1)}
    {f : ExpansionN (α + 1)} {t : Chart (α + 1) k} {c : Fin k → M} {d : Fin k → N},
    coversM e t c → coversN f t d → ∀ y : N,
      ∃ (e' : ExpansionM α) (f' : ExpansionN α) (k' : ℕ) (t' : Chart α k') (c' : Fin k' → M)
        (d' : Fin k' → N) (j : Fin k → Fin k') (i : Fin k'),
        coversM e' t' c' ∧ coversN f' t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ d' i = y

namespace ExpansionMatchData

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  {η : Ordinal.{0}}

/-- **The match of condition 3** at height `η`: `D.Match α n a b` holds when `α ≤ η` and there
are expansions of `M` and `N` at `α`, a common chart `t` on `k` points with a cover `c` in the
first and `d` in the second, and a selector `s : Fin n → Fin k`, repetitions and the empty tuple
allowed, with `c ∘ s = a` and `d ∘ s = b`. -/
def Match (D : ExpansionMatchData.{u, v, w, w', rM, rN, rC} L M N η) (α : Ordinal.{0}) (n : ℕ)
    (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∃ _ : α ≤ η, ∃ (e : D.ExpansionM α) (f : D.ExpansionN α) (k : ℕ) (t : D.Chart α k)
    (c : Fin k → M) (d : Fin k → N),
    D.coversM e t c ∧ D.coversN f t d ∧ ∃ s : Fin n → Fin k, c ∘ s = a ∧ d ∘ s = b

variable (D : ExpansionMatchData.{u, v, w, w', rM, rN, rC} L M N η)

/-- Every pair related by `D.Match` at a level `α ≤ η` is back-and-forth equivalent at `α`: the
relation `D.Match` satisfies the laws of InfinitaryLogic's `bfEquiv_of_gradedMatching` with
height `η`. -/
theorem bfEquiv_of_match {α : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hR : D.Match α n a b) : BFEquiv (L := L) α n a b :=
  bfEquiv_of_gradedMatching D.Match (height := η)
    (fun ⟨_, _, _, _, _, _, _, hc, hd, s, hs, hs'⟩ ↦ hs ▸ hs' ▸ (D.atomic hc hd).relabel s)
    (fun hβα hαη ⟨_, _, _, _, _, _, _, hc, hd, hsel⟩ ↦
      have ⟨e', f', t', hc', hd'⟩ := D.lower hβα hαη hc hd
      ⟨hβα.trans hαη, e', f', _, t', _, _, hc', hd', hsel⟩)
    (fun hα ⟨_, _, _, _, _, _, _, hc, hd, s, hs, hs'⟩ x ↦
      have ⟨e', f', _, t', c', d', j, i, hc', hd', hj, hj', hi⟩ := D.forth hα hc hd x
      ⟨d' i, (le_self_add).trans hα, e', f', _, t', c', d', hc', hd', Fin.snoc (j ∘ s) i,
        by rw [Fin.comp_snoc, ← Function.comp_assoc, hj, hs, hi],
        by rw [Fin.comp_snoc, ← Function.comp_assoc, hj', hs']⟩)
    (fun hα ⟨_, _, _, _, _, _, _, hc, hd, s, hs, hs'⟩ y ↦
      have ⟨e', f', _, t', c', d', j, i, hc', hd', hj, hj', hi⟩ := D.back hα hc hd y
      ⟨c' i, (le_self_add).trans hα, e', f', _, t', c', d', hc', hd', Fin.snoc (j ∘ s) i,
        by rw [Fin.comp_snoc, ← Function.comp_assoc, hj, hs],
        by rw [Fin.comp_snoc, ← Function.comp_assoc, hj', hs', hi]⟩)
    hR.1 hR

/-- **Condition 3 in back-and-forth form, on abstract hypotheses.**  Given expansion-match data
at height `η`, the empty tuples of `M` and `N` are back-and-forth equivalent at `η`.  The initial
match, `D.Match η 0 ![] ![]` through the common empty chart, comes from two separate hypotheses:
`exists_empty_chart`, that each of some expansions of `M` and of `N` at `η` has an occurrence of a
chart on zero points (in the application, the empty set is closed in both expansions), and
`compat`, that the two empty charts so obtained are equal (in the application,
`StageType.eq_of_zero`).  The proof applies InfinitaryLogic's `bfEquiv_of_gradedMatching` with
height `η` to `D.Match`.  Nothing here constructs the expansions: their instantiation to the
expansion domains of the construction is the work of Layer 5 and is not elaborated. -/
theorem bfEquiv_of_expansionMatch
    (exists_empty_chart : (∃ (e : D.ExpansionM η) (t : D.Chart η 0), D.coversM e t ![]) ∧
      ∃ (f : D.ExpansionN η) (t : D.Chart η 0), D.coversN f t ![])
    (compat : ∀ {e : D.ExpansionM η} {f : D.ExpansionN η} {t t' : D.Chart η 0},
      D.coversM e t ![] → D.coversN f t' ![] → t = t') :
    BFEquiv (L := L) (M := M) (N := N) η 0 ![] ![] :=
  have ⟨⟨e, t, hc⟩, ⟨f, _, hd⟩⟩ := exists_empty_chart
  D.bfEquiv_of_match ⟨le_rfl, e, f, 0, t, ![], ![], hc, compat hc hd ▸ hd, id, rfl, rfl⟩

end ExpansionMatchData

/-! ### Regressions -/

section Examples

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- The identity match: through `bfEquiv_of_gradedMatching`, the relation `a = b` on one
structure recovers InfinitaryLogic's `BFEquiv.refl` at every level up to the height. -/
example {height α : Ordinal.{0}} (hα : α ≤ height) {n : ℕ} (a : Fin n → M) :
    BFEquiv (L := L) α n a a :=
  bfEquiv_of_gradedMatching (fun _ _ a b ↦ a = b) (height := height)
    (fun h ↦ h ▸ SameAtomicType.refl _) (fun _ _ ↦ id)
    (fun _ h x ↦ ⟨x, h ▸ rfl⟩) (fun _ h y ↦ ⟨y, h ▸ rfl⟩) hα rfl

/-- The identity match in the form of condition 3: on one structure, with the tuples themselves
as charts, a single expansion at each level, and `t = c` as the cover, the four laws hold, and
`bfEquiv_of_expansionMatch` gives `BFEquiv η 0 ![] ![]`. -/
example (η : Ordinal.{0}) : BFEquiv (L := L) (M := M) (N := M) η 0 ![] ![] :=
  ExpansionMatchData.bfEquiv_of_expansionMatch (L := L)
    { ExpansionM := fun _ ↦ PUnit.{1}
      ExpansionN := fun _ ↦ PUnit.{1}
      Chart := fun _ k ↦ Fin k → M
      coversM := fun _ t c ↦ t = c
      coversN := fun _ t d ↦ t = d
      atomic := by rintro _ _ _ _ _ _ rfl rfl; exact SameAtomicType.refl _
      lower := by rintro _ _ _ _ _ _ _ _ _ _ rfl rfl; exact ⟨⟨⟩, ⟨⟩, _, rfl, rfl⟩
      forth := by
        rintro _ _ k _ _ t _ _ rfl rfl x
        exact ⟨⟨⟩, ⟨⟩, k + 1, Fin.snoc t x, _, _, Fin.castSucc, Fin.last k, rfl, rfl,
          funext fun _ ↦ by simp, funext fun _ ↦ by simp, by simp⟩
      back := by
        rintro _ _ k _ _ t _ _ rfl rfl y
        exact ⟨⟨⟩, ⟨⟩, k + 1, Fin.snoc t y, _, _, Fin.castSucc, Fin.last k, rfl, rfl,
          funext fun _ ↦ by simp, funext fun _ ↦ by simp, by simp⟩ }
    ⟨⟨⟨⟩, _, rfl⟩, ⟨⟩, _, rfl⟩ (fun hc hd ↦ hc.trans hd.symm)

/-- The empty relation satisfies all four laws of `bfEquiv_of_gradedMatching`, so the laws give
no related pair: without an initial match nothing follows. -/
example (height : Ordinal.{0}) :
    let R : Ordinal.{0} → (n : ℕ) → (Fin n → M) → (Fin n → N) → Prop := fun _ _ _ _ ↦ False
    (∀ {n a b}, R 0 n a b → SameAtomicType (L := L) a b) ∧
      (∀ {α β n a b}, β ≤ α → α ≤ height → R α n a b → R β n a b) ∧
      (∀ {α n a b}, α + 1 ≤ height → R (α + 1) n a b →
        ∀ x : M, ∃ y : N, R α (n + 1) (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ {α n a b}, α + 1 ≤ height → R (α + 1) n a b →
        ∀ y : N, ∃ x : M, R α (n + 1) (Fin.snoc a x) (Fin.snoc b y)) ∧
      ∀ {α n a b}, ¬ R α n a b :=
  ⟨False.elim, fun _ _ ↦ id, fun _ ↦ False.elim, fun _ ↦ False.elim, id⟩

/-- In the form of condition 3: with no expansions at any level, the four laws hold vacuously,
the data relate no pair, and the existence half of the initial match fails, so
`bfEquiv_of_expansionMatch` does not apply. -/
example (η : Ordinal.{0}) :
    ∃ D : ExpansionMatchData.{u, v, w, w', 0, 0, 0} L M N η,
      (∀ α n a b, ¬ D.Match α n a b) ∧
        ¬ ∃ (e : D.ExpansionM η) (t : D.Chart η 0), D.coversM e t ![] :=
  ⟨{ ExpansionM := fun _ ↦ Empty
     ExpansionN := fun _ ↦ Empty
     Chart := fun _ _ ↦ Unit
     coversM := fun _ _ _ ↦ True
     coversN := fun _ _ _ ↦ True
     atomic := fun {_ e} ↦ e.elim
     lower := by intro _ _ _ _ _ e; exact e.elim
     forth := by intro _ _ _ e; exact e.elim
     back := by intro _ _ _ e; exact e.elim },
    fun _ _ _ _ ⟨_, e, _⟩ ↦ e.elim, fun ⟨e, _⟩ ↦ e.elim⟩

/-- Height `0`: the forth and back laws are vacuous (`α + 1 ≤ 0` never holds), and approximate
comparison at `η = 0` needs no (AE): equal observations at `0` give `BFEquiv 0`. -/
example {O : FullPresentation.LevelObservations} (H : FullPresentation.ObservedPresentation O M)
    (H' : FullPresentation.ObservedPresentation O N) (hzero : FullPresentation.AtomicAtZero L H H')
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) (ha : H.IsClosed a) (hb : H'.IsClosed b)
    (hobs : H.obs 0 zero_le a ha = H'.obs 0 zero_le b hb) :
    BFEquiv (L := L) (0 : Ordinal.{0}) n a b :=
  FullPresentation.bfEquiv_comp_of_obs_eq H H' hzero (fun _ h ↦ absurd h (by simp))
    zero_le zero_le a b ha hb hobs id

/-- Height `0` in the form of condition 3: data at `η = 0` whose forth and back laws hold
vacuously (`α + 1 ≤ 0` never holds), so only atomic agreement, lowering, and the initial match
are used, and `bfEquiv_of_expansionMatch` gives `BFEquiv 0 0 ![] ![]`. -/
example : BFEquiv (L := L) (M := M) (N := M) (0 : Ordinal.{0}) 0 ![] ![] :=
  ExpansionMatchData.bfEquiv_of_expansionMatch (L := L)
    { ExpansionM := fun _ ↦ PUnit.{1}
      ExpansionN := fun _ ↦ PUnit.{1}
      Chart := fun _ k ↦ Fin k → M
      coversM := fun _ t c ↦ t = c
      coversN := fun _ t d ↦ t = d
      atomic := by rintro _ _ _ _ _ _ rfl rfl; exact SameAtomicType.refl _
      lower := by rintro _ _ _ _ _ _ _ _ _ _ rfl rfl; exact ⟨⟨⟩, ⟨⟩, _, rfl, rfl⟩
      forth := fun h ↦ absurd h (by simp)
      back := fun h ↦ absurd h (by simp) }
    ⟨⟨⟨⟩, _, rfl⟩, ⟨⟩, _, rfl⟩ (fun hc hd ↦ hc.trans hd.symm)

/-- A selector with repeated coordinates: the two-fold repetition of the first coordinate of a
pair of closed tuples with equal observations. -/
example {O : FullPresentation.LevelObservations} (H : FullPresentation.ObservedPresentation O M)
    (H' : FullPresentation.ObservedPresentation O N) (hzero : FullPresentation.AtomicAtZero L H H')
    {η : Ordinal.{0}}
    (hae : ∀ ζ, ζ < η → FullPresentation.ApproxExtension H H' ζ ∧
      FullPresentation.ApproxExtension H' H ζ)
    (hη : η ≤ H.level) (hη' : η ≤ H'.level) (a : Fin 1 → M) (b : Fin 1 → N)
    (ha : H.IsClosed a) (hb : H'.IsClosed b) (hobs : H.obs η hη a ha = H'.obs η hη' b hb) :
    BFEquiv (L := L) η 2 (fun _ ↦ a 0) (fun _ ↦ b 0) :=
  FullPresentation.bfEquiv_comp_of_obs_eq H H' hzero hae hη hη' a b ha hb hobs (fun _ ↦ 0)

end Examples

end VaughtConjecture.Comparison

end

-- VaughtConjecture.Expansion.Agreement
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Descriptive.SatisfactionBorel
-- import InfinitaryLogic.Karp.CarrierTheorem
-- import InfinitaryLogic.Lomega1omega.OpenBoundsSemantics
-- import InfinitaryLogic.Lomega1omega.QuantifierRank
-- import VaughtConjecture.Comparison.GradedMatchingApplications
-- import VaughtConjecture.Realization.Expansion
-- import VaughtConjecture.Realization.Receiving

/-!
# Condition 3 from model expansions, conditional on finite-extension receiving

Roadmap, the reduction of the main theorem to expansion domains ("Condition 3 from
back-and-forth") and Layer 5 (the one-block transfer and the sharp sentence comparison); semantic
contract, items 6, 9 and 12.

This file instantiates the abstract expansion-match data of
`VaughtConjecture.Comparison.GradedMatchingApplications` (`ExpansionMatchData`) by the model
expansions of two base structures `M` and `N` (`VaughtConjecture.Realization.Expansion`): at
level `α` the expansions are those to the block stage `λ_α = ω + ω · α` (`blockStage α`, the
stage at which the block `[λ_α, λ_α + ω)` begins; `ModelExpansion M (blockStage α)`), the charts
on `k` points are the stage types at `λ_α` on `k` points, and a tuple covers a chart in an
expansion when it enumerates an actual occurrence of it (`Realization.Covers`).

**Finite-extension receiving.**  A realization has **finite-extension receiving**
(`Realization.HasFiniteExtensionReceiving`, in `VaughtConjecture.Realization.Model`) when, for
every actual root `t` of type `p`, every legal stage type `D` with an embedding `g` of coordinates
along which it restricts to `p`, and every permitted cutoff `c`, some injective tuple `u` extends
the root along `g` literally (`g.trans u = t`) and has a type in the receiving family of `D` at
`c`.  The donor `D` may add several points at once.  It implies the finite-cut receiving property
(`HasFiniteExtensionReceiving.hasFiniteCutReceiving`, the case of one new point), and conversely,
for an exactly consistent realization at a stage that is zero or a limit, finite-cut receiving
gives finite-extension receiving (`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`,
in `VaughtConjecture.Realization.Receiving`: the new points are added one at a time along the
closed faces of the donor's plan, at an auxiliary self-visible cap).
`FiniteExtensionReceiving` is the statement that every model at a countable limit stage has
finite-extension receiving, and `FiniteCutReceiving` the statement that every such model has
finite-cut receiving, (R1) of the table of Layer 3.  The first follows from the second
(`FiniteCutReceiving.finiteExtensionReceiving`), and they are equivalent
(`finiteExtensionReceiving_iff`).  **(R1) is not proved here, and nothing here proves it**: the
theorems below take `FiniteExtensionReceiving` as an explicit hypothesis, which
`FiniteCutReceiving.finiteExtensionReceiving` supplies from (R1), and they remain conditional on
(R1).  (R1) itself is open in general: the universal gated extension hypothesis
`StageType.HasGatedPinnedExtensions` fails at every stage
(`GatedExtensionCounterexample.not_hasGatedPinnedExtensions`), its coupled form
`StageType.HasCoupledGatedPinnedExtensions` is false at every stage above `1`
(`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`), and finite-cut
receiving is proved for the top-free witnesses (`hasFiniteCutReceiving_reconstruct`), not for all
models.

**The laws.**

* *Atomic agreement, lowering, existence and compatibility are unconditional.*  Two covers of
  one chart have the same atomic type in the base language at every level
  (`Realization.Covers.sameAtomicType`), not only at level `0`.  Lowering reduces both expansions
  and the chart to the lower block stage (`exists_reduce_covers`), by the same tuples; no
  uniqueness or coherence of expansions is used.  Every expansion at `λ_η` has a cover of a chart
  on no points (`ModelExpansion.exists_covers_zero`), and any two stage types on no points are
  equal (`StageType.eq_of_zero`).
* *Forth and back for an already-covered point are unconditional*
  (`exists_extend_covers_of_mem_range`, `exists_extend_covers_back_of_mem_range`): the extended
  covers are the reductions of the given ones, with the identity as common map.
* *Forth and back in general are conditional on finite-extension receiving* in the expansion of
  `N` for forth and of `M` for back (`exists_extend_covers`, `exists_extend_covers_back`).  For a
  new point `x` of `M`, cover the tuple `c` followed by `x` by a typed tuple `u` of the expansion
  `e` of `M` at `λ_{α+1}`, as an initial segment (`IsCovering.exists_castAdd`); its type `D` is
  legal and restricts to the common chart `t` along the face `g` of the coordinates of `c`.
  Finite-extension receiving in the expansion `f` of `N` at the permitted cutoff `λ_α`
  (`isPermittedCutoff_blockStage`) gives `u'` with `g.trans u' = d` and a type in the receiving
  family of `D` at `λ_α`, whose stage reduction to `λ_α` is that of `D`
  (`StageType.reduce_eq_of_mem_receivingFamily`).  The new chart is `D` reduced to `λ_α`,
  covered by `u` and `u'` in the reduced expansions.  The donor `D` is already a type at
  `λ_{α+1}`, so it is its own lift: no projected-donor lifting is used, and only the one cutoff
  `λ_α` is used (semantic contract, item 12).

**Consequences.**  With finite-extension receiving as a hypothesis, the data form
`ExpansionMatchData baseLanguage.{0} M N η` for `η < ω₁` (`expansionMatchData`), so the empty
tuples of two base structures with model expansions to `λ_η` are back-and-forth equivalent at
`η` (`bfEquiv_of_modelExpansions`).  By InfinitaryLogic's `BFEquiv_implies_agreeQR`, through the
passage from a sentence to a formula with no free variables (`BoundedFormulaω.openBounds`, which
keeps the quantifier rank and the semantics), the two structures agree on every sentence of
quantifier rank at most `η` (`realize_iff_of_modelExpansions`), and so do two codes on `ℕ`
(`mem_modelsOf_iff_of_modelExpansions`).  More generally, the initial match may be any common
chart: covers `c` and `d` of one stage type at `λ_η` in model expansions of `M` and `N`, and a
selector `s`, give back-and-forth equivalent tuples `c ∘ s` and `d ∘ s` at `η`
(`ModelExpansion.bfEquiv_comp_of_covers`), which satisfy the same formulas of quantifier rank at
most `η` (`ModelExpansion.realize_comp_iff_of_covers`).  The case `η = 0` needs no hypothesis,
since the forth and back laws are vacuous there (`VaughtConjecture.Expansion.AgreementExamples`).

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe v w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage Comparison

namespace Expansion

/-- **Finite-extension receiving for models** on the carriers in the universe `w`: every model at
a countable limit stage has finite-extension receiving.  It follows from finite-cut receiving of
models (`FiniteCutReceiving.finiteExtensionReceiving`), which is (R1) of the table of Layer 3,
open. -/
structure FiniteExtensionReceiving : Prop where
  /-- Every model at a countable limit stage has finite-extension receiving. -/
  receive : ∀ {α : Ordinal.{0}} {M : Type w}, Order.IsSuccLimit α → α < ω₁ →
    ∀ R : Realization.{0, w} α M, R.IsModel → R.HasFiniteExtensionReceiving

/-- **Finite-cut receiving for models** on the carriers in the universe `w`: every model at a
countable limit stage has the finite-cut receiving property.  This is (R1) of the table of Layer 3,
still to be proved.  The coupled gated pinned extension property, under which it was stated
conditionally, is false at every stage above `1`
(`CoupledGatedExtensionCounterexample.not_hasCoupledGatedPinnedExtensions`), and that conditional
is retired. -/
structure FiniteCutReceiving : Prop where
  /-- Every model at a countable limit stage has finite-cut receiving. -/
  receive : ∀ {α : Ordinal.{0}} {M : Type w}, Order.IsSuccLimit α → α < ω₁ →
    ∀ R : Realization.{0, w} α M, R.IsModel → R.HasFiniteCutReceiving

/-- **Finite-cut receiving of models gives finite-extension receiving of models**
(`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`).  Only exact consistency of the
models and the limit stage are used; the countability of the stage is not. -/
theorem FiniteCutReceiving.finiteExtensionReceiving (h : FiniteCutReceiving.{w}) :
    FiniteExtensionReceiving.{w} :=
  ⟨fun hα hω R hR ↦ (h.receive hα hω R hR).hasFiniteExtensionReceiving hR.isConsistent
    hα.isSuccPrelimit⟩

/-- Finite-extension receiving of models is equivalent to finite-cut receiving of models. -/
theorem finiteExtensionReceiving_iff : FiniteExtensionReceiving.{w} ↔ FiniteCutReceiving.{w} :=
  ⟨fun h ↦ ⟨fun hα hω R hR ↦ (h.receive hα hω R hR).hasFiniteCutReceiving⟩,
    FiniteCutReceiving.finiteExtensionReceiving⟩

/-! ### The unconditional laws -/

variable {M : Type v} {N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]

/-- **Lowering**: two covers of one chart at `λ_α` give covers, by the same tuples, of one chart
at `λ_β` for `β ≤ α`: the reductions of the expansions and of the chart. -/
theorem exists_reduce_covers {α β : Ordinal.{0}} (hβα : β ≤ α) {k : ℕ}
    {e : ModelExpansion M (blockStage α)} {f : ModelExpansion N (blockStage α)}
    {t : StageType.{0} (blockStage α) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) :
    ∃ (e' : ModelExpansion M (blockStage β)) (f' : ModelExpansion N (blockStage β))
      (t' : StageType.{0} (blockStage β) k), e'.1.Covers t' c ∧ f'.1.Covers t' d :=
  ⟨e.reduceBlock hβα, f.reduceBlock hβα, t.reduce (isSuccPrelimit_blockStage β), hc.reduce _,
    hd.reduce _⟩

/-- **Forth for an already-covered point**: if `x` is a coordinate of the cover `c`, the
reductions of the covers to `λ_α` serve, with the identity as common map.  No receiving is
used. -/
theorem exists_extend_covers_of_mem_range {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) {x : M} (hx : x ∈ Set.range c) :
    ∃ (e' : ModelExpansion M (blockStage α)) (f' : ModelExpansion N (blockStage α)) (k' : ℕ)
      (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      e'.1.Covers t' c' ∧ f'.1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ c' i = x := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨e', f', t', hc', hd'⟩ := exists_reduce_covers (Order.le_succ α) hc hd
  exact ⟨e', f', k, t', c, d, id, i, hc', hd', rfl, rfl, rfl⟩

/-- **Back for an already-covered point**: `exists_extend_covers_of_mem_range` with the roles of
`M` and `N` exchanged.  No receiving is used. -/
theorem exists_extend_covers_back_of_mem_range {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) {y : N} (hy : y ∈ Set.range d) :
    ∃ (e' : ModelExpansion M (blockStage α)) (f' : ModelExpansion N (blockStage α)) (k' : ℕ)
      (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      e'.1.Covers t' c' ∧ f'.1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ d' i = y := by
  obtain ⟨f', e', k', t', d', c', j, i, hd', hc', hj, hj', hi⟩ :=
    exists_extend_covers_of_mem_range hd hc hy
  exact ⟨e', f', k', t', c', d', j, i, hc', hd', hj', hj, hi⟩

/-! ### Forth and back, conditional on finite-extension receiving -/

/-- **Forth, conditional on finite-extension receiving in the expansion of `N`**: two covers `c`
and `d` of one chart at `λ_{α+1}` and a point `x` of `M` give covers `c'` and `d'` of one chart
at `λ_α`, extending `c` and `d` along a common map, with `x` among the coordinates of `c'`.  The
chart is the reduction to `λ_α` of the type `D` at `λ_{α+1}` of a typed tuple of `e` starting
with `c` and `x`; `d'` is received for `D` over `d` at the permitted cutoff `λ_α`.

This is conditional on finite-extension receiving of the expansion `f` (`hf`), which follows from
its finite-cut receiving (`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`);
finite-cut receiving of models, (R1), is open. -/
theorem exists_extend_covers {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    (hf : f.1.HasFiniteExtensionReceiving)
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) (x : M) :
    ∃ (e' : ModelExpansion M (blockStage α)) (f' : ModelExpansion N (blockStage α)) (k' : ℕ)
      (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      e'.1.Covers t' c' ∧ f'.1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ c' i = x := by
  by_cases hx : x ∈ Set.range c
  · exact exists_extend_covers_of_mem_range hc hd hx
  have hR := e.2.isModel
  -- the cover `c` followed by the new point `x`
  have hinj : Function.Injective (Fin.snoc c x : Fin (k + 1) → M) :=
    Fin.snoc_injective_of_injective hc.injective hx
  obtain ⟨k₂, u, hu, hsome⟩ :=
    hR.isCovering.exists_castAdd hR.isConsistent ⟨Fin.snoc c x, hinj⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hsome
  have hu' (i : Fin (k + 1)) : u (Fin.castAdd k₂ i) = (Fin.snoc c x : Fin (k + 1) → M) i :=
    DFunLike.congr_fun hu i
  -- the face of the coordinates of `c`
  let g : Fin k ↪ Fin (k + 1 + k₂) := Fin.castSuccEmb.trans (Fin.castAddEmb k₂)
  have hgu : ⇑u ∘ ⇑g = c := funext fun i ↦ by simpa [g] using hu' i.castSucc
  have hgD : StageType.restrictFace g D = some t := by
    rw [← hR.isConsistent u D g hD, ← hc.eval_eq]
    congr 1
    ext i
    exact congrFun hgu i
  obtain ⟨u', hgu', q, hq, hq'⟩ := hf ⟨d, hd.injective⟩ t hd.eval_eq D g (hR.isLegal u D hD) hgD
    _ (isPermittedCutoff_blockStage α)
  refine ⟨e.reduceBlock (Order.le_succ α), f.reduceBlock (Order.le_succ α), k + 1 + k₂,
    D.reduce (isSuccPrelimit_blockStage α), u, u', g, Fin.castAdd k₂ (Fin.last k),
    (Realization.covers_of_eval u hD).reduce _, ?_, hgu, funext fun i ↦ ?_, ?_⟩
  · rw [← StageType.reduce_eq_of_mem_receivingFamily _ hq]
    exact (Realization.covers_of_eval u' hq').reduce _
  · exact DFunLike.congr_fun hgu' i
  · simpa using hu' (Fin.last k)

/-- **Back, conditional on finite-extension receiving in the expansion of `M`**:
`exists_extend_covers` with the roles of `M` and `N` exchanged, for a point `y` of `N`.

This is conditional on finite-extension receiving of the expansion of `M` (`he`), which follows
from its finite-cut receiving (`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`);
finite-cut receiving of models, (R1), is open. -/
theorem exists_extend_covers_back {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    (he : e.1.HasFiniteExtensionReceiving)
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) (y : N) :
    ∃ (e' : ModelExpansion M (blockStage α)) (f' : ModelExpansion N (blockStage α)) (k' : ℕ)
      (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      e'.1.Covers t' c' ∧ f'.1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧ d' i = y := by
  obtain ⟨f', e', k', t', d', c', j, i, hd', hc', hj, hj', hi⟩ := exists_extend_covers he hd hc y
  exact ⟨e', f', k', t', c', d', j, i, hc', hd', hj', hj, hi⟩

/-! ### The expansion-match data and condition 3 -/

variable (M N) in
/-- **The expansion-match data of two base structures** at a height `η < ω₁`: at level `α`, the
model expansions to `λ_α`, the stage types at `λ_α` as charts, and covers as actual occurrences.
Atomic agreement and lowering are unconditional; forth and back use finite-extension receiving at
the countable block stages `λ_{α+1}` with `α + 1 ≤ η`.

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`); that is (R1),
open. -/
def expansionMatchData (hrec : FiniteExtensionReceiving.{w}) (M N : Type w)
    [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] {η : Ordinal.{0}}
    (hη : η < ω₁) : ExpansionMatchData baseLanguage.{0} M N η where
  ExpansionM α := ModelExpansion M (blockStage α)
  ExpansionN α := ModelExpansion N (blockStage α)
  Chart α k := StageType.{0} (blockStage α) k
  coversM e t c := e.1.Covers t c
  coversN f t d := f.1.Covers t d
  atomic := fun {_ e f _ _ _} hc hd ↦ Realization.Covers.sameAtomicType e.2 f.2 hc hd
  lower hβα _ _ _ _ _ _ _ hc hd := exists_reduce_covers hβα hc hd
  forth hα _ _ f _ _ _ hc hd x :=
    exists_extend_covers (hrec.receive (isSuccLimit_blockStage _)
      (blockStage_lt_omega_one (hα.trans_lt hη)) f.1 f.2.isModel) hc hd x
  back hα _ e _ _ _ _ hc hd y :=
    exists_extend_covers_back (hrec.receive (isSuccLimit_blockStage _)
      (blockStage_lt_omega_one (hα.trans_lt hη)) e.1 e.2.isModel) hc hd y

variable {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]

/-- **Condition 3 in back-and-forth form, from model expansions**: two base structures with model
expansions to `λ_η`, for `η < ω₁`, have back-and-forth equivalent empty tuples at `η` in the base
language.  The initial match is the common chart on no points: each expansion has a cover of a
stage type on no points (`ModelExpansion.exists_covers_zero`), and there is only one such type
(`StageType.eq_of_zero`).

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`); that is (R1),
open. -/
theorem bfEquiv_of_modelExpansions (hrec : FiniteExtensionReceiving.{w}) {η : Ordinal.{0}}
    (hη : η < ω₁) (hM : Nonempty (ModelExpansion M (blockStage η)))
    (hN : Nonempty (ModelExpansion N (blockStage η))) :
    BFEquiv (L := baseLanguage.{0}) (M := M) (N := N) η 0 ![] ![] :=
  have ⟨e⟩ := hM
  have ⟨f⟩ := hN
  (expansionMatchData hrec M N hη).bfEquiv_of_expansionMatch
    ⟨⟨e, e.exists_covers_zero⟩, ⟨f, f.exists_covers_zero⟩⟩
    fun _ _ ↦ StageType.eq_of_zero _ _

/-- **Sentence agreement from model expansions**: two base structures with model expansions to
`λ_η`, for `η < ω₁`, satisfy the same sentences of quantifier rank at most `η`.  The sentence is
read as a formula with no free variables (`BoundedFormulaω.openBounds`, of the same quantifier
rank and the same truth), and InfinitaryLogic's `BFEquiv_implies_agreeQR` applies to the
back-and-forth equivalence of `bfEquiv_of_modelExpansions`.

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`); that is (R1),
open. -/
theorem realize_iff_of_modelExpansions (hrec : FiniteExtensionReceiving.{w}) {η : Ordinal.{0}}
    (hη : η < ω₁) (hM : Nonempty (ModelExpansion M (blockStage η)))
    (hN : Nonempty (ModelExpansion N (blockStage η))) (θ : baseLanguage.{0}.Sentenceω)
    (hθ : θ.qrank ≤ η) : θ.Realize M ↔ θ.Realize N :=
  (realize_openBounds θ Fin.elim0).symm.trans <|
    (BFEquiv_implies_agreeQR η Fin.elim0 Fin.elim0 (bfEquiv_of_modelExpansions hrec hη hM hN)
      θ.openBounds ((qrank_openBounds θ).le.trans hθ)).trans (realize_openBounds θ Fin.elim0)

/-- **Sentence agreement for codes on `ℕ`**: two codes whose structures have model expansions to
`λ_η`, for `η < ω₁`, lie in the same sets `ModelsOf θ` for the sentences `θ` of quantifier rank
at most `η`.  This is condition 3 of the reduction to expansion domains, for codes.

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`); that is (R1),
open. -/
theorem mem_modelsOf_iff_of_modelExpansions (hrec : FiniteExtensionReceiving.{0})
    {η : Ordinal.{0}} (hη : η < ω₁) (c₁ c₂ : StructureSpace baseLanguage.{0})
    (h₁ : Nonempty (@ModelExpansion ℕ c₁.toStructure (blockStage η)))
    (h₂ : Nonempty (@ModelExpansion ℕ c₂.toStructure (blockStage η)))
    (θ : baseLanguage.{0}.Sentenceω) (hθ : θ.qrank ≤ η) :
    c₁ ∈ ModelsOf θ ↔ c₂ ∈ ModelsOf θ :=
  -- membership in `ModelsOf θ` is, by definition, the realization of `θ` in the structure of the
  -- code, with the empty valuations (InfinitaryLogic's `ModelsOf` and `Sentenceω.Realize`)
  @realize_iff_of_modelExpansions ℕ ℕ c₁.toStructure c₂.toStructure hrec η hη h₁ h₂ θ hθ

end Expansion

/-! ### Comparison from a common chart -/

namespace ModelExpansion

open Expansion

variable {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]

/-- **Comparison from a common chart**: if model expansions `e` of `M` and `f` of `N` to `λ_η`,
for `η < ω₁`, have covers `c` and `d` of one stage type `t` at `λ_η` on `k` points, then for
every selector `s : Fin n → Fin k`, repetitions and the empty tuple allowed, the selected tuples
`c ∘ s` and `d ∘ s` are back-and-forth equivalent at `η` in the base language.  The initial match
is the given common chart with the selector `s` (`ExpansionMatchData.Match`), and the theorem is
`ExpansionMatchData.bfEquiv_of_match` for `expansionMatchData`.  With `n = 0` it compares the two
structures; with `s` the identity it compares the covers themselves.

This is conditional on finite-extension receiving of models (`hrec`), which the forth and back
laws require (`exists_extend_covers`, `exists_extend_covers_back`); it follows from finite-cut
receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`), which is (R1), open. -/
theorem bfEquiv_comp_of_covers (hrec : FiniteExtensionReceiving.{w}) {η : Ordinal.{0}}
    (hη : η < ω₁) (e : ModelExpansion M (blockStage η)) (f : ModelExpansion N (blockStage η))
    {k : ℕ} {t : StageType.{0} (blockStage η) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) {n : ℕ} (s : Fin n → Fin k) :
    BFEquiv (L := baseLanguage.{0}) η n (c ∘ s) (d ∘ s) :=
  (expansionMatchData hrec M N hη).bfEquiv_of_match
    ⟨le_rfl, e, f, k, t, c, d, hc, hd, s, rfl, rfl⟩

/-- **Formula agreement from a common chart**: under the hypotheses of `bfEquiv_comp_of_covers`,
the selected tuples `c ∘ s` and `d ∘ s` satisfy the same formulas of quantifier rank at most `η`
with free variables in `Fin n`, by InfinitaryLogic's `BFEquiv_implies_agreeQR`.

This is conditional on finite-extension receiving of models (`hrec`), which follows from
finite-cut receiving of models (`FiniteCutReceiving.finiteExtensionReceiving`); that is (R1),
open. -/
theorem realize_comp_iff_of_covers (hrec : FiniteExtensionReceiving.{w}) {η : Ordinal.{0}}
    (hη : η < ω₁) (e : ModelExpansion M (blockStage η)) (f : ModelExpansion N (blockStage η))
    {k : ℕ} {t : StageType.{0} (blockStage η) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) {n : ℕ} (s : Fin n → Fin k)
    (φ : baseLanguage.{0}.Formulaω (Fin n)) (hφ : φ.qrank ≤ η) :
    φ.Realize (c ∘ s) ↔ φ.Realize (d ∘ s) :=
  BFEquiv_implies_agreeQR η _ _ (e.bfEquiv_comp_of_covers hrec hη f hc hd s) φ hφ

end ModelExpansion

end VaughtConjecture

end

-- VaughtConjecture.Expansion.Domains
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Descriptive.SatisfactionBorel
-- import InfinitaryLogic.Descriptive.StructureIsoSetoid
-- import VaughtConjecture.Language.Density
-- import VaughtConjecture.Realization.Expansion

/-!
# The expansion domains

Roadmap, the reduction of the main theorem to expansion domains (condition 1) and Layer 5
(construct the expansion domain on actual isomorphism classes; downward closure and literal
same-carrier normalization); semantic contract, items 5, 9 and 12.

The classes are the models of the density sentence coded on `ℕ`, up to isomorphism:
`Quotient (isoSetoid densitySentence)`, from the infinitary-logic library.  The **expansion
domain** at `η` (`expansionDomain η`) is the set of classes with a coded representative on `ℕ`
whose structure has a model expansion to the block stage `λ_η = ω + ω · η`, on the same carrier
`ℕ` and with the structure of the code as its literal base reduct (`ModelExpansion`, in
`VaughtConjecture.Realization.Expansion`).  The definition is literal and unguarded: it is made at
every ordinal `η`, and no canonical expansion, no uniqueness of expansions, and no coherence of
expansions at different stages enter it.

**Up to isomorphism.**  A model expansion transports along an isomorphism of base structures
(`ModelExpansion.map`), so membership does not depend on the representative: a class is in the
domain at `η` exactly when the structure of *any* of its codes has a model expansion to `λ_η`
(`mem_expansionDomain_iff`).

**Downward closure.**  The domains decrease (`expansionDomain_antitone`): an expansion to `λ_η`
reduces to an expansion to `λ_ξ` for `ξ ≤ η` (`ModelExpansion.reduceBlock`), with the same
representative.

**Emptiness above `ω₁`.**  A model on a countable carrier has a countable stage
(`Realization.IsModel.lt_omega_one`, by the uniformity clause), and `η ≤ λ_η`, so the domains at
`η ≥ ω₁` are empty (`expansionDomain_eq_empty`), with no guard in the definition.

**The domain at `0`.**  A model expansion to `λ_0 = ω` is the realization of its base structure
(`ModelExpansion.val_eq_toRealization`), so a class is in the domain at `0` exactly when the
realization of the structure of a code of it is a model (`mem_expansionDomain_zero_iff`,
unconditional).  That the domain at `0` is every class (`expansionDomain_zero`) is therefore
equivalent to the modelhood of these realizations, and it is proved **conditional on the
cap-to-model theorem** at `ω` on `ℕ` (Layer 3, 3.4; checkpoint 4; compiled in this repository
(theorem named), `MainTheorem.capToModel`), stated as an explicit hypothesis in the unbundled form
of `VaughtConjecture.Language.Density`.  The finite-cut receiving it uses is the one the density
sentence provides, not (R1).

The other statements here are unconditional.  Continuity at limits is not part of the definition
and is not assumed: that the domain at a nonzero countable limit contains the intersection of the
earlier ones needs an actual model expansion at the limit.  A coherent family of model expansions
below a limit glues to one (`ModelExpansion.nonempty_of_coherent`, in
`VaughtConjecture.Realization.Limit`, which proves every clause of a model for the glued
expansion); the coherence of the expansions below the limit is to be derived from uniqueness of
expansions (semantic contract, item 9), not assumed.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage

namespace Expansion

/-! ### The expansion domains -/

/-- The **expansion domain** at `η`: the classes of models of the density sentence coded on `ℕ`
with a coded representative whose structure has a model expansion to the block stage `λ_η`. -/
def expansionDomain (η : Ordinal.{0}) : Set (Quotient (isoSetoid densitySentence.{0})) :=
  {q | ∃ c : ModelsOf densitySentence.{0}, Quotient.mk _ c = q ∧
    Nonempty (@ModelExpansion ℕ c.1.toStructure (blockStage η))}

/-- **Membership up to isomorphism**: a class is in the expansion domain at `η` exactly when the
structure of a given code of it has a model expansion to `λ_η`.  A model expansion of another code
of the class transports along an isomorphism of the two structures (`ModelExpansion.map`). -/
theorem mem_expansionDomain_iff {η : Ordinal.{0}} (c : ModelsOf densitySentence.{0}) :
    Quotient.mk _ c ∈ expansionDomain η ↔
      Nonempty (@ModelExpansion ℕ c.1.toStructure (blockStage η)) := by
  refine ⟨fun ⟨c', hc', ⟨e⟩⟩ ↦ ?_, fun h ↦ ⟨c, rfl, h⟩⟩
  obtain ⟨i⟩ := (isoSetoid_r_iff (c₁ := c') (c₂ := c)).mp (Quotient.exact hc')
  exact ⟨@ModelExpansion.map ℕ c'.1.toStructure _ ℕ c.1.toStructure e i⟩

/-- **The expansion domains decrease**: an expansion to `λ_η` reduces to an expansion to `λ_ξ`
for `ξ ≤ η`. -/
theorem expansionDomain_antitone : Antitone expansionDomain :=
  fun _ _ h _ ⟨c, hc, ⟨e⟩⟩ ↦ ⟨c, hc, ⟨@ModelExpansion.reduceBlock ℕ c.1.toStructure _ _ e h⟩⟩

/-- **The expansion domains are empty at and above `ω₁`**: a model on `ℕ` has a countable stage,
and `η ≤ λ_η`. -/
theorem expansionDomain_eq_empty {η : Ordinal.{0}} (h : ω₁ ≤ η) : expansionDomain η = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨c, _, ⟨e⟩⟩ ↦
    (@ModelExpansion.isEmpty_of_omega_one_le ℕ c.1.toStructure _ _
      (h.trans (le_blockStage η))).false e

/-! ### The domain at `0`, conditional on the cap-to-model theorem -/

/-- **Membership in the domain at `0`**: a class is in the expansion domain at `0` exactly when
the realization of the structure of a code of it is a model.  The structure of a code is a type
assignment (`realize_densitySentence_iff`), and a model expansion to `λ_0 = ω` is the realization
of its base structure (`ModelExpansion.nonempty_omega_iff`). -/
theorem mem_expansionDomain_zero_iff (c : ModelsOf densitySentence.{0}) :
    Quotient.mk _ c ∈ expansionDomain 0 ↔ (@toRealization ℕ c.1.toStructure).IsModel := by
  let := c.1.toStructure
  rw [mem_expansionDomain_iff, blockStage_zero]
  exact ModelExpansion.nonempty_omega_iff ((realize_densitySentence_iff ℕ).mp c.2).1

/-- **The domain at `0` is every class, conditional on the cap-to-model theorem** at `ω` on `ℕ`
(`hcap`, in the unbundled form of `VaughtConjecture.Language.Density`; Layer 3, 3.4, and checkpoint
4 of the roadmap, compiled in this repository (theorem named) as `MainTheorem.capToModel`; the
bundled `MainTheorem.CapToModel.{0}` supplies it as `fun R ↦ hcap.isModel R`, and follows from the
coatom extension property with apex at `ω`, `MainTheorem.CapToModel.of_hasApexCoatomExtensions`, in
`VaughtConjecture.MainTheorem.CapToModel`).  The structure of every code satisfies the density
sentence, so its realization has legal types, a nonempty carrier, exact consistency, covering, and
the finite-cut receiving property (`realize_densitySentence_iff`); the receiving used is the one the
density sentence itself provides, not (R1).  Nothing weaker than `hcap` on these realizations
suffices: by `mem_expansionDomain_zero_iff`, the conclusion is equivalent to the modelhood of the
realization of every code of a model of the density sentence. -/
theorem expansionDomain_zero
    (hcap : ∀ R : Realization.{0, 0} ω ℕ, Nonempty ℕ → R.HasLegalTypes → R.IsConsistent →
      R.IsCovering → R.HasFiniteCutReceiving → R.IsModel) :
    expansionDomain 0 = Set.univ :=
  Set.eq_univ_of_forall fun q ↦ Quotient.inductionOn q fun c ↦ by
    let := c.1.toStructure
    obtain ⟨-, hne, hcons, hcov, hr⟩ := (realize_densitySentence_iff ℕ).mp c.2
    exact (mem_expansionDomain_zero_iff c).mpr
      (hcap _ hne hasLegalTypes_toRealization hcons hcov hr)

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Expansion.Losses
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Classification
-- import VaughtConjecture.Continuation.Comparison
-- import VaughtConjecture.Continuation.RestrictedHollow
-- import VaughtConjecture.Counting.Domains
-- import VaughtConjecture.Expansion.Agreement
-- import VaughtConjecture.Expansion.Domains

/-!
# The successor losses of the expansion domains are countable

Roadmap, the reduction of the main theorem to expansion domains (condition 2, the countable
successor losses), Layer 4 (the countable cover of the terminal classes) and Layer 5 (map
successor losses into fixed-stage terminal classes and obtain countability); semantic contract,
item 8.

Throughout, `ξ : Ordinal.{0}`, `λ_ξ = blockStage ξ`, and the **loss** at `ξ` is
`expansionDomain ξ \ expansionDomain (ξ + 1)`: by `Expansion.mem_expansionDomain_iff`, the classes
whose codes have a model expansion to `λ_ξ` and none to `λ_{ξ+1}`.

**Losses are terminal** (`ModelExpansion.isTerminalAt_of_mem_loss`, unconditional).  Every model
expansion to `λ_ξ` of a code of a class in the loss is terminal at `ξ`: a model at `λ_{ξ+1}`
reducing to it would be a model expansion of the same code (`IsExpansionOf.isTerminalAt`, by
`Realization.reduce_reduce`).  No uniqueness of expansions is used; uniqueness is needed only for
the converse, that a terminal expansion places its class in the loss.

**Cover-hollowness at a block stage.**  The hollow comparison takes (R3) of the table of Layer 3
(`Realization.HollowReceiving`) for cover-hollowness at a block stage
(`Realization.IsCoverHollowAtBlock`, in `VaughtConjecture.Continuation.Hollow`).  At a block stage
it is cover-hollowness (`Realization.isCoverHollowAtBlock_iff`), and every successor-limit stage,
the only stages at which (R3) applies, is a block stage (`exists_blockStage_eq_of_isSuccLimit`).
So (R3) for this predicate is (R3) for cover-hollowness at the block stages, not a strengthening.

**At most one class per property** (`subsingleton_classes_of_property`).  Two model expansions to
`λ_ξ`, on countable carriers, sharing a terminal property have isomorphic base structures
(`ModelExpansion.nonempty_equiv_of_hasTerminalProperty`), by the comparisons of
`VaughtConjecture.Continuation.Comparison`: the rigid-core comparison (the top-free case is the
core on no points), the residual comparison under (R2), and the hollow comparison under (R3).  The
finite-extension receiving that the rigid-core comparison takes for each expansion is supplied by
(R1) (`FiniteCutReceiving.finiteExtensionReceiving`); no exact receiving for donors with top cells
is assumed, since rigidity of the core is what makes cutoff receiving exact.  Terminality is not
used here.  In the rigid-core case the comparison keeps the core
(`ModelExpansion.exists_equiv_comp_eq_of_isGloballyRigidCore`, on (R1) only): the isomorphism
carries the one core to the other.  The count uses only the unpointed comparison.

**Countability** (`expansionDomain_loss_countable`).  The loss at `ξ < ω₁` is covered by the
countably many sets of classes with a given terminal property (`countable_terminalProperty`): each
class in the loss has an expansion to `λ_ξ`, which is terminal, hence has some property under the
continuation criterion (`Realization.exists_hasTerminalProperty`).  Each set is a subsingleton,
so the loss is countable (`Counting.countable_of_subsingleton_cover`).  The properties need not be
disjoint, and no canonical property of a class is chosen.

The hypotheses, **each still to be proved**, and where they are used:

* (R1) of the table of Layer 3 (`FiniteCutReceiving`, open): the rigid-core comparison;
* output 3 of higher-stage reconstruction, Layer 4 (`ContinuationCriterion`, sufficiency only):
  the cover;
* (R2) of the table of Layer 3 (`Realization.ResidualReceiving`): the residual comparison;
* (R3) of the table of Layer 3 (`Realization.HollowReceiving`, for cover-hollowness at a block
  stage): the hollow comparison.

Nothing here uses the converse of output 3, next-block uniqueness, normalization, forcing donors,
global termination, disjointness of the properties, or characteristic arity.  The equivalence of
cover-hollowness with the original anchor definition of hollowness (semantic contract, item 8) is
still to be proved.

**The restricted form.**  The hollow property may be restricted to cover-hollow models without a
globally rigid core (`Realization.HasRestrictedTerminalProperty`, in
`VaughtConjecture.Continuation.RestrictedHollow`); the cover survives
(`Realization.exists_hasRestrictedTerminalProperty`), the models moved from the hollow property
going to a rigid-core property.  Then two model expansions sharing a restricted property have
isomorphic base structures under (R1), (R2), and (R3) for cover-hollowness without a globally
rigid core at a block stage (`Realization.IsCoverHollowWithoutRigidCoreAtBlock`)
(`ModelExpansion.nonempty_equiv_of_hasRestrictedTerminalProperty`), at most one class has a given
restricted property (`subsingleton_classes_of_restrictedProperty`), and the losses are countable
(`expansionDomain_loss_countable_of_restrictedTerminalClassification`), under these and the
continuation criterion.  (R3) for cover-hollowness at a block stage implies (R3) for the
restricted predicate (`Realization.HollowReceiving.withoutRigidCore`), so these hypotheses are
weaker than or equal to those of `expansionDomain_loss_countable`; that they are strictly weaker
is not shown.  The statements with the unrestricted hypothesis are kept.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage

/-- **Expansions of a class in a loss are terminal**: every model expansion to `λ_ξ` of a code
whose class lies in the loss at `ξ` is terminal at `ξ`.  Unconditional. -/
theorem ModelExpansion.isTerminalAt_of_mem_loss {ξ : Ordinal.{0}}
    {c : ModelsOf densitySentence.{0}}
    (hq : Quotient.mk _ c ∈ Expansion.expansionDomain ξ \ Expansion.expansionDomain (ξ + 1))
    (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)) : e.1.IsTerminalAt ξ :=
  let := c.1.toStructure
  e.2.isTerminalAt (not_nonempty_iff.mp ((Expansion.mem_expansionDomain_iff c).not.mp hq.2))

/-- **Two model expansions sharing a terminal property have isomorphic base structures**, for
countable carriers at `λ_ξ` with `ξ < ω₁`, conditional on (R1) (`hrec`), (R2) (`hres`) and (R3)
(`hhol`) of the table of Layer 3, each still to be proved.  (R1) is used for the rigid-core
property, (R2) for the residual property, and (R3) for the hollow property. -/
theorem ModelExpansion.nonempty_equiv_of_hasTerminalProperty {M N : Type w}
    [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] [Countable M] [Countable N]
    (hrec : Expansion.FiniteCutReceiving.{w}) (hres : Realization.ResidualReceiving.{0, w})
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
  · exact Realization.nonempty_equiv_of_residual hres hα e.2 e'.2 h.1 h'.1 h.2 h'.2
  · exact Realization.nonempty_equiv_of_hollow hhol hα e.2 e'.2 ⟨ξ, rfl, h.1⟩ ⟨ξ, rfl, h'.1⟩ h.2
      h'.2

/-- **The rigid-core comparison of model expansions keeps the core**: two model expansions to
`λ_ξ`, `ξ < ω₁`, of countable base structures, with globally rigid cores `x₀` and `y₀` covering
one stage type `p`, have an isomorphism of their base structures carrying `x₀` to `y₀`,
conditional on (R1) of the table of Layer 3 (`hrec`), still to be proved. -/
theorem ModelExpansion.exists_equiv_comp_eq_of_isGloballyRigidCore {M N : Type w}
    [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] [Countable M] [Countable N]
    (hrec : Expansion.FiniteCutReceiving.{w}) {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {k : ℕ}
    {p : StageType.{0} (blockStage ξ) k} (e : ModelExpansion M (blockStage ξ))
    (e' : ModelExpansion N (blockStage ξ)) {x₀ : Fin k → M} {y₀ : Fin k → N}
    (hx : e.1.Covers p x₀) (hy : e'.1.Covers p y₀) (hcx : e.1.IsGloballyRigidCore x₀)
    (hcy : e'.1.IsGloballyRigidCore y₀) : ∃ i : M ≃[baseLanguage.{0}] N, ⇑i ∘ x₀ = y₀ := by
  have hα := isSuccLimit_blockStage ξ
  have hr {K : Type w} (R : Realization.{0, w} (blockStage ξ) K) :=
    hrec.finiteExtensionReceiving.receive hα (blockStage_lt_omega_one hξ) R
  exact Realization.exists_equiv_comp_eq_of_isGloballyRigidCore hα e.2 e'.2 (hr _ e.2.isModel)
    (hr _ e'.2.isModel) hx hy hcx hcy

namespace Expansion

open Realization

/-- **At most one class per terminal property**: for `ξ < ω₁`, the classes with a code having a
model expansion to `λ_ξ` with the terminal property `P` form a subsingleton, conditional on (R1)
(`hrec`), (R2) (`hres`) and (R3) (`hhol`) of the table of Layer 3, each still to be proved. -/
theorem subsingleton_classes_of_property (hrec : FiniteCutReceiving.{0})
    (hres : ResidualReceiving.{0, 0}) (hhol : HollowReceiving.{0, 0} IsCoverHollowAtBlock)
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) (P : TerminalProperty ξ) :
    {q : Quotient (isoSetoid densitySentence.{0}) | ∃ (c : ModelsOf densitySentence.{0})
      (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)),
        Quotient.mk _ c = q ∧ e.1.HasTerminalProperty P}.Subsingleton := by
  rintro _ ⟨c, e, rfl, h⟩ _ ⟨c', e', rfl, h'⟩
  obtain ⟨i⟩ := @ModelExpansion.nonempty_equiv_of_hasTerminalProperty ℕ ℕ c.1.toStructure
    c'.1.toStructure _ _ hrec hres hhol ξ hξ P e e' h h'
  exact Quotient.sound (isoSetoid_r_iff.mpr ⟨i⟩)

/-- **The successor losses of the expansion domains are countable**, conditional on the following
hypotheses, each still to be proved: (R1) of the table of Layer 3 (`hrec`), output 3 of
higher-stage reconstruction (`hcont`, the continuation criterion; Layer 4), (R2) (`hres`) and (R3)
(`hhol`) of the table of Layer 3.  The
loss at `ξ` is covered by the countably many subsingletons of classes with a given terminal
property, since every expansion of a class in the loss is terminal. -/
theorem expansionDomain_loss_countable (hrec : FiniteCutReceiving.{0})
    (hcont : ContinuationCriterion.{0}) (hres : ResidualReceiving.{0, 0})
    (hhol : HollowReceiving.{0, 0} IsCoverHollowAtBlock) :
    ∀ ξ < ω₁, (expansionDomain ξ \ expansionDomain (ξ + 1)).Countable := by
  intro ξ hξ
  have := countable_terminalProperty hξ
  refine Counting.countable_of_subsingleton_cover _
    (subsingleton_classes_of_property hrec hres hhol hξ) fun q hq ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  let := c.1.toStructure
  obtain ⟨e⟩ := (mem_expansionDomain_iff c).mp hq.1
  obtain ⟨P, hP⟩ :=
    e.1.exists_hasTerminalProperty hcont hξ e.2.isModel (e.isTerminalAt_of_mem_loss hq)
  exact Set.mem_iUnion.mpr ⟨P, c, e, rfl, hP⟩

end Expansion

/-! ### The restricted form -/

/-- **Two model expansions sharing a restricted terminal property have isomorphic base
structures**, for countable carriers at `λ_ξ` with `ξ < ω₁`, conditional on (R1) (`hrec`), (R2)
(`hres`) and (R3) for cover-hollowness without a globally rigid core at a block stage (`hhol`),
each still to be proved.  (R1) is used for the rigid-core property, (R2) for the residual
property, and (R3) for the restricted hollow property. -/
theorem ModelExpansion.nonempty_equiv_of_hasRestrictedTerminalProperty {M N : Type w}
    [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N] [Countable M] [Countable N]
    (hrec : Expansion.FiniteCutReceiving.{w}) (hres : Realization.ResidualReceiving.{0, w})
    (hhol : Realization.HollowReceiving.{0, w} Realization.IsCoverHollowWithoutRigidCoreAtBlock)
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁)
    {P : TerminalProperty ξ} (e : ModelExpansion M (blockStage ξ))
    (e' : ModelExpansion N (blockStage ξ)) (h : e.1.HasRestrictedTerminalProperty P)
    (h' : e'.1.HasRestrictedTerminalProperty P) : Nonempty (M ≃[baseLanguage.{0}] N) := by
  have hα := isSuccLimit_blockStage ξ
  have hr {K : Type w} (R : Realization.{0, w} (blockStage ξ) K) :=
    hrec.finiteExtensionReceiving.receive hα (blockStage_lt_omega_one hξ) R
  rcases P with ⟨_, p⟩ | K | ⟨⟩
  · obtain ⟨x, hx, hcx⟩ := h
    obtain ⟨y, hy, hcy⟩ := h'
    exact Realization.nonempty_equiv_of_isGloballyRigidCore hα e.2 e'.2 (hr _ e.2.isModel)
      (hr _ e'.2.isModel) hx hy hcx hcy
  · exact Realization.nonempty_equiv_of_residual hres hα e.2 e'.2 h.1 h'.1 h.2 h'.2
  · exact Realization.nonempty_equiv_of_hollow hhol hα e.2 e'.2
      (Realization.isCoverHollowWithoutRigidCoreAtBlock_iff.mpr h.1)
      (Realization.isCoverHollowWithoutRigidCoreAtBlock_iff.mpr h'.1) h.2 h'.2

namespace Expansion

open Realization

/-- **At most one class per restricted terminal property**: for `ξ < ω₁`, the classes with a code
having a model expansion to `λ_ξ` with the restricted terminal property `P` form a subsingleton,
conditional on (R1) (`hrec`), (R2) (`hres`) and (R3) for cover-hollowness without a globally rigid
core at a block stage (`hhol`), each still to be proved. -/
theorem subsingleton_classes_of_restrictedProperty (hrec : FiniteCutReceiving.{0})
    (hres : ResidualReceiving.{0, 0})
    (hhol : HollowReceiving.{0, 0} IsCoverHollowWithoutRigidCoreAtBlock)
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) (P : TerminalProperty ξ) :
    {q : Quotient (isoSetoid densitySentence.{0}) | ∃ (c : ModelsOf densitySentence.{0})
      (e : @ModelExpansion ℕ c.1.toStructure (blockStage ξ)),
        Quotient.mk _ c = q ∧ e.1.HasRestrictedTerminalProperty P}.Subsingleton := by
  rintro _ ⟨c, e, rfl, h⟩ _ ⟨c', e', rfl, h'⟩
  obtain ⟨i⟩ := @ModelExpansion.nonempty_equiv_of_hasRestrictedTerminalProperty ℕ ℕ
    c.1.toStructure c'.1.toStructure _ _ hrec hres hhol ξ hξ P e e' h h'
  exact Quotient.sound (isoSetoid_r_iff.mpr ⟨i⟩)

/-- **The successor losses of the expansion domains are countable, with the restricted hollow
property**, conditional on the following hypotheses, each still to be proved: (R1) of the table
of Layer 3 (`hrec`), output 3 of higher-stage reconstruction (`hcont`, the continuation criterion;
Layer 4), (R2) (`hres`), and (R3) for cover-hollowness without a globally rigid core at a block
stage (`hhol`).  The loss at `ξ` is covered by the countably many subsingletons of classes with a
given restricted terminal property (`Realization.exists_hasRestrictedTerminalProperty`).  (R3) for
cover-hollowness at a block stage gives `hhol` (`HollowReceiving.withoutRigidCore`). -/
theorem expansionDomain_loss_countable_of_restrictedTerminalClassification
    (hrec : FiniteCutReceiving.{0}) (hcont : ContinuationCriterion.{0})
    (hres : ResidualReceiving.{0, 0})
    (hhol : HollowReceiving.{0, 0} IsCoverHollowWithoutRigidCoreAtBlock) :
    ∀ ξ < ω₁, (expansionDomain ξ \ expansionDomain (ξ + 1)).Countable := by
  intro ξ hξ
  have := countable_terminalProperty hξ
  refine Counting.countable_of_subsingleton_cover _
    (subsingleton_classes_of_restrictedProperty hrec hres hhol hξ) fun q hq ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q
  let := c.1.toStructure
  obtain ⟨e⟩ := (mem_expansionDomain_iff c).mp hq.1
  obtain ⟨P, hP⟩ :=
    e.1.exists_hasRestrictedTerminalProperty hcont hξ e.2.isModel (e.isTerminalAt_of_mem_loss hq)
  exact Set.mem_iUnion.mpr ⟨P, c, e, rfl, hP⟩

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Expansion.ReceivingAgreement
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Expansion.Agreement

/-!
# Condition 3 for receiving model expansions

Roadmap, the reduction of the main theorem to expansion domains ("Condition 3 from
back-and-forth") and Layer 5 (the one-block transfer), for the auxiliary class `𝒞_α` of receiving
models; semantic contract, items 6, 9 and 12.

The expansion-match data of `VaughtConjecture.Expansion.Agreement` (`Expansion.expansionMatchData`)
take every model expansion as an expansion at each level, and their forth and back laws use
finite-extension receiving of the expansions at the level above, from (R1).  Here the expansions
at each level are the model expansions **with the finite-cut receiving property**
(`Expansion.receivingMatchData`), so receiving is a clause of the expansions and (R1) is not used.

**Where a new statement is needed.**  The forth law of `Expansion.Agreement`
(`Expansion.exists_extend_covers`) concludes the existence of some expansions `e'` and `f'` at
`λ_α` with the extended covers; its proof takes the reductions of the given expansions, but the
statement does not say so.  In the receiving data the expansions at `λ_α` must again receive,
which holds for the reductions (`Realization.HasFiniteCutReceiving.reduce`) and is not known for
arbitrary model expansions.  So the forth law is restated with the reductions named
(`Expansion.exists_extend_covers_reduceBlock`); its proof is that of `exists_extend_covers`.

**Consequences.**  The receiving data form `ExpansionMatchData baseLanguage.{0} M N η` for every
`η < ω₁` with no hypothesis, so two base structures with receiving model expansions to `λ_η` have
back-and-forth equivalent empty tuples at `η` (`Expansion.bfEquiv_of_receivingModelExpansions`)
and satisfy the same sentences of quantifier rank at most `η`
(`Expansion.realize_iff_of_receivingModelExpansions`); covers of a common chart in receiving
model expansions give back-and-forth equivalent selected tuples
(`ModelExpansion.bfEquiv_comp_of_covers_of_hasFiniteCutReceiving`).

**Status.**  Proved, with no receiving hypothesis on models in general; finite-cut receiving is
asked only of the two given expansions.  Existence of receiving model expansions is not treated.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage Comparison

namespace Expansion

variable {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]

/-- **Forth with the reductions named**, conditional on finite-extension receiving in the
expansion of `N`: two covers `c` and `d` of one chart at `λ_{α+1}` and a point `x` of `M` give
covers `c'` and `d'` of one chart at `λ_α` in the **reductions** of the two expansions, extending
`c` and `d` along a common map, with `x` among the coordinates of `c'`.  The proof is that of
`exists_extend_covers`, whose statement leaves the expansions at `λ_α` unnamed. -/
theorem exists_extend_covers_reduceBlock {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    (hf : f.1.HasFiniteExtensionReceiving)
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) (x : M) :
    ∃ (k' : ℕ) (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      (e.reduceBlock (Order.le_succ α)).1.Covers t' c' ∧
        (f.reduceBlock (Order.le_succ α)).1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧
          c' i = x := by
  by_cases hx : x ∈ Set.range c
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨k, _, c, d, id, i, hc.reduce _, hd.reduce _, rfl, rfl, rfl⟩
  have hR := e.2.isModel
  -- the cover `c` followed by the new point `x`
  have hinj : Function.Injective (Fin.snoc c x : Fin (k + 1) → M) :=
    Fin.snoc_injective_of_injective hc.injective hx
  obtain ⟨k₂, u, hu, hsome⟩ :=
    hR.isCovering.exists_castAdd hR.isConsistent ⟨Fin.snoc c x, hinj⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hsome
  have hu' (i : Fin (k + 1)) : u (Fin.castAdd k₂ i) = (Fin.snoc c x : Fin (k + 1) → M) i :=
    DFunLike.congr_fun hu i
  -- the face of the coordinates of `c`
  let g : Fin k ↪ Fin (k + 1 + k₂) := Fin.castSuccEmb.trans (Fin.castAddEmb k₂)
  have hgu : ⇑u ∘ ⇑g = c := funext fun i ↦ by simpa [g] using hu' i.castSucc
  have hgD : StageType.restrictFace g D = some t := by
    rw [← hR.isConsistent u D g hD, ← hc.eval_eq]
    congr 1
    ext i
    exact congrFun hgu i
  obtain ⟨u', hgu', q, hq, hq'⟩ := hf ⟨d, hd.injective⟩ t hd.eval_eq D g (hR.isLegal u D hD) hgD
    _ (isPermittedCutoff_blockStage α)
  refine ⟨k + 1 + k₂, D.reduce (isSuccPrelimit_blockStage α), u, u', g,
    Fin.castAdd k₂ (Fin.last k), (Realization.covers_of_eval u hD).reduce _, ?_, hgu,
    funext fun i ↦ ?_, ?_⟩
  · rw [← StageType.reduce_eq_of_mem_receivingFamily _ hq]
    exact (Realization.covers_of_eval u' hq').reduce _
  · exact DFunLike.congr_fun hgu' i
  · simpa using hu' (Fin.last k)

/-- **Back with the reductions named**: `exists_extend_covers_reduceBlock` with the roles of `M`
and `N` exchanged, for a point `y` of `N`, conditional on finite-extension receiving in the
expansion of `M`. -/
theorem exists_extend_covers_back_reduceBlock {α : Ordinal.{0}} {k : ℕ}
    {e : ModelExpansion M (blockStage (α + 1))} {f : ModelExpansion N (blockStage (α + 1))}
    (he : e.1.HasFiniteExtensionReceiving)
    {t : StageType.{0} (blockStage (α + 1)) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) (y : N) :
    ∃ (k' : ℕ) (t' : StageType.{0} (blockStage α) k') (c' : Fin k' → M) (d' : Fin k' → N)
      (j : Fin k → Fin k') (i : Fin k'),
      (e.reduceBlock (Order.le_succ α)).1.Covers t' c' ∧
        (f.reduceBlock (Order.le_succ α)).1.Covers t' d' ∧ c' ∘ j = c ∧ d' ∘ j = d ∧
          d' i = y := by
  obtain ⟨k', t', d', c', j, i, hd', hc', hj, hj', hi⟩ :=
    exists_extend_covers_reduceBlock he hd hc y
  exact ⟨k', t', c', d', j, i, hc', hd', hj', hj, hi⟩

/-- The reduction of a model expansion with finite-cut receiving between block stages has
finite-cut receiving (`Realization.HasFiniteCutReceiving.reduce`). -/
theorem _root_.VaughtConjecture.ModelExpansion.hasFiniteCutReceiving_reduceBlock
    {ξ β : Ordinal.{0}} {e : ModelExpansion M (blockStage ξ)} (he : e.1.HasFiniteCutReceiving)
    (h : β ≤ ξ) : (e.reduceBlock h).1.HasFiniteCutReceiving := by
  rw [ModelExpansion.reduceBlock_val]
  exact he.reduce (isSuccPrelimit_blockStage ξ) _ (blockStage_mono h)

/-- A model expansion with finite-cut receiving to a block stage has finite-extension receiving
(`Realization.HasFiniteCutReceiving.hasFiniteExtensionReceiving`). -/
theorem _root_.VaughtConjecture.ModelExpansion.hasFiniteExtensionReceiving_of_hasFiniteCutReceiving
    {ξ : Ordinal.{0}} {e : ModelExpansion M (blockStage ξ)} (he : e.1.HasFiniteCutReceiving) :
    e.1.HasFiniteExtensionReceiving :=
  he.hasFiniteExtensionReceiving e.2.isModel.isConsistent (isSuccPrelimit_blockStage ξ)

variable (M N) in
/-- **The receiving expansion-match data** of two base structures at a height `η < ω₁`: at level
`α`, the model expansions to `λ_α` with the finite-cut receiving property, the stage types at
`λ_α` as charts, and covers as actual occurrences.  Lowering and the forth and back laws take the
reductions of the given expansions, which receive again; no hypothesis is used. -/
def receivingMatchData {η : Ordinal.{0}} (_hη : η < ω₁) :
    ExpansionMatchData baseLanguage.{0} M N η where
  ExpansionM α := {e : ModelExpansion M (blockStage α) // e.1.HasFiniteCutReceiving}
  ExpansionN α := {f : ModelExpansion N (blockStage α) // f.1.HasFiniteCutReceiving}
  Chart α k := StageType.{0} (blockStage α) k
  coversM e t c := e.1.1.Covers t c
  coversN f t d := f.1.1.Covers t d
  atomic := fun {_ e f _ _ _} hc hd ↦ Realization.Covers.sameAtomicType e.1.2 f.1.2 hc hd
  lower hβα _ _ e f _ _ _ hc hd :=
    ⟨⟨e.1.reduceBlock hβα, ModelExpansion.hasFiniteCutReceiving_reduceBlock e.2 hβα⟩,
      ⟨f.1.reduceBlock hβα, ModelExpansion.hasFiniteCutReceiving_reduceBlock f.2 hβα⟩,
      _, hc.reduce _, hd.reduce _⟩
  forth _ _ e f _ _ _ hc hd x :=
    have ⟨k', t', c', d', j, i, hc', hd', hj, hj', hi⟩ := exists_extend_covers_reduceBlock
      (ModelExpansion.hasFiniteExtensionReceiving_of_hasFiniteCutReceiving f.2) hc hd x
    ⟨⟨_, ModelExpansion.hasFiniteCutReceiving_reduceBlock e.2 (Order.le_succ _)⟩,
      ⟨_, ModelExpansion.hasFiniteCutReceiving_reduceBlock f.2 (Order.le_succ _)⟩,
      k', t', c', d', j, i, hc', hd', hj, hj', hi⟩
  back _ _ e f _ _ _ hc hd y :=
    have ⟨k', t', c', d', j, i, hc', hd', hj, hj', hi⟩ := exists_extend_covers_back_reduceBlock
      (ModelExpansion.hasFiniteExtensionReceiving_of_hasFiniteCutReceiving e.2) hc hd y
    ⟨⟨_, ModelExpansion.hasFiniteCutReceiving_reduceBlock e.2 (Order.le_succ _)⟩,
      ⟨_, ModelExpansion.hasFiniteCutReceiving_reduceBlock f.2 (Order.le_succ _)⟩,
      k', t', c', d', j, i, hc', hd', hj, hj', hi⟩

/-- **Condition 3 in back-and-forth form, for receiving model expansions**: two base structures
with model expansions to `λ_η`, `η < ω₁`, having the finite-cut receiving property, have
back-and-forth equivalent empty tuples at `η` in the base language.  (R1) is not used. -/
theorem bfEquiv_of_receivingModelExpansions {η : Ordinal.{0}} (hη : η < ω₁)
    (hM : ∃ e : ModelExpansion M (blockStage η), e.1.HasFiniteCutReceiving)
    (hN : ∃ f : ModelExpansion N (blockStage η), f.1.HasFiniteCutReceiving) :
    BFEquiv (L := baseLanguage.{0}) (M := M) (N := N) η 0 ![] ![] :=
  have ⟨e, he⟩ := hM
  have ⟨f, hf⟩ := hN
  (receivingMatchData M N hη).bfEquiv_of_expansionMatch
    ⟨⟨⟨e, he⟩, e.exists_covers_zero⟩, ⟨⟨f, hf⟩, f.exists_covers_zero⟩⟩
    fun _ _ ↦ StageType.eq_of_zero _ _

/-- **Sentence agreement for receiving model expansions**: two base structures with model
expansions to `λ_η`, `η < ω₁`, having the finite-cut receiving property, satisfy the same
sentences of quantifier rank at most `η`.  (R1) is not used. -/
theorem realize_iff_of_receivingModelExpansions {η : Ordinal.{0}} (hη : η < ω₁)
    (hM : ∃ e : ModelExpansion M (blockStage η), e.1.HasFiniteCutReceiving)
    (hN : ∃ f : ModelExpansion N (blockStage η), f.1.HasFiniteCutReceiving)
    (θ : baseLanguage.{0}.Sentenceω) (hθ : θ.qrank ≤ η) : θ.Realize M ↔ θ.Realize N :=
  (realize_openBounds θ Fin.elim0).symm.trans <|
    (BFEquiv_implies_agreeQR η Fin.elim0 Fin.elim0
      (bfEquiv_of_receivingModelExpansions hη hM hN) θ.openBounds
      ((qrank_openBounds θ).le.trans hθ)).trans (realize_openBounds θ Fin.elim0)

end Expansion

namespace ModelExpansion

open Expansion

variable {M N : Type w} [baseLanguage.{0}.Structure M] [baseLanguage.{0}.Structure N]

/-- **Comparison from a common chart, for receiving model expansions**: if model expansions `e`
of `M` and `f` of `N` to `λ_η`, `η < ω₁`, with the finite-cut receiving property, have covers `c`
and `d` of one stage type at `λ_η`, then for every selector `s` the selected tuples `c ∘ s` and
`d ∘ s` are back-and-forth equivalent at `η` in the base language.  (R1) is not used. -/
theorem bfEquiv_comp_of_covers_of_hasFiniteCutReceiving {η : Ordinal.{0}} (hη : η < ω₁)
    (e : ModelExpansion M (blockStage η)) (f : ModelExpansion N (blockStage η))
    (he : e.1.HasFiniteCutReceiving) (hf : f.1.HasFiniteCutReceiving)
    {k : ℕ} {t : StageType.{0} (blockStage η) k} {c : Fin k → M} {d : Fin k → N}
    (hc : e.1.Covers t c) (hd : f.1.Covers t d) {n : ℕ} (s : Fin n → Fin k) :
    BFEquiv (L := baseLanguage.{0}) η n (c ∘ s) (d ∘ s) :=
  (receivingMatchData M N hη).bfEquiv_of_match
    ⟨le_rfl, ⟨e, he⟩, ⟨f, hf⟩, k, t, c, d, hc, hd, s, rfl, rfl⟩

end ModelExpansion

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Candidate
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Hollow
-- import VaughtConjecture.Label.Transform
-- import VaughtConjecture.Realization.BlockStages
-- import VaughtConjecture.Realization.Hull
-- import VaughtConjecture.Realization.Model
-- import VaughtConjecture.Stage.Threshold

/-!
# The stable candidate at the next block

Roadmap, Layer 4, output 1 of higher-stage reconstruction (the structural candidate: lawfulness,
exact partial evaluation and literal reduct, before modelhood); semantic contract, item 7.

Throughout, `R` is a realization at the block stage `λ_ξ = blockStage ξ` on a carrier `M`, and
`λ_{ξ+1} = blockStage (ξ + 1)` is the next block stage (`= λ_ξ + ω`, by `blockStage_add_one`).
Stable offsets and stable labels (`Realization.stableOffset`, `Realization.stableLabel`, in
`VaughtConjecture.Continuation.Normalization`) are those of `R` itself, read at `λ_{ξ+1}`.

**The stable section and the stable candidate.**  At a typed tuple `u` of type `t`, the **stable
section** (`Realization.stableSection`) keeps every label of `t` below `λ_ξ` and puts the stable
label at every cell labelled the formal top.  `R` is **stably lawful**
(`Realization.IsStablyLawful`) when the stable section is a lawful section of the rows of `t` at
every typed tuple.  Given that, the **stable type** (`Realization.stableType`) is the stage type at
`λ_{ξ+1}` on the scheme of `t` with the stable section as labels, and the **stable candidate**
(`Realization.stableCandidate`) is the realization at `λ_{ξ+1}` that evaluates a tuple to its
stable type when `R` types it and is undefined otherwise
(`Realization.stableCandidate_eval_isSome_iff`).  Lawfulness is an argument of the definition,
because a stage type carries the lawfulness of its labels.

**Structural properties** (no model is used):

* **reduction** (`Realization.stableCandidate_reduce`), unconditional: the reduction of the
  candidate to `λ_ξ` is `R`, since a stable label is at least `λ_ξ`;
* **legality** and **covering** (`Realization.hasLegalTypes_stableCandidate`,
  `Realization.isCovering_stableCandidate`): those of `R`, since the candidate has the schemes of
  `R` and the same typed tuples;
* **exact consistency** (`Realization.isConsistent_stableCandidate`) from the exact consistency
  **and the covering** of `R`.  Undefined faces agree because the schemes agree; the labels need the
  face compatibility of stable offsets (`Realization.stableOffset_comap`), in which covering
  places a rooted cover of a face and the tuple itself in one occurrence
  (`Realization.exists_occurrence_forcesThreshold`).

**Lawfulness, law by law.**  Fix a typed tuple `u` of type `t`.

* **Order** (`Realization.orderly_stableSection`), unconditional: the trivial rooted cover forces
  the grade of a cell labelled the formal top, so its stable label is `λ_ξ + i` with `i` at least
  the grade, or the formal top (`Realization.stableSection_eq_top_or_exists`).
* **Locality** (`Realization.locality_stableSection`), from exact consistency and covering.  Let
  `k` be the arity of `u`, choose `N > k` above every finite stable offset at `u`, and take, by
  covering, one occurrence `z` containing `u` that attains every finite stable offset and forces
  `N` at the cells with stable label `⊤`.  For each cell `d` labelled the formal top, a lift of the
  type of `z` to `λ_ξ + ω` has, at `d`, exactly the label of the provisional offset there
  (`StageType.exists_lift_label_eq_ofOffset`); its face along the coordinates of `u` is a lawful
  section of the rows of `t`.  The stable section is the **collapse** above `λ_ξ + N`
  (`Label.collapse`) of the pointwise minimum of these finitely many lawful sections
  (`Realization.exists_isLawful_collapse_inf'`); locality follows from `Label.TransformsTo.inf`
  and `Label.TransformsTo.collapse`.
* **Availability** holds whenever the stable section at the first cell is a label of `t` below
  `λ_ξ`.  At a first cell `s₀` labelled the formal top, availability for the pair `(s₀, t₀)` is
  exactly the transfer of every threshold forced at `s₀` over a realized rooted cover to some
  cell labelled the formal top at the graded index of `t₀`, over a realized rooted cover
  (`Realization.availability_stableSection_iff`, with no hypothesis on `R`).  When that graded
  index carries at most one cell labelled the formal top, every lift carries there a label at
  least the one at `s₀` (`Realization.availability_stableSection_of_injOn`, unconditional).  Two or
  more cells labelled the formal top at one graded index are **twins**; there the pointwise
  minimum of two lawful lifts need not satisfy availability (the stage-type example of
  `VaughtConjecture.Stage.ThresholdExamples`, on an incomplete scheme).  **Availability at twins
  is proved from legal types** (`Realization.availability_stableSection_of_hasLegalTypes`): a legal
  rooted cover `(q, f)` forcing `N` at `s₀` forces `N`, over the same cover, at a cell labelled the
  formal top at the graded index of `t₀` (`StageType.exists_forcesThreshold_twin_face`, in
  `VaughtConjecture.Stage.Threshold`).  The capped lift of `q` at `λ_ξ + K`, for `K` the largest
  grade of a cell of `q` labelled the formal top, gives `N ≤ K`; completeness and availability of
  `q` give a cell `D` of full scope and grade `K` labelled the formal top; availability of the row
  of `D`, which is lawful below `D` by consistency of the rows, names a cell `w` at the graded
  index of `t₀` with the row of `D` at least as large at `w` as at `s₀`; and locality of every
  lift at `D` gives the label of `w` at least the minimum of those of `s₀` and `D`, both at least
  `λ_ξ + N`.

Hence every exactly consistent covering realization with legal types is stably lawful
(`Realization.isStablyLawful_of_hasLegalTypes`), in particular every model
(`Realization.IsModel.isStablyLawful`).  A realization is also stably lawful under exact
consistency and covering, without legal types, when no type has twins
(`Realization.isStablyLawful_of_injOn_gradedIndex`), and with no hypothesis at all when it is
cover-hollow (`Realization.isStablyLawful_of_isCoverHollow`).  Unbounded top-grade growth and
non-hollowness are not used for lawfulness; they concern receiving of the candidate, below.

**Two hypotheses on single types are refuted** (negative special cases).  Two finite statements
about stage types that would give availability at twins through every lift are false; they are
defined, and refuted, only in `VaughtConjecture.Continuation.CandidateCounterexamples`.

* **Synchronizing cofaces** would transfer forcing from a cell `a` to a cell `b` at a graded index
  with twins: for a legal stage type `q` and cells `a`, `b` labelled the formal top with the scope
  of `a` in that of `b` and equal grades, a scheme `S` on one more point carrying a legal coface of
  `q` such that every lawful section of the rows of `S` is at least as large at `b` as at `a`, to
  be realized over an occurrence by generalized saturation.  This is false at every block stage
  (`Continuation.CandidateCounterexamples.not_synchronizingCofaces_blockStage`); its form without
  the requirement that `a` and `b` be labelled the formal top and its form restricted to lifts of
  members of the coface family are false at `ω` (same file; the first is proved in universe `0`).
  The reason is bountifulness: the scheme of a legal coface extends every lawful section of the
  rows of `q`, so no coface orders two cells of `q` that some lift of `q` orders the other way.
  The special case is two cells labelled the formal top at one graded index of `onePointScheme 2`,
  with the lift `(ω + 1, ω + 2)`.
* **Twin ordering** (`Continuation.CandidateCounterexamples.TwinOrdering`) would give availability
  directly: for a legal stage type `q` and cells `s₀`, `t₀` labelled the formal top with the scope
  of `s₀` strictly inside that of `t₀` and equal grades, one cell labelled the formal top at the
  graded index of `t₀` that is at least as large as `s₀` in every lift of `q`.  It is false at
  every stage that is zero or a limit, in particular at every block stage
  (`Continuation.CandidateCounterexamples.not_twinOrdering_blockStage`).  The special case is a
  legal scheme on two points with five cells: `s₀` of scope `{0}` and grade `1`, a cell of scope
  `{1}` and grade `1`, two twins of full scope and grade `1`, and a cell of full scope and grade
  `2`.  On its type every lift sets `s₀` to the larger twin, and both orders of the twins occur.

So no hypothesis that orders a twin above `s₀` in all lifts of a single type can hold.  The
transfer that does hold happens inside the forcing cover: it carries a level forced at `s₀` over a
legal cover to a twin over the same cover, and per-lift statements ignore the forced level.  On
the five-cell type the forced level at `s₀` is its grade `1`: it is at least the grade by the order
law, and at most `1` because every cell labelled the formal top has grade `1`, so the capped lift
with `K = 1` is a lift of the type (`StageType.capLift_reduce`).  Every twin also has level `1` by
the order law, while lifts still order the twins both ways above level `1`.

**The cases.**

* **Cover-hollow** `R`: every stable label at a cell labelled the formal top is `⊤`, the stable
  section is the label section, and the candidate is `R` read at `λ_{ξ+1}`
  (`Realization.stableCandidate_eval_of_isCoverHollow`).  It has no label in `[λ_ξ, λ_ξ + ω)`, so
  it is not a model (`Realization.not_isModel_stableCandidate_of_isCoverHollow`): uniformity at
  `γ = λ_ξ` fails.
* **Bounded stable labels**: if every stable label is at most `λ_ξ + K`, the candidate is not a
  model (`Realization.not_isModel_stableCandidate_of_stableLabel_le`): high-arity dominance at
  `γ = λ_ξ + K` fails.  Bounded top-grade growth is expected to give such a bound; that bound is
  not proved here.
* **A model expansion**: if `R` is the reduction of an exactly consistent realization at `λ_{ξ+1}`
  with legal types and finite-extension receiving, given forcing donors at `ξ`, the stable section
  is the label section of that realization (normalization, `Realization.label_eq_stableLabel`), so
  `R` is stably lawful (`Realization.isStablyLawful_of_reduce_eq`).  Finite-extension receiving
  follows from (R1) of the table of Layer 3, and forcing donors are compiled in this repository
  (theorem named) at every block index (`forcingDonors_blockStage`).

**Relation to the roadmap.**  The roadmap builds the structural candidate "from consistency and
covering" (Layer 4, output 1).  Here the order law, locality, exact partial evaluation, the
reduction, legality, covering and exact consistency need no more; availability needs, in
addition, legal types (or the absence of twins).  The splice of two witnesses (roadmap, Layer
3; compiled in a general form, `Label.TransformsTo.splice_bandMap`) is not used: locality comes
from pointwise minima and collapse.

**What is not claimed.**  The candidate is not claimed to be a model, and output 3 is not proved.
Its modelhood is to follow from the cap-to-model theorem at `λ_{ξ+1}`
(`Realization.isModel_of_hasFiniteCutReceiving`), and needs: finite-cut receiving of the
candidate over positive roots, which is (R4) of the table of Layer 3 (stable capped receiving,
for a model with non-hollow unbounded top-grade growth; still to be proved); the empty root,
through the coatom extension at `λ_{ξ+1}` over the empty face; and the plain and apex coatom
extension properties at `λ_{ξ+1}` (`StageType.HasCoatomExtensions` and
`StageType.HasApexCoatomExtensions` at `blockStage (ξ + 1)`) for the uniformity and dominance
instances.  None of these is stated here.  The argument `hlaw` of the definition, the stable
lawfulness of `R`, is supplied for every model by `Realization.IsModel.isStablyLawful`.  No (R1),
forcing donors, normalization or uniqueness of expansions is used except in the last case above.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Finset Ordinal StageType

/-! ### Auxiliary facts -/

/-- `β + n < β + N` as labels for `n < N`. -/
private theorem coe_add_lt_coe_add (β : Ordinal.{u}) {n N : ℕ} (h : n < N) :
    ((β + n : Ordinal.{u}) : Label.{u}) < ((β + N : Ordinal.{u}) : Label.{u}) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (add_lt_add_right (Nat.cast_lt.mpr h) β))

/-- A lift of a stage type `t` to a larger stage gives a lawful section of the rows of `t`, with
the labels of the lift at the same positions, each reducing to the label of `t`. -/
private theorem exists_isLawful_of_reduce_eq {β γ : Ordinal.{u}} {hβ : Order.IsSuccPrelimit β}
    {k : ℕ} {t : StageType.{u} β k} {P : StageType.{u} γ k} (hP : P.reduce hβ = t) :
    ∃ ℓ : Fin t.card → Label.{u}, t.rows.IsLawful ℓ ∧ t.card = P.card ∧
      (∀ (i : Fin t.card) (j : Fin P.card), (i : ℕ) = j → ℓ i = P.label j) ∧
      ∀ i, Label.reduce β (ℓ i) = t.label i := by
  obtain ⟨S, ℓ, hw, hc, hl, hat⟩ := P
  have hS : S = t.toScheme := congrArg StageType.toScheme hP
  subst hS
  exact ⟨ℓ, hl, rfl, fun i j hij ↦ by rw [Fin.ext hij], fun i ↦ label_congr hP rfl⟩

namespace Realization

variable {M : Type v} {k : ℕ}

/-! ### Rooted covers in one occurrence -/

section Rooted

variable {α β : Ordinal.{u}} {hβ : Order.IsSuccPrelimit β} {S : Realization.{u, v} β M}

/-- For a positive `n`, `n` is at most the stable offset exactly when some rooted cover forces it;
no hypothesis is needed. -/
private theorem natCast_le_stableOffset_iff_of_ne_zero {c : Fin k → M} {p : StageType.{u} β k}
    {d : Fin p.card} {n : ℕ} (hn : n ≠ 0) :
    (n : ℕ∞) ≤ S.stableOffset α hβ c p d ↔
      ∃ x : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m),
        StageType.ForcesThreshold α hβ x.2.1 x.2.2 p d n ∧ S.ExtendsToCover c x := by
  rw [stableOffset, natCast_le_iSup_iff_of_ne_zero hn]
  simp only [natCast_le_iSup_iff_of_ne_zero hn, StageType.natCast_le_provisionalOffset_iff hn]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ ↦ ⟨x, hx, h⟩⟩

/-- **Rooted covers in one occurrence**: under exact consistency and covering, finitely many rooted
covers of the face `f.trans u` of a typed tuple `u`, each forcing a threshold at a cell of a root
`p`, are dominated by one occurrence `z` containing `u` along `b`: the type of `z` restricts to
the type of `u` along `b`, and `(z.type, f.trans b)` forces every one of the thresholds. -/
theorem exists_occurrence_forcesThreshold (hS : S.IsConsistent) (hc : S.IsCovering)
    {u : Fin k ↪ M} {t : StageType.{u} β k} (ht : S.eval u = some t) {k' : ℕ}
    (f : Fin k' ↪ Fin k) {p : StageType.{u} β k'} {ι : Type*} [Finite ι] (d : ι → Fin p.card)
    (T : ι → ℕ) (h : ∀ j, ∃ x : Σ m : ℕ, StageType.{u} β m × (Fin k' ↪ Fin m),
      StageType.ForcesThreshold α hβ x.2.1 x.2.2 p (d j) (T j) ∧ S.ExtendsToCover (f.trans u) x) :
    ∃ (z : S.Occurrence) (b : Fin k ↪ Fin z.arity), b.trans z.tuple = u ∧
      restrictFace b z.type = some t ∧
      ∀ j, StageType.ForcesThreshold α hβ z.type (f.trans b) p (d j) (T j) := by
  classical
  have := Fintype.ofFinite ι
  choose x hx using h
  choose s hs hcs using fun j ↦ (hx j).2
  obtain ⟨z, hz⟩ := hc.exists_subset_support (univ.map u ∪ univ.biUnion fun j ↦ univ.image (s j))
  obtain ⟨b, hb⟩ := z.exists_trans_eq (subset_union_left.trans hz)
  refine ⟨z, b, hb, by rw [← hS z.tuple z.type b z.eval_tuple, hb, ht], fun j ↦ ?_⟩
  obtain ⟨a, ha⟩ := z.exists_trans_eq (t := ⟨s j, (hcs j).injective⟩) fun y hy ↦
    hz (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, by simpa using hy⟩))
  have hqa : restrictFace a z.type = some (x j).2.1 := by
    rw [← hS z.tuple z.type a z.eval_tuple, ha]
    exact (hcs j).eval_eq
  have hga : (x j).2.2.trans a = f.trans b := by
    ext i
    refine congrArg Fin.val (z.tuple.injective ?_)
    have h₁ := DFunLike.congr_fun ha ((x j).2.2 i)
    have h₂ := DFunLike.congr_fun hb (f i)
    have h₃ := congrFun (hs j) i
    simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      Function.comp_apply] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
  have h' := (hx j).1.trans_face hqa
  rwa [hga] at h'

/-- **Stable offsets along faces of a typed tuple**, from exact consistency and covering: at the
face of `u` along a closed face `f` of its type, the stable offset of a cell of the restricted type
is the stable offset of the transported cell at `u`.  Cells are matched by position. -/
theorem stableOffset_comap (hS : S.IsConsistent) (hc : S.IsCovering) {u : Fin k ↪ M}
    {t : StageType.{u} β k} (ht : S.eval u = some t) {j : ℕ} (f : Fin j ↪ Fin k)
    (hf : univ.map f ∈ t.toCellScheme.faces) (i : Fin (t.comap f hf).card) :
    S.stableOffset α hβ (f.trans u) (t.comap f hf) i = S.stableOffset α hβ u t (t.cellMap f i) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [natCast_le_stableOffset_iff_of_ne_zero hn, natCast_le_stableOffset_iff_of_ne_zero hn]
  refine ⟨fun ⟨x, hx, hcov⟩ ↦ ?_, fun ⟨x, hx, s, hs, hcs⟩ ↦ ?_⟩
  · obtain ⟨z, b, hb, hzt, hz⟩ := exists_occurrence_forcesThreshold hS hc ht f (ι := Unit)
      (fun _ ↦ i) (fun _ ↦ n) fun _ ↦ ⟨x, hx, hcov⟩
    exact ⟨⟨z.arity, z.type, b⟩, (ForcesThreshold.trans_comap_iff hzt hf i).mp (hz ()), z.tuple,
      congrArg DFunLike.coe hb, covers_of_eval _ z.eval_tuple⟩
  · refine ⟨⟨x.1, x.2.1, f.trans x.2.2⟩, (ForcesThreshold.trans_comap_iff hx.1 hf i).mpr hx, s, ?_,
      hcs⟩
    funext y
    exact congrFun hs (f y)

/-- The stable section of a typed tuple as a collapse of a pointwise minimum of lawful sections,
at a general pair of stages `β` and `β + ω`. -/
private theorem exists_isLawful_collapse_inf'_aux (hS : S.IsConsistent) (hc : S.IsCovering)
    {u : Fin k ↪ M} {t : StageType.{u} β k} (ht : S.eval u = some t)
    (hD : (univ.filter fun d ↦ t.label d = ⊤).Nonempty) :
    ∃ (N : ℕ) (ℓ : Fin t.card → Fin t.card → Label.{u}), (∀ j, t.rows.IsLawful (ℓ j)) ∧ k < N ∧
      ∀ e, (if t.label e = ⊤ then S.stableLabel (β + ω) hβ u t e else t.label e) =
        Label.collapse β N ((univ.filter fun d ↦ t.label d = ⊤).inf' hD fun j ↦ ℓ j e) := by
  classical
  set D := univ.filter fun d ↦ t.label d = ⊤
  have hcov : S.Covers t u := covers_of_eval u ht
  set o : Fin t.card → ℕ∞ := fun d ↦ S.stableOffset (β + ω) hβ u t d
  set N : ℕ := k + 1 + univ.sup fun d ↦ (o d).toNat
  set T : Fin t.card → ℕ := fun d ↦ if o d = ⊤ then N else (o d).toNat
  have hlt : ∀ d, (o d).toNat < N := fun d ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
      have := le_sup (f := fun d ↦ (o d).toNat) (mem_univ d)
      omega)
  have hT : ∀ d, (T d : ℕ∞) ≤ o d := fun d ↦ by
    by_cases h : o d = ⊤
    · rw [h]; exact le_top
    · simp only [T, h, ↓reduceIte, ENat.natCast_toNat h, le_rfl]
  obtain ⟨z, b, hb, hzt, hforce⟩ := exists_occurrence_forcesThreshold hS hc ht
    (Function.Embedding.refl _) (ι := D) (fun j ↦ j.1) (fun j ↦ T j.1) fun j ↦ by
      simpa only [Function.Embedding.refl_trans] using
        (natCast_le_stableOffset_iff hcov (mem_filter.mp j.2).2).mp (hT j.1)
  simp only [Function.Embedding.refl_trans] at hforce
  set π : Fin t.card → ℕ∞ := fun d ↦ provisionalOffset (β + ω) hβ z.type b t d
  have hπo : ∀ d, π d ≤ o d := fun d ↦
    le_iSup₂ (f := fun x (_ : S.ExtendsToCover u x) ↦ provisionalOffset (β + ω) hβ x.2.1 x.2.2 t d)
      (⟨z.arity, z.type, b⟩ : Σ m : ℕ, StageType.{u} β m × (Fin k ↪ Fin m))
      ⟨z.tuple, congrArg DFunLike.coe hb, covers_of_eval _ z.eval_tuple⟩
  have hlift : ∀ j : Fin t.card, ∃ ℓ : Fin t.card → Label.{u}, t.rows.IsLawful ℓ ∧
      (t.label j = ⊤ → (∀ e, t.label e ≠ ⊤ → ℓ e = t.label e) ∧
        (∀ e (he : e ∈ D), ((β + T e : Ordinal.{u}) : Label.{u}) ≤ ℓ e) ∧
        ℓ j = Label.ofOffset β (π j)) := fun j ↦ by
    by_cases hj : t.label j = ⊤
    · obtain ⟨Q, hQ, P, hP, hPj⟩ := exists_lift_label_eq_ofOffset (hβ := hβ) hzt hj
      obtain ⟨P', hP', hP't⟩ := exists_restrictFace_reduce_eq hzt hQ
      obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
      obtain ⟨ℓ, hℓ, hcard, hℓP, hℓt⟩ := exists_isLawful_of_reduce_eq hP't
      refine ⟨ℓ, hℓ, fun _ ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩⟩
      · have hlt : Label.reduce β (ℓ e) < β := (hℓt e).symm ▸ (t.atStage e).resolve_right he
        rw [← hℓt e]
        exact (Label.reduce_of_lt (Label.reduce_lt_iff.mp hlt)).symm
      · rw [hℓP e (Fin.cast hcard e) rfl]
        exact (hforce ⟨e, he⟩).2 Q P hQ hP _ rfl
      · rw [hℓP j (Fin.cast hcard j) rfl]
        exact hPj _ rfl
    · exact ⟨t.label, t.isLawful, fun h ↦ absurd h hj⟩
  choose ℓ hℓ using hlift
  have hge : ∀ e (he : e ∈ D), ((β + T e : Ordinal.{u}) : Label.{u}) ≤ D.inf' hD fun j ↦ ℓ j e :=
    fun e he ↦ le_inf' hD _ fun j hj ↦ ((hℓ j).2 (mem_filter.mp hj).2).2.1 e he
  refine ⟨N, ℓ, fun j ↦ (hℓ j).1, by omega, fun e ↦ ?_⟩
  by_cases he : t.label e = ⊤
  · have heD : e ∈ D := mem_filter.mpr ⟨mem_univ _, he⟩
    rw [ite_eq_left he, stableLabel]
    -- the stable label is the label of the stable offset
    change Label.ofOffset β (o e) = _
    by_cases hoe : o e = ⊤
    · have hTe : T e = N := ite_eq_left hoe
      rw [hoe, Label.ofOffset_top]
      exact (Label.reduce_of_le (hTe ▸ hge e heD)).symm
    · have hTe : T e = (o e).toNat := ite_eq_right hoe
      have hπe : π e = o e := le_antisymm (hπo e) (by
        rw [← ENat.natCast_toNat hoe, ← hTe]
        exact (hforce ⟨e, heD⟩).le_provisionalOffset)
      have hinf : (D.inf' hD fun j ↦ ℓ j e) = ((β + (o e).toNat : Ordinal.{u}) : Label.{u}) :=
        le_antisymm ((inf'_le _ heD).trans_eq (by
          rw [((hℓ e).2 he).2.2, hπe, ← ENat.natCast_toNat hoe, Label.ofOffset_natCast,
            ENat.toNat_natCast])) (hTe ▸ hge e heD)
      rw [hinf, Label.collapse, Label.reduce_of_lt (coe_add_lt_coe_add β (hlt e)),
        ← ENat.natCast_toNat hoe, Label.ofOffset_natCast, ENat.toNat_natCast]
  · obtain ⟨j₀, hj₀⟩ := hD
    have hinf : (D.inf' ⟨j₀, hj₀⟩ fun j ↦ ℓ j e) = t.label e :=
      le_antisymm ((inf'_le _ hj₀).trans_eq (((hℓ j₀).2 (mem_filter.mp hj₀).2).1 e he))
        (le_inf' _ _ fun j hj ↦ (((hℓ j).2 (mem_filter.mp hj).2).1 e he).ge)
    rw [ite_eq_right he, hinf, Label.collapse,
      Label.reduce_of_lt (((t.atStage e).resolve_right he).trans_le (Label.coe_le_coe_add β N))]

end Rooted

/-! ### The stable section -/

variable {ξ : Ordinal.{u}}

section Definitions

variable (R : Realization.{u, v} (blockStage ξ) M)

/-- The **stable section** at a typed tuple `u` of type `t`: the label of `t` at a cell below
`λ_ξ`, and the stable label at a cell labelled the formal top. -/
noncomputable def stableSection (u : Fin k ↪ M) (t : StageType.{u} (blockStage ξ) k) :
    Fin t.card → Label.{u} := fun d ↦
  if t.label d = ⊤ then
    R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d
  else t.label d

/-- `R` is **stably lawful**: at every typed tuple, the stable section is a lawful section of the
rows of its type. -/
def IsStablyLawful : Prop :=
  ∀ ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n), R.eval u = some t →
    t.rows.IsLawful (R.stableSection u t)

end Definitions

variable {R : Realization.{u, v} (blockStage ξ) M} {u : Fin k ↪ M}
  {t : StageType.{u} (blockStage ξ) k} {d : Fin t.card}

/-- At a cell labelled the formal top, the stable section is the stable label. -/
theorem stableSection_of_eq_top (hd : t.label d = ⊤) :
    R.stableSection u t d =
      R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d :=
  ite_eq_left hd

/-- At any other cell, the stable section is the label of `t`. -/
theorem stableSection_of_ne_top (hd : t.label d ≠ ⊤) : R.stableSection u t d = t.label d :=
  ite_eq_right hd

/-- **The order-law lower bound**: at a cell labelled the formal top, the stable offset is at
least the grade (the trivial rooted cover). -/
theorem grade_le_stableOffset (ht : R.eval u = some t) (hd : t.label d = ⊤) :
    (t.toCellScheme.grade d : ℕ∞) ≤
      R.stableOffset (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d :=
  (natCast_le_stableOffset_iff (covers_of_eval u ht) hd).mpr
    ⟨⟨k, t, Function.Embedding.refl _⟩, forcesThreshold_of_le_grade (restrictFace_refl t) hd le_rfl,
      u, rfl, covers_of_eval u ht⟩

/-- At a cell labelled the formal top, the stable section is the formal top or `λ_ξ + i` with `i`
at least the grade of the cell. -/
theorem stableSection_eq_top_or_exists (ht : R.eval u = some t) (hd : t.label d = ⊤) :
    R.stableSection u t d = ⊤ ∨ ∃ i : ℕ, t.toCellScheme.grade d ≤ i ∧
      R.stableSection u t d = ((blockStage ξ + i : Ordinal.{u}) : Label.{u}) := by
  have hg := grade_le_stableOffset ht hd
  rw [stableSection_of_eq_top hd, stableLabel]
  induction h : R.stableOffset (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d
    using ENat.recTopCoe with
  | top => exact Or.inl Label.ofOffset_top
  | coe i => exact Or.inr ⟨i, Nat.cast_le.mp (h ▸ hg), Label.ofOffset_natCast i⟩

/-- The stable section is a label at the stage `λ_{ξ+1}`. -/
theorem atStage_stableSection (d : Fin t.card) :
    Label.AtStage (blockStage (ξ + 1)) (R.stableSection u t d) := by
  by_cases hd : t.label d = ⊤
  · rw [stableSection_of_eq_top hd, blockStage_add_one]
    exact Label.atStage_ofOffset
  · rw [stableSection_of_ne_top hd]
    exact (t.atStage d).mono (blockStage_lt_blockStage_add_one ξ).le

/-- The stable section reduces at `λ_ξ` to the label of `t`. -/
theorem reduce_stableSection (d : Fin t.card) :
    Label.reduce (blockStage ξ) (R.stableSection u t d) = t.label d := by
  by_cases hd : t.label d = ⊤
  · rw [stableSection_of_eq_top hd, hd]
    exact Label.reduce_of_le Label.le_ofOffset
  · rw [stableSection_of_ne_top hd]
    exact (t.atStage d).reduce_eq

/-- Below a cell whose label is not the formal top, the stable section is monotone in the labels
of `t`. -/
theorem stableSection_le_of_ne_top {d e : Fin t.card} (hd : t.label d ≠ ⊤)
    (h : t.label d ≤ t.label e) : R.stableSection u t d ≤ R.stableSection u t e := by
  rw [stableSection_of_ne_top hd]
  by_cases he : t.label e = ⊤
  · rw [stableSection_of_eq_top he]
    exact ((t.atStage d).resolve_right hd).le.trans Label.le_ofOffset
  · rwa [stableSection_of_ne_top he]

/-! ### The stable type and the stable candidate -/

section Candidate

variable (R) (hlaw : R.IsStablyLawful)

/-- The **stable type** at a typed tuple `u` of type `t`: the stage type at `λ_{ξ+1}` on the
scheme of `t` with the stable section as labels. -/
noncomputable def stableType (u : Fin k ↪ M) (t : StageType.{u} (blockStage ξ) k)
    (h : R.eval u = some t) : StageType.{u} (blockStage (ξ + 1)) k where
  toScheme := t.toScheme
  label := R.stableSection u t
  isWellFormed := t.isWellFormed
  isCoded := t.isCoded
  isLawful := hlaw u t h
  atStage := atStage_stableSection

/-- The **stable candidate**: the realization at `λ_{ξ+1}` that evaluates a tuple typed in `R` to
its stable type and is undefined at the tuples untyped in `R`. -/
noncomputable def stableCandidate : Realization.{u, v} (blockStage (ξ + 1)) M where
  eval u := (R.eval u).pmap (R.stableType hlaw u) fun _ h ↦ h

variable {R hlaw}

/-- The scheme of the stable type is the scheme of `t`. -/
@[simp] theorem stableType_toScheme (h : R.eval u = some t) :
    (R.stableType hlaw u t h).toScheme = t.toScheme :=
  rfl

/-- The labels of the stable type are the stable section. -/
@[simp] theorem stableType_label (h : R.eval u = some t) (d : Fin t.card) :
    (R.stableType hlaw u t h).label d = R.stableSection u t d :=
  rfl

/-- The stable type reduces at `λ_ξ` to `t`. -/
theorem reduce_stableType (h : R.eval u = some t) :
    (R.stableType hlaw u t h).reduce (isSuccPrelimit_blockStage ξ) = t :=
  StageType.ext rfl fun i j hij ↦ by
    rw [Fin.ext hij]
    exact reduce_stableSection j

/-- At a typed tuple the candidate evaluates to the stable type. -/
theorem stableCandidate_eval_of_eval (h : R.eval u = some t) :
    (R.stableCandidate hlaw).eval u = some (R.stableType hlaw u t h) :=
  Option.pmap_eq_some_iff.mpr ⟨t, h, h, rfl⟩

/-- Every value of the candidate is a stable type. -/
theorem exists_eq_stableType_of_stableCandidate_eval
    {P : StageType.{u} (blockStage (ξ + 1)) k} (h : (R.stableCandidate hlaw).eval u = some P) :
    ∃ (t : StageType.{u} (blockStage ξ) k) (ht : R.eval u = some t),
      P = R.stableType hlaw u t ht := by
  obtain ⟨t, ht, -, rfl⟩ := Option.pmap_eq_some_iff.mp h
  exact ⟨t, ht, rfl⟩

/-- The candidate is undefined exactly at the tuples untyped in `R`. -/
theorem stableCandidate_eval_eq_none_iff :
    (R.stableCandidate hlaw).eval u = none ↔ R.eval u = none :=
  Option.pmap_eq_none_iff

/-- **Exact partial evaluation**: the candidate types exactly the tuples typed in `R`. -/
theorem stableCandidate_eval_isSome_iff :
    ((R.stableCandidate hlaw).eval u).isSome ↔ (R.eval u).isSome := by
  simp [stableCandidate]

/-- **Reduction**, unconditional: the reduction of the candidate to `λ_ξ` is `R`. -/
theorem stableCandidate_reduce :
    (R.stableCandidate hlaw).reduce (isSuccPrelimit_blockStage ξ) = R := by
  refine Realization.ext fun u ↦ ?_
  rw [reduce_eval]
  cases h : R.eval u with
  | none => rw [stableCandidate_eval_eq_none_iff.mpr h, Option.map_none]
  | some t => rw [stableCandidate_eval_of_eval h, Option.map_some, reduce_stableType]

/-- **Legality**: the candidate has legal types when `R` does; legality depends only on the
scheme. -/
theorem hasLegalTypes_stableCandidate (hl : R.HasLegalTypes) :
    (R.stableCandidate hlaw).HasLegalTypes := fun _ u P hP ↦ by
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hP
  exact hl u t ht

/-- **Covering**: the candidate is covering when `R` is. -/
theorem isCovering_stableCandidate (hc : R.IsCovering) : (R.stableCandidate hlaw).IsCovering :=
  fun _ u ↦ by
    obtain ⟨m, w, f, hf, hw⟩ := hc u
    exact ⟨m, w, f, hf, stableCandidate_eval_isSome_iff.mpr hw⟩

/-- **Exact consistency** of the candidate, from the exact consistency and the covering of `R`:
undefined faces agree because the schemes agree, and the labels by `stableOffset_comap`. -/
theorem isConsistent_stableCandidate (hR : R.IsConsistent) (hc : R.IsCovering) :
    (R.stableCandidate hlaw).IsConsistent := fun _ _ w P g hP ↦ by
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hP
  by_cases hf : univ.map g ∈ t.toCellScheme.faces
  · have hg : R.eval (g.trans w) = some (t.comap g hf) := (hR w t g ht).trans
      (restrictFace_of_mem t g hf)
    rw [stableCandidate_eval_of_eval hg, restrictFace_of_mem (R.stableType hlaw w t ht) g hf]
    refine congrArg some (StageType.ext rfl fun i j hij ↦ ?_)
    obtain rfl : i = j := Fin.ext hij
    -- the labels of the two stable types are the stable sections
    change R.stableSection (g.trans w) (t.comap g hf) i = R.stableSection w t (t.cellMap g i)
    by_cases h : t.label (t.cellMap g i) = ⊤
    · rw [stableSection_of_eq_top (t := t.comap g hf) (d := i) h, stableSection_of_eq_top h]
      exact congrArg (Label.ofOffset _) (stableOffset_comap hR hc ht g hf i)
    · rw [stableSection_of_ne_top (t := t.comap g hf) (d := i) h, stableSection_of_ne_top h]
      rfl
  · rw [restrictFace_of_notMem (R.stableType hlaw w t ht) g hf, stableCandidate_eval_eq_none_iff,
      hR w t g ht, restrictFace_of_notMem t g hf]

end Candidate

/-! ### Lawfulness: the order law and locality -/

/-- **The order law** of the stable section, unconditional. -/
theorem orderly_stableSection (ht : R.eval u = some t) (d : Fin t.card) :
    Label.IsSelfVisible (t.toCellScheme.grade d) (R.stableSection u t d) := by
  by_cases hd : t.label d = ⊤
  · rcases stableSection_eq_top_or_exists ht hd with h | ⟨i, hi, h⟩ <;> rw [h]
    · exact Label.isSelfVisible_top _
    · exact Label.isSelfVisible_coe_add (isSuccPrelimit_blockStage ξ) hi
  · rw [stableSection_of_ne_top hd]
    exact t.isLawful.orderly d

/-- **The stable section as a collapse of a pointwise minimum of lawful sections**, from exact
consistency and covering: when some cell of `t` is labelled the formal top, there are lawful
sections `ℓ j` of the rows of `t`, one for each such cell `j`, and `N` above the arity, such that
the stable section is the collapse above `λ_ξ + N` of their pointwise minimum.  The sections are
the faces at `u` of lifts of the type of one occurrence attaining all stable offsets at `u`. -/
theorem exists_isLawful_collapse_inf' (hR : R.IsConsistent) (hc : R.IsCovering)
    (ht : R.eval u = some t) (hD : (univ.filter fun d ↦ t.label d = ⊤).Nonempty) :
    ∃ (N : ℕ) (ℓ : Fin t.card → Fin t.card → Label.{u}), (∀ j, t.rows.IsLawful (ℓ j)) ∧ k < N ∧
      ∀ e, R.stableSection u t e = Label.collapse (blockStage ξ) N
        ((univ.filter fun d ↦ t.label d = ⊤).inf' hD fun j ↦ ℓ j e) := by
  obtain ⟨N, ℓ, hℓ, hkN, h⟩ := exists_isLawful_collapse_inf'_aux hR hc ht hD
  refine ⟨N, ℓ, hℓ, hkN, fun e ↦ ?_⟩
  rw [← h e, stableSection, blockStage_add_one]

/-- **Locality** of the stable section, from exact consistency and covering: the row of every cell
`s` of `t` transforms to the stable section below `s`, capped at its value at `s`.  It is the
locality of a pointwise minimum of lawful sections (`Label.TransformsTo.inf`), collapsed above
`λ_ξ + N` for `N` above all grades (`Label.TransformsTo.collapse`). -/
theorem locality_stableSection (hR : R.IsConsistent) (hc : R.IsCovering)
    (ht : R.eval u = some t) (s : Fin t.card) :
    Label.TransformsTo
      (fun d : t.toCellScheme.below (t.toCellScheme.gradedIndex s) ↦ t.toCellScheme.grade d)
      (t.rows.row s) (fun d ↦ min (R.stableSection u t d) (R.stableSection u t s)) := by
  by_cases hD : (univ.filter fun d ↦ t.label d = ⊤).Nonempty
  · obtain ⟨N, ℓ, hℓ, hkN, heq⟩ := exists_isLawful_collapse_inf' hR hc ht hD
    set D := univ.filter fun d ↦ t.label d = ⊤
    have key : Label.TransformsTo
        (fun d : t.toCellScheme.below (t.toCellScheme.gradedIndex s) ↦ t.toCellScheme.grade d)
        (t.rows.row s) (fun e ↦ min (D.inf' hD fun j ↦ ℓ j e) (D.inf' hD fun j ↦ ℓ j s)) := by
      have h := inf'_induction hD
        (fun j (e : t.toCellScheme.below (t.toCellScheme.gradedIndex s)) ↦ min (ℓ j e) (ℓ j s))
        (p := Label.TransformsTo (fun d ↦ t.toCellScheme.grade d) (t.rows.row s))
        (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun j _ ↦ (hℓ j).locality s
      convert h using 1
      funext e
      rw [Finset.inf'_apply]
      exact le_antisymm (le_inf' _ _ fun j hj ↦ min_le_min (inf'_le _ hj) (inf'_le _ hj))
        (le_min (le_inf' _ _ fun j hj ↦ (inf'_le _ hj).trans (min_le_left _ _))
          (le_inf' _ _ fun j hj ↦ (inf'_le _ hj).trans (min_le_right _ _)))
    convert key.collapse (isSuccPrelimit_blockStage ξ)
      (fun d : t.toCellScheme.below (t.toCellScheme.gradedIndex s) ↦ t.grade_le d) hkN using 1
    funext e
    simp only [Function.comp_apply, heq]
    exact ((Label.monotone_reduce _).map_min).symm
  · have h : ∀ d, R.stableSection u t d = t.label d := fun d ↦
      stableSection_of_ne_top fun hd ↦ hD ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    simpa only [h] using t.isLawful.locality s

/-! ### Lawfulness: availability -/

/-- **Comparison through lifts**: for cells `a`, `b` of `t` labelled the formal top, if every lift
of `t` to `λ_ξ + ω` is at least as large at `b` as at `a`, then so is the stable section, since
every rooted cover forcing a threshold at `a` forces it at `b`. -/
private theorem stableSection_le_of_forall_lift (ht : R.eval u = some t) {a b : Fin t.card}
    (ha : t.label a = ⊤) (hb : t.label b = ⊤)
    (h : ∀ ℓ : Fin t.card → Label.{u}, t.rows.IsLawful ℓ →
      (∀ d, Label.AtStage (blockStage ξ + ω) (ℓ d)) →
        (∀ d, Label.reduce (blockStage ξ) (ℓ d) = t.label d) → ℓ a ≤ ℓ b) :
    R.stableSection u t a ≤ R.stableSection u t b := by
  rw [stableSection_of_eq_top ha, stableSection_of_eq_top hb]
  refine Label.ofOffset_mono (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_)
  obtain ⟨x, hx, hcov⟩ := (natCast_le_stableOffset_iff (covers_of_eval u ht) ha).mp hn
  refine (natCast_le_stableOffset_iff (covers_of_eval u ht) hb).mpr
    ⟨x, ⟨hx.1, fun Q P hQ hP i hi ↦ ?_⟩, hcov⟩
  obtain ⟨P', hP', hPt⟩ := exists_restrictFace_reduce_eq hx.1 hQ
  obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
  obtain ⟨ℓ, hℓ, hcard, hℓP, hℓt⟩ := exists_isLawful_of_reduce_eq hPt
  have hat : ∀ d, Label.AtStage (blockStage ξ + ω) (ℓ d) := fun d ↦ by
    rw [hℓP d (Fin.cast hcard d) rfl, ← blockStage_add_one]
    exact P.atStage _
  rw [← hℓP b i hi.symm]
  exact (hx.2 Q P hQ hP (Fin.cast hcard a) rfl).trans
    ((hℓP a _ rfl).symm.trans_le (h ℓ hℓ hat hℓt))

/-- **Availability where the graded index carries at most one cell labelled the formal top**,
unconditional: if the cells of `t` labelled the formal top have distinct graded indices, the
stable section satisfies availability for every pair.  Every lift of `t` then carries, at the
unique cell labelled the formal top at the graded index of `t₀`, a label at least that of `s₀`, so
every threshold forced at `s₀` is forced there. -/
theorem availability_stableSection_of_injOn
    (hinj : Set.InjOn t.toCellScheme.gradedIndex {d | t.label d = ⊤}) (ht : R.eval u = some t)
    {s₀ t₀ : Fin t.card} (hst : t.toCellScheme.scope s₀ ⊆ t.toCellScheme.scope t₀)
    (hg : t.toCellScheme.grade s₀ = t.toCellScheme.grade t₀) :
    ∃ w, t.toCellScheme.gradedIndex w = t.toCellScheme.gradedIndex t₀ ∧
      R.stableSection u t s₀ ≤ R.stableSection u t w := by
  obtain ⟨w, hw, hle⟩ := t.isLawful.availability s₀ t₀ hst hg
  refine ⟨w, hw, ?_⟩
  by_cases hs₀ : t.label s₀ = ⊤
  swap
  · exact stableSection_le_of_ne_top hs₀ hle
  have hw' : t.label w = ⊤ := top_le_iff.mp (hs₀ ▸ hle)
  refine stableSection_le_of_forall_lift ht hs₀ hw' fun ℓ hℓ _ hℓt ↦ ?_
  obtain ⟨w', hw'', hle'⟩ := hℓ.availability s₀ t₀ hst hg
  have htop : t.label w' = ⊤ := by
    rw [← hℓt w']
    exact Label.reduce_of_le ((Label.reduce_eq_top_iff.mp ((hℓt s₀).trans hs₀)).trans hle')
  rwa [hinj htop hw' (hw''.trans hw.symm)] at hle'

/-! ### Stable lawfulness -/

/-- **Stable lawfulness without twins**: an exactly consistent covering realization in whose types
no two cells labelled the formal top share a graded index is stably lawful.  Legal types are not
assumed (compare `isStablyLawful_of_hasLegalTypes`). -/
theorem isStablyLawful_of_injOn_gradedIndex (hR : R.IsConsistent) (hc : R.IsCovering)
    (hinj : ∀ ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n), R.eval u = some t →
      Set.InjOn t.toCellScheme.gradedIndex {d | t.label d = ⊤}) : R.IsStablyLawful :=
  fun _ u t ht ↦
    { orderly := orderly_stableSection ht
      locality := locality_stableSection hR hc ht
      availability := fun _ _ hst hg ↦ availability_stableSection_of_injOn (hinj u t ht) ht hst hg }

/-! ### Cover-hollow realizations -/

/-- In a cover-hollow realization the stable section is the label section. -/
theorem stableSection_eq_label_of_isCoverHollow (hh : R.IsCoverHollow) (ht : R.eval u = some t) :
    R.stableSection u t = t.label := funext fun d ↦ by
  by_cases hd : t.label d = ⊤
  · rw [stableSection_of_eq_top hd, hd]
    exact isCoverHollow_iff_forall_stableLabel_eq_top.mp hh ⟨k, u, t, ht⟩ d hd
  · exact stableSection_of_ne_top hd

/-- **A cover-hollow realization is stably lawful**, with no hypothesis. -/
theorem isStablyLawful_of_isCoverHollow (hh : R.IsCoverHollow) : R.IsStablyLawful :=
  fun _ _ t ht ↦ stableSection_eq_label_of_isCoverHollow hh ht ▸ t.isLawful

/-- In a cover-hollow realization the candidate is `R` read at `λ_{ξ+1}`. -/
theorem stableCandidate_eval_of_isCoverHollow (hh : R.IsCoverHollow) (hlaw : R.IsStablyLawful)
    (u : Fin k ↪ M) :
    (R.stableCandidate hlaw).eval u =
      (R.eval u).map (castLE · (blockStage_lt_blockStage_add_one ξ).le) := by
  cases h : R.eval u with
  | none => exact stableCandidate_eval_eq_none_iff.mpr h
  | some t =>
    rw [stableCandidate_eval_of_eval h, Option.map_some]
    exact congrArg some (StageType.ext rfl fun i j hij ↦ by
      rw [Fin.ext hij]
      exact congrFun (stableSection_eq_label_of_isCoverHollow hh h) j)

/-- **The candidate of a cover-hollow realization is not a model.**  Its labels
are those of `R`, below `λ_ξ` or the formal top, so uniformity at `γ = λ_ξ` fails. -/
theorem not_isModel_stableCandidate_of_isCoverHollow (hh : R.IsCoverHollow)
    (hlaw : R.IsStablyLawful) : ¬ (R.stableCandidate hlaw).IsModel := fun hM ↦ by
  obtain ⟨x⟩ := hM.nonempty_occurrence
  obtain ⟨w, -, q, ⟨d, h₁, h₂⟩, hq⟩ := hM.uniformity x _ (isSuccPrelimit_blockStage ξ)
    (blockStage_lt_blockStage_add_one ξ)
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hq
  have hd := congrFun (stableSection_eq_label_of_isCoverHollow hh ht) d
  replace h₁ : ((blockStage ξ : Ordinal.{u}) : Label.{u}) ≤ t.label d := hd ▸ h₁
  replace h₂ : t.label d < ((blockStage ξ + ω : Ordinal.{u}) : Label.{u}) := hd ▸ h₂
  rcases t.atStage d with h | h
  · exact h₁.not_gt h
  · exact (h ▸ h₂).not_ge le_top

/-! ### Bounded stable labels -/

/-- **Bounded stable labels refute modelhood.**  If every stable label at a cell labelled the
formal top is at most `λ_ξ + K`, every label of the candidate is at most `λ_ξ + K`, and high-arity
dominance at `γ = λ_ξ + K` fails, so the candidate is not a model. -/
theorem not_isModel_stableCandidate_of_stableLabel_le {K : ℕ}
    (hK : ∀ ⦃n : ℕ⦄ (u : Fin n ↪ M) (t : StageType.{u} (blockStage ξ) n), R.eval u = some t →
      ∀ d, t.label d = ⊤ → R.stableLabel (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d ≤
        ((blockStage ξ + K : Ordinal.{u}) : Label.{u}))
    (hlaw : R.IsStablyLawful) : ¬ (R.stableCandidate hlaw).IsModel := fun hM ↦ by
  obtain ⟨x⟩ := hM.nonempty_occurrence
  obtain ⟨w, -, q, ⟨d, -, h⟩, hq⟩ := hM.dominance x (blockStage ξ + K) (by
    rw [blockStage_add_one]
    exact add_lt_add_right (natCast_lt_omega0 K) _)
  obtain ⟨t, ht, rfl⟩ := exists_eq_stableType_of_stableCandidate_eval hq
  refine h.not_ge ?_
  -- the label of the stable type at `d` is the stable section there
  change R.stableSection w t d ≤ _
  by_cases hd : t.label d = ⊤
  · rw [stableSection_of_eq_top hd]
    exact hK w t ht d hd
  · rw [stableSection_of_ne_top hd]
    exact ((t.atStage d).resolve_right hd).le.trans (Label.coe_le_coe_add _ K)

/-! ### A model expansion -/

/-- **Stable lawfulness from a model expansion**, conditional on forcing donors at `ξ` (compiled in
this repository (theorem named) at every block index, `forcingDonors_blockStage`) and on
finite-extension receiving of `R'` (from (R1), still to be proved): if `R` is the reduction of an
exactly consistent realization `R'` at `λ_{ξ+1}` with legal types, the stable section at every typed
tuple is the label section of its type in `R'` (normalization), so `R` is stably lawful. -/
theorem isStablyLawful_of_reduce_eq (hF : ForcingDonors.{u} ξ)
    {R' : Realization.{u, v} (blockStage (ξ + 1)) M} (hR' : R'.IsConsistent)
    (hl' : R'.HasLegalTypes) (hrec' : R'.HasFiniteExtensionReceiving)
    (h : R'.reduce (isSuccPrelimit_blockStage ξ) = R) : R.IsStablyLawful := fun _ u t ht ↦ by
  subst h
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp ht
  have heq : (R'.reduce (isSuccPrelimit_blockStage ξ)).stableSection u
      (T.reduce (isSuccPrelimit_blockStage ξ)) = T.label := funext fun d ↦ by
    by_cases hd : (T.reduce (isSuccPrelimit_blockStage ξ)).label d = ⊤
    · rw [stableSection_of_eq_top hd]
      exact (label_eq_stableLabel hR' hl' hrec' hF (covers_of_eval u hT) d hd).symm
    · rw [stableSection_of_ne_top hd]
      have hlt : Label.reduce (blockStage ξ) (T.label d) < blockStage ξ :=
        ((T.reduce _).atStage d).resolve_right hd
      exact Label.reduce_of_lt (Label.reduce_lt_iff.mp hlt)
  rw [heq]
  exact T.isLawful

end Realization

/-! ### Availability at twins from legal types -/

namespace Realization

section Availability

variable {ξ : Ordinal.{u}} {M : Type v} {k : ℕ} {R : Realization.{u, v} (blockStage ξ) M}

variable (R) in
/-- **Forcing over a realized rooted cover**: some rooted cover `(m, q, f)` of `u` realized in `R`
(the tuple `u` extends along `f` to a cover of `q`) forces the threshold `n` at the cell `d` of `t`,
read at `λ_{ξ+1}`. -/
def ForcesOverCover (u : Fin k ↪ M) (t : StageType.{u} (blockStage ξ) k) (d : Fin t.card)
    (n : ℕ) : Prop :=
  ∃ x : Σ m : ℕ, StageType.{u} (blockStage ξ) m × (Fin k ↪ Fin m),
    ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) x.2.1 x.2.2 t d n ∧
      R.ExtendsToCover u x

/-- **Availability of the stable section at a cell labelled the formal top**: at a typed tuple `u`
of type `t` and a cell `s₀` labelled the formal top, the availability law of the stable section
for the pair `(s₀, t₀)` holds exactly when every threshold forced at `s₀` over a realized rooted
cover is forced, over a realized rooted cover, at some cell labelled the formal top at the graded
index of `t₀`.  No hypothesis on `R`; the cell may depend on the threshold, and the law takes the
one with the largest stable offset. -/
theorem availability_stableSection_iff {u : Fin k ↪ M} {t : StageType.{u} (blockStage ξ) k}
    (ht : R.eval u = some t) {s₀ t₀ : Fin t.card} (hs₀ : t.label s₀ = ⊤) :
    (∃ w, t.toCellScheme.gradedIndex w = t.toCellScheme.gradedIndex t₀ ∧
        R.stableSection u t s₀ ≤ R.stableSection u t w) ↔
      ∀ n : ℕ, R.ForcesOverCover u t s₀ n →
        ∃ w, t.toCellScheme.gradedIndex w = t.toCellScheme.gradedIndex t₀ ∧ t.label w = ⊤ ∧
          R.ForcesOverCover u t w n := by
  have hc : R.Covers t u := covers_of_eval u ht
  constructor
  · rintro ⟨w, hw, hle⟩ n hn
    have h₁ : ((blockStage ξ + n : Ordinal.{u}) : Label.{u}) ≤ R.stableSection u t s₀ := by
      rw [stableSection_of_eq_top hs₀]
      exact (coe_add_le_stableLabel_iff hc hs₀).mpr hn
    have hwt : t.label w = ⊤ := by
      by_contra hwt
      rw [stableSection_of_ne_top hwt] at hle
      exact (h₁.trans hle).not_gt (((t.atStage w).resolve_right hwt).trans_le
        (Label.coe_le_coe_add _ _))
    refine ⟨w, hw, hwt, ?_⟩
    have h₂ := h₁.trans hle
    rw [stableSection_of_eq_top hwt] at h₂
    exact (coe_add_le_stableLabel_iff hc hwt).mp h₂
  · intro h
    classical
    set T := univ.filter fun w : Fin t.card ↦
      t.toCellScheme.gradedIndex w = t.toCellScheme.gradedIndex t₀ ∧ t.label w = ⊤
    set o : Fin t.card → ℕ∞ := fun d ↦
      R.stableOffset (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) u t d
    have hT : T.Nonempty := by
      obtain ⟨w, hw, hwt, -⟩ := h 0 ⟨⟨k, t, Function.Embedding.refl _⟩,
        forcesThreshold_zero (restrictFace_refl t) hs₀, u, rfl, hc⟩
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw, hwt⟩⟩
    obtain ⟨w₀, hw₀, hmax⟩ := T.exists_max_image o hT
    obtain ⟨-, hw₀i, hw₀t⟩ := mem_filter.mp hw₀
    refine ⟨w₀, hw₀i, ?_⟩
    rw [stableSection_of_eq_top hs₀, stableSection_of_eq_top hw₀t]
    refine Label.ofOffset_mono (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_)
    obtain ⟨w, hw, hwt, hf⟩ := h n ((natCast_le_stableOffset_iff hc hs₀).mp hn)
    exact ((natCast_le_stableOffset_iff hc hwt).mpr hf).trans
      (hmax w (mem_filter.mpr ⟨mem_univ _, hw, hwt⟩))

/-- **Availability of the stable section from legal types**, at every typed tuple and every pair,
with no hypothesis on `R` beyond the legality of its types.  At a first cell labelled the formal
top, the rooted cover that forces a threshold there forces it at a cell labelled the formal top at
the graded index of the second cell (`StageType.exists_forcesThreshold_twin_face`), and
`availability_stableSection_iff` applies. -/
theorem availability_stableSection_of_hasLegalTypes (hl : R.HasLegalTypes)
    {u : Fin k ↪ M} {t : StageType.{u} (blockStage ξ) k} (ht : R.eval u = some t)
    {s₀ t₀ : Fin t.card} (hst : t.toCellScheme.scope s₀ ⊆ t.toCellScheme.scope t₀)
    (hg : t.toCellScheme.grade s₀ = t.toCellScheme.grade t₀) :
    ∃ w, t.toCellScheme.gradedIndex w = t.toCellScheme.gradedIndex t₀ ∧
      R.stableSection u t s₀ ≤ R.stableSection u t w := by
  by_cases hs : t.label s₀ = ⊤
  · refine (availability_stableSection_iff ht hs).mpr fun n ⟨x, hx, hcov⟩ ↦ ?_
    obtain ⟨s, hs', hcs⟩ := hcov
    obtain ⟨w, hw, hwt, hwf⟩ := exists_forcesThreshold_twin_face
      (blockStage_add_one ξ).ge (hl _ _ hcs.eval_eq) hx.1 hst hg hs hx
    exact ⟨w, hw, hwt, x, hwf, s, hs', hcs⟩
  · obtain ⟨w, hw, hle⟩ := t.isLawful.availability s₀ t₀ hst hg
    exact ⟨w, hw, stableSection_le_of_ne_top hs hle⟩

/-- **Stable lawfulness from legal types**: every exactly consistent covering realization with
legal types at a block stage is stably lawful.  The order law needs no hypothesis, locality comes
from exact consistency and covering, and availability from legal types. -/
theorem isStablyLawful_of_hasLegalTypes (hR : R.IsConsistent) (hc : R.IsCovering)
    (hl : R.HasLegalTypes) : R.IsStablyLawful := fun _ _ _ ht ↦
  { orderly := orderly_stableSection ht
    locality := locality_stableSection hR hc ht
    availability := fun _ _ hst hg ↦ availability_stableSection_of_hasLegalTypes hl ht hst hg }

/-- **Every model at a block stage is stably lawful.** -/
theorem IsModel.isStablyLawful (hR : R.IsModel) : R.IsStablyLawful :=
  isStablyLawful_of_hasLegalTypes hR.isConsistent hR.isCovering hR.hasLegalTypes

end Availability

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Continuation.Continuation
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Candidate
-- import VaughtConjecture.Continuation.Classification
-- import VaughtConjecture.Realization.CapToModel
/-!
# Output 3 from stable capped receiving, and the continuation criterion

Roadmap, Layer 4, output 3 of higher-stage reconstruction (the modelhood criterion: non-hollow
unbounded top-grade growth makes the stable candidate a model, by (R4) of the table of Layer 3
with its empty-root base case and the cap-to-model theorem); semantic contract, item 8.

Throughout, `R` is a realization at the block stage `λ_ξ = blockStage ξ` on a carrier `M`, and
`λ_{ξ+1} = blockStage (ξ + 1) = λ_ξ + ω` is the next block stage.  The stable candidate of
`VaughtConjecture.Continuation.Candidate` at `λ_{ξ+1}` is defined from a proof that `R` is stably
lawful; for a model `R` the proof is `Realization.IsModel.isStablyLawful`, and the candidate is
`R.stableCandidate hR.isStablyLawful`.  Stable lawfulness is not a hypothesis here: every model at
a block stage is stably lawful, availability at **twins** (two cells labelled the formal top at
one graded index) coming from the legality of the realized covers (in
`VaughtConjecture.Continuation.Candidate`).

**Output 3 is proved here only conditionally**, on two hypotheses, each still to be proved:

* **(R4)**, stable capped receiving (`StableCappedReceiving`), as stated below;
* **the nonempty coface instances at `λ_{ξ+1}`** (`StageType.HasNonemptyCofaceInstances`, in
  `VaughtConjecture.Realization.Families`): the amalgam of a legal stage type with a legal stage
  type on one point over the empty face, and nonempty uniformity and dominance instances among the
  cofaces of every legal stage type.  All three follow from the coatom extension property with apex
  at `λ_{ξ+1}` (`StageType.HasNonemptyCofaceInstances.of_hasApexCoatomExtensions`, in
  `VaughtConjecture.Extension.FamilyCofaces`, which this layer does not import); that property is
  compiled in this repository (theorem named) (`StageType.hasApexCoatomExtensions_blockStage`).

**(R4)** (`StableCappedReceiving`).  For a model `R` at `λ_ξ`, `ξ < ω₁`, not cover-hollow, with
top-grade supremum `⊤`, and its stable candidate `R.stableCandidate hR.isStablyLawful`: over every
occurrence of the candidate of positive arity, for every coface `D` of its type and every ordinal
`γ < λ_{ξ+1}`, some point extends the occurrence to one whose candidate type `Q` is on the scheme
of `D`, equals `D` at every cell where `D` is not the formal top (bottom included), and exceeds `γ`
at every cell where `D` is the formal top.  Such a `Q` is in the receiving family of `D` at the
cutoff `γ` (`StageType.mem_receivingFamily_of_capped`), so (R4) is finite-cut receiving of the
candidate over positive roots.  The candidate does not depend on the proof of stable lawfulness
from which it is defined, so (R4) is equivalent to its form for the candidate defined from every
such proof (`stableCappedReceiving_iff_forall_isStablyLawful`).  Its proof is to combine the
following, none of which is proved or used here: the acquisition, in `R`, of a private context
calibrated to the stable labels (non-hollowness supplies an attained proper stable value,
unbounded growth a private cap whose stable value is proper and above every requested `γ`); the
growth construction with its section theorem, shared with (R3); the recovery statement of (R3)
and (R4) for restriction-compatible labellings, evaluated on the stable labelling; and the
realization of the constructed scheme over the private context by generalized saturation of `R`.

**The empty root** (`Realization.hasFiniteCutReceiving_of_pos`, in
`VaughtConjecture.Realization.Model`).  (R4) concerns positive roots only.  Over the empty root,
for a one-point donor `D`, covering gives an occurrence of positive arity, the amalgam over the
empty face combines its type with `D` into a coface `Q`, the positive-root statement receives `Q`
over that occurrence, and exact consistency restricts the received type to the new point, where it
lies in the receiving family of `D` (`StageType.exists_restrictFace_mem_receivingFamily`).  This
is the coatom extension at `λ_{ξ+1}`, not the padding by high-arity dominance at `λ_ξ` used in
(R3).

**The assembly** (`Realization.isModel_stableCandidate`) is the cap-to-model theorem at the nonzero
limit stage `λ_{ξ+1}` (`Realization.isModel_of_hasFiniteCutReceiving`):

* the nonempty carrier, legal types, exact consistency and covering of the candidate come from
  those of the model `R` (`Realization.hasLegalTypes_stableCandidate`,
  `Realization.isConsistent_stableCandidate`, `Realization.isCovering_stableCandidate`);
* finite-cut receiving comes from (R4) over positive roots and the amalgam field of the coface
  instances over the empty root (`Realization.hasFiniteCutReceiving_stableCandidate`);
* the uniformity and dominance instances of the clauses of a model are nonempty by the other two
  fields of the coface instances ([Kni26, Lemmas 4.4.2 and 4.4.3]); given finite-cut receiving,
  only these instances are used (`Realization.isModel_stableCandidate_of_hasFiniteCutReceiving`).

**Where non-hollowness and unbounded growth enter.**  In the assembly they are read only as
hypotheses of (R4).  Their role is the receiving of the clauses of a model at `λ_{ξ+1}` that
concern the new block `[λ_ξ, λ_ξ + ω)`:

* **uniformity at `γ = λ_ξ`** is received at the cutoff `L + 1` from a donor with a label `L` in
  `[λ_ξ, λ_ξ + ω)`, so the candidate needs labels in that block.  The candidate of a cover-hollow
  realization has none and is not a model
  (`Realization.not_isModel_stableCandidate_of_isCoverHollow`); without cover-hollowness the
  attained proper stable label
  (`Realization.exists_stableLabel_eq_coe_add_of_not_isCoverHollow`) is such a label of the
  candidate (`Realization.exists_stableCandidate_label_eq_coe_add`);
* **high-arity dominance at `γ = λ_ξ + K`** is received at the cutoff `γ + 1`, so the candidate
  needs labels above `λ_ξ + K` for every `K`.  If every stable label is at most `λ_ξ + K`, the
  candidate is not a model (`Realization.not_isModel_stableCandidate_of_stableLabel_le`); with
  top-grade supremum `⊤`, the order law gives labels of the candidate above every `λ_ξ + K`
  (`Realization.exists_lt_stableCandidate_label`).

These two lemmas are not used in the assembly; they show that the candidate has the labels that
these clauses require, and (R4) is to realize such labels over every root.

**The continuation criterion** (`ContinuationCriterion.of_stableCappedReceiving`).  From (R4) and
the coface instances at every `λ_{ξ+1}` with `ξ < ω₁`, the continuation criterion of
`VaughtConjecture.Continuation.Classification` holds: the expansion of a model `R` that is not
cover-hollow and has top-grade supremum `⊤` is its stable candidate, which reduces to `R`
(`Realization.stableCandidate_reduce`).  So the criterion, and output 3, are conditional on (R4)
and the coface instances at the next block only; under the coatom extension property with apex,
on (R4) and that property at every next block (`ContinuationCriterion.of_hasApexCoatomExtensions`,
in `VaughtConjecture.MainTheorem.CapToModel`).  The derivation uses neither the converse of the
criterion, nor (R1), forcing donors, normalization, or uniqueness of expansions.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.

## References

Models are [Kni26, Definition 3.2.1]; the nonemptiness of the uniformity and dominance instances is
[Kni26, Lemmas 4.4.2 and 4.4.3].
-/

universe u v w

namespace VaughtConjecture

open Ordinal Label StageType

namespace Realization

/-! ### The labels of the candidate in the new block -/

section NewBlock

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- **Non-hollowness gives a label of the candidate in `[λ_ξ, λ_ξ + ω)`**: if `R` is not
cover-hollow, some type of the candidate has the label `λ_ξ + i` for some `i : ℕ`, at a cell
labelled the formal top in `R` (the attained proper stable label). -/
theorem exists_stableCandidate_label_eq_coe_add (hnh : ¬ R.IsCoverHollow)
    (hlaw : R.IsStablyLawful) :
    ∃ (x : (R.stableCandidate hlaw).Occurrence) (a : Fin x.type.card) (i : ℕ),
      x.type.label a = ((blockStage ξ + i : Ordinal.{u}) : Label.{u}) := by
  obtain ⟨x, a, i, ha, h⟩ := exists_stableLabel_eq_coe_add_of_not_isCoverHollow hnh
  exact ⟨⟨x.arity, x.tuple, _, stableCandidate_eval_of_eval x.eval_tuple⟩, a, i,
    (stableSection_of_eq_top ha).trans h⟩

/-- **Unbounded growth gives labels of the candidate above every `λ_ξ + K`**: if the top-grade
supremum of `R` is `⊤`, then for every `K : ℕ` some type of the candidate has a label above
`λ_ξ + K`, at a cell labelled the formal top in `R` of grade above `K` (the order law). -/
theorem exists_lt_stableCandidate_label (hgrow : R.topGradeSup = ⊤) (hlaw : R.IsStablyLawful)
    (K : ℕ) : ∃ (x : (R.stableCandidate hlaw).Occurrence) (a : Fin x.type.card),
      ((blockStage ξ + K : Ordinal.{u}) : Label.{u}) < x.type.label a := by
  obtain ⟨x, hx⟩ : ∃ x : R.Occurrence, K < x.type.topGrade := by
    by_contra! h
    have hle : R.topGradeSup ≤ K := iSup_le fun x ↦ Nat.cast_le.mpr (h x)
    simp [hgrow] at hle
  obtain ⟨d, hd, hKd⟩ : ∃ d, x.type.label d = ⊤ ∧ K < x.type.toCellScheme.grade d := by
    by_contra! h
    exact hx.not_ge (topGrade_le_iff.mpr h)
  refine ⟨⟨x.arity, x.tuple, _, stableCandidate_eval_of_eval x.eval_tuple⟩, d, ?_⟩
  -- the label of the stable type at `d` is the stable section there
  change _ < R.stableSection x.tuple x.type d
  rcases stableSection_eq_top_or_exists x.eval_tuple hd with h | ⟨i, hi, h⟩
  · rw [h]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  · rw [h]
    exact_mod_cast add_lt_add_right (Nat.cast_lt.mpr (hKd.trans_le hi)) _

end NewBlock

end Realization

/-! ### (R4) and the assembly -/

/-- **Stable capped receiving**, (R4) of the table of Layer 3, still to be proved: for a model `R`
at `λ_ξ`, `ξ < ω₁`, not cover-hollow, with top-grade supremum `⊤`, and its stable candidate
`R.stableCandidate hR.isStablyLawful` (every model is stably lawful,
`Realization.IsModel.isStablyLawful`), over every occurrence of positive arity of the candidate,
for every coface `D` of its type and every ordinal `γ < λ_{ξ+1}`, some point extends the
occurrence to one whose candidate type is on the scheme of `D`, equals `D` at every cell where `D`
is not the formal top, and exceeds `γ` at every cell where `D` is the formal top.  It is to be
proved by the growth construction shared with (R3), calibrated to the stable labels and realized
by generalized saturation of `R`. -/
structure StableCappedReceiving : Prop where
  /-- Receiving of the stable candidate over positive roots, capped at every `γ < λ_{ξ+1}`. -/
  receive ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) :
    ξ < ω₁ → ∀ hR : R.IsModel, ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
      ∀ x : (R.stableCandidate hR.isStablyLawful).Occurrence, 0 < x.arity →
        ∀ D ∈ x.type.cofaces, ∀ γ : Ordinal.{0}, γ < blockStage (ξ + 1) →
          ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
            ∃ Q, (R.stableCandidate hR.isStablyLawful).eval u = some Q ∧
              Q.toScheme = D.toScheme ∧ ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
                (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
                  (D.label j = ⊤ → (γ : Label.{0}) < Q.label i)

/-- **(R4) for the candidate defined from every proof of stable lawfulness**: (R4) is equivalent
to its form in which the stable candidate of the model is defined from an arbitrary proof `hlaw`
that the model is stably lawful, since the candidate does not depend on that proof. -/
theorem stableCappedReceiving_iff_forall_isStablyLawful :
    StableCappedReceiving.{w} ↔
      ∀ ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M),
        ξ < ω₁ → R.IsModel → ∀ hlaw : R.IsStablyLawful, ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
          ∀ x : (R.stableCandidate hlaw).Occurrence, 0 < x.arity → ∀ D ∈ x.type.cofaces,
            ∀ γ : Ordinal.{0}, γ < blockStage (ξ + 1) →
              ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
                ∃ Q, (R.stableCandidate hlaw).eval u = some Q ∧ Q.toScheme = D.toScheme ∧
                  ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
                    (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
                      (D.label j = ⊤ → (γ : Label.{0}) < Q.label i) :=
  ⟨fun h _ _ R hξ hR _ ↦ h.receive R hξ hR,
    fun h ↦ ⟨fun _ _ R hξ hR ↦ h R hξ hR hR.isStablyLawful⟩⟩

namespace Realization

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

/-- **Modelhood of the candidate from finite-cut receiving**: for a model `R`, the stable candidate
with the finite-cut receiving property is a model, given the uniformity and dominance instances of
the coface instances at `λ_{ξ+1}` (the cap-to-model theorem at `λ_{ξ+1}`). -/
theorem isModel_stableCandidate_of_hasFiniteCutReceiving (hR : R.IsModel)
    (hinst : StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1)))
    (hr : (R.stableCandidate hR.isStablyLawful).HasFiniteCutReceiving) :
    (R.stableCandidate hR.isStablyLawful).IsModel :=
  have hl := hasLegalTypes_stableCandidate (hlaw := hR.isStablyLawful) hR.hasLegalTypes
  isModel_of_hasFiniteCutReceiving (isSuccLimit_blockStage (ξ + 1)) hR.nonempty hl
    (isConsistent_stableCandidate hR.isConsistent hR.isCovering)
    (isCovering_stableCandidate hR.isCovering) hr
    (fun x γ hγ hγα ↦ hinst.uniformity x.type (hl _ _ x.eval_tuple) γ hγ hγα)
    (fun x γ hγα ↦ hinst.dominance x.type (hl _ _ x.eval_tuple) γ hγα)

/-- **Finite-cut receiving of the candidate**, conditional on (R4): over positive roots by (R4) at
the cutoff `γ`, and over the empty root by the amalgam over the empty face at `λ_{ξ+1}` (the field
`exists_amalgam_empty` of the coface instances; the other two fields are not used).
Non-hollowness and unbounded growth are used only as hypotheses of (R4). -/
theorem hasFiniteCutReceiving_stableCandidate (hξ : ξ < ω₁) (hR : R.IsModel)
    (hnh : ¬ R.IsCoverHollow) (hgrow : R.topGradeSup = ⊤) (hR4 : StableCappedReceiving.{w})
    (hinst : StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    (R.stableCandidate hR.isStablyLawful).HasFiniteCutReceiving := by
  refine hasFiniteCutReceiving_of_pos hR.nonempty
    (hasLegalTypes_stableCandidate hR.hasLegalTypes)
    (isConsistent_stableCandidate hR.isConsistent hR.isCovering)
    (isCovering_stableCandidate hR.isCovering) hinst.exists_amalgam_empty
    fun x hx D hD c hc ↦ ?_
  induction c using Label.recBotCoeTop with
  | bot => exact absurd hc not_isPermittedCutoff_bot
  | top => exact absurd hc not_isPermittedCutoff_top
  | coe γ =>
    obtain ⟨u, hu, Q, hQ, hS, hl⟩ :=
      hR4.receive R hξ hR hnh hgrow x hx D hD γ (isPermittedCutoff_coe.mp hc)
    exact ⟨u, hu, Q, mem_receivingFamily_of_capped hS hl, hQ⟩

/-- **Output 3, conditionally**: the stable candidate of a model at `λ_ξ`, `ξ < ω₁`, that is not
cover-hollow and has top-grade supremum `⊤` is a model at `λ_{ξ+1}`, conditional on (R4) (`hR4`) and
the coface instances at `λ_{ξ+1}` (`hinst`); (R4) is still to be proved, and the coface instances
are compiled in this repository (theorem named) from the coatom extension property with apex
(`StageType.HasNonemptyCofaceInstances.of_hasApexCoatomExtensions`,
`StageType.hasApexCoatomExtensions_blockStage`).  The model is stably lawful
(`IsModel.isStablyLawful`); non-hollowness and unbounded growth enter only through (R4). -/
theorem isModel_stableCandidate (hξ : ξ < ω₁) (hR : R.IsModel) (hnh : ¬ R.IsCoverHollow)
    (hgrow : R.topGradeSup = ⊤) (hR4 : StableCappedReceiving.{w})
    (hinst : StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    (R.stableCandidate hR.isStablyLawful).IsModel :=
  isModel_stableCandidate_of_hasFiniteCutReceiving hR hinst
    (hasFiniteCutReceiving_stableCandidate hξ hR hnh hgrow hR4 hinst)

end Realization

/-! ### The continuation criterion -/

/-- **The continuation criterion from stable capped receiving**, conditional on (R4) (`hR4`) and the
coface instances at every `λ_{ξ+1}` with `ξ < ω₁` (`hinst`; from the coatom extension property with
apex there, compiled in this repository (theorem named)), the first still to be proved: the model
expansion is the stable candidate, which is defined because every model is stably lawful. -/
theorem ContinuationCriterion.of_stableCappedReceiving (hR4 : StableCappedReceiving.{w})
    (hinst : ∀ ξ < ω₁, StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    ContinuationCriterion.{w} :=
  ⟨fun _ _ _ hξ hR hnh hgrow ↦
    ⟨_, Realization.isModel_stableCandidate hξ hR hnh hgrow hR4 (hinst _ hξ),
      Realization.stableCandidate_reduce⟩⟩

end VaughtConjecture

end

-- VaughtConjecture.Realization.Limit
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.BlockStages

/-!
# Gluing coherent model expansions at a limit block stage

Roadmap, Layer 2 (reduction of models) and the reduction of the main theorem to expansion
domains (condition 1, continuity at nonzero countable limits; output 5 of higher-stage
reconstruction, limit existence, in Layer 4); semantic contract, items 5 and 9.

Throughout, `δ` is a limit ordinal and `λ_ξ = ω + ω · ξ` is the block stage of index `ξ`
(`blockStage`).

**Block stages at a limit.**  Block stages form a normal function (`isNormal_blockStage`), so an
ordinal is below `λ_δ` exactly when it is below some earlier `λ_ξ` (`lt_blockStage_iff`), and so
is a label (`Label.exists_lt_blockStage_of_lt`, in `VaughtConjecture.Realization.BlockStages`).

**Separation.**  A label occurring at `λ_δ` is determined by its reductions to the earlier block
stages (`Label.eq_of_forall_reduce_blockStage_eq`): a label below `λ_δ` is below some `λ_ξ`,
where reduction keeps it, and the formal top reduces to the formal top.  Hence a stage type at
`λ_δ` (`StageType.eq_of_forall_reduce_eq_of_isSuccLimit`, both in
`VaughtConjecture.Realization.BlockStages`), an optional stage type
(`StageType.option_eq_of_forall_map_reduce_eq`), and a realization at `λ_δ`
(`Realization.eq_of_forall_reduce_eq`) are determined by their stage reductions to the earlier
block stages.

**Coherent families and their stabilization.**  A family of stage types `t ξ` at `λ_ξ`, for
`ξ < δ`, is a **coherent family** (`StageType.IsCoherentFamily`) when `t ξ` reduces to `t ζ` for
every `ζ ≤ ξ`; likewise for realizations (`Realization.IsCoherentFamily`) and for model
expansions (the hypothesis `hcoh` of `ModelExpansion.nonempty_of_coherent`).  A coherent family
of stage types is eventually constant up to the reading of the stage
(`StageType.IsCoherentFamily.eq_castLE`): each cell either has the formal top as its label at
every index, or has a label below `λ_ξ` at some index `ξ` (its below-top index,
`StageType.belowTopIndex`) and the same label from there on; there are finitely many cells, so
from the largest below-top index (the stabilization index, `StageType.stableIndex`, below `δ`) on,
the types are the type at the stabilization index read at the larger stage (`StageType.castLE`).
The **glued type** (`StageType.glue`) is that type read at `λ_δ`; it reduces to every member of
the family (`StageType.IsCoherentFamily.glue_reduce`).  No label is constructed pointwise, so
lawfulness and well-formedness come with the type at the stabilization index.

**The glued realization.**  The glued realization of a family of realizations
(`Realization.glue`) types a tuple by the glued type of its types when it is typed at every
earlier block stage, and leaves it untyped otherwise; for a coherent family its stage reductions
are the members of the family (`Realization.IsCoherentFamily.glue_reduce`).  This gluing along a
limit of stages is unrelated to the gluing of lawful labellings of one cell scheme in
`VaughtConjecture.Extension.Gluing` (`Rows.IsLawfulBelow.glue`).

**Modelhood.**  A realization at `λ_δ` is a model exactly when its reductions to the earlier
block stages are (`Realization.isModel_iff_forall_reduce`).  The backward direction
(`Realization.IsModel.of_forall_reduce`) checks every clause of a model at `λ_δ`: legality and
covering from the reduction to `λ_0`, since reduction keeps the scheme and definedness; exact
consistency by separation of optional types, since reduction commutes with face maps; the
generalized-saturation and bottom-pattern clauses from the reduction to `λ_0`, since a coface
reduces to a coface and membership in those families depends only on the scheme and on which
labels are bottom (`StageType.reduce_mem_bottomPatternFamily_iff`); uniformity and dominance at
`γ < λ_δ` from the reduction to a block stage `λ_ξ > γ`, where reduction changes no label below
`γ + ω ≤ λ_ξ` (`StageType.mem_uniformityFamily_of_reduce`) and raises a label to the formal top
only from at least `λ_ξ > γ` (`StageType.mem_dominanceFamily_of_reduce`).  So the glued
realization of a coherent family of models is a model (`Realization.IsModel.glue`), and the
**glued expansion** of a coherent family of model expansions of a base structure
(`ModelExpansion.glue`) is a model expansion at `λ_δ` reducing to every member of the family
(`ModelExpansion.glue_reduceBlock`, `ModelExpansion.nonempty_of_coherent`).

This glues models and proves every clause of a model for the result; modelhood is not inferred
from the coherence of types (`roadmap/README.md`, Layer 4: coherent assignments are not models by
themselves).  Coherence is a hypothesis here.  It is not assumed in the definition of the
expansion domains (`VaughtConjecture.Expansion.Domains`); for the limit clause of condition 1 it
is to be derived from uniqueness of expansions (output 4 of higher-stage reconstruction), whose
successor step is the next-block uniqueness of models, a consequence of normalization (output 2 of
higher-stage reconstruction), still to be proved.  Countability of `δ` is not used.

## Placement

This file belongs to Layer 2 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Ordinal Label

variable {δ ξ : Ordinal.{u}} {n : ℕ}

/-! ### Block stages at a limit -/

/-- Block stages form a normal function: `ξ ↦ ω + ω · ξ`. -/
theorem isNormal_blockStage : Order.IsNormal (blockStage : Ordinal.{u} → Ordinal.{u}) :=
  (isNormal_add_right ω).comp (isNormal_mul_right omega0_pos)

/-- **Continuity of block stages at a limit**: below the block stage of a limit index `δ` are
exactly the ordinals below some earlier block stage. -/
theorem lt_blockStage_iff (hδ : Order.IsSuccLimit δ) {o : Ordinal.{u}} :
    o < blockStage δ ↔ ∃ ξ < δ, o < blockStage ξ :=
  isNormal_blockStage.lt_iff_exists_lt hδ

namespace StageType

/-- **Separation of optional types at a limit block stage**: two optional stage types at `λ_δ`
with the same reduction to every earlier block stage are equal. -/
theorem option_eq_of_forall_map_reduce_eq (hδ : Order.IsSuccLimit δ)
    {a b : Option (StageType.{u} (blockStage δ) n)}
    (h : ∀ ξ < δ, a.map (reduce · (isSuccPrelimit_blockStage ξ)) =
      b.map (reduce · (isSuccPrelimit_blockStage ξ))) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some q => simpa using h 0 hδ.pos
  | some p => cases b with
    | none => simpa using h 0 hδ.pos
    | some q =>
      exact congrArg some (eq_of_forall_reduce_eq_of_isSuccLimit hδ fun ξ hξ ↦ by
        simpa using h ξ hξ)

/-! ### Coherent families of stage types -/

section Coherent

variable (hδ : Order.IsSuccLimit δ) (t : ∀ ξ < δ, StageType.{u} (blockStage ξ) n)

open Classical in
/-- The **below-top index** of the cell at position `k` in a family of stage types below `δ`: an
index at which the label of that cell is not the formal top, if there is one, and `0`
otherwise. -/
noncomputable def belowTopIndex (k : ℕ) : Ordinal.{u} :=
  if h : ∃ ξ, ∃ hξ : ξ < δ, ∃ i : Fin (t ξ hξ).card, (i : ℕ) = k ∧ (t ξ hξ).label i ≠ ⊤ then
    h.choose else 0

include hδ in
/-- A below-top index is below `δ`. -/
theorem belowTopIndex_lt (k : ℕ) : belowTopIndex t k < δ := by
  unfold belowTopIndex
  split_ifs with h
  · exact h.choose_spec.1
  · exact hδ.pos

/-- If the cell at position `k` has a label other than the formal top at some index, it has one at
its below-top index. -/
theorem belowTopIndex_spec {k : ℕ}
    (h : ∃ ξ, ∃ hξ : ξ < δ, ∃ i : Fin (t ξ hξ).card, (i : ℕ) = k ∧ (t ξ hξ).label i ≠ ⊤) :
    ∃ hξ : belowTopIndex t k < δ, ∃ i : Fin (t _ hξ).card, (i : ℕ) = k ∧ (t _ hξ).label i ≠ ⊤ := by
  have e : belowTopIndex t k = h.choose := by simp only [belowTopIndex, h, ↓reduceDIte]
  rw [e]
  exact h.choose_spec

/-- The **stabilization index** of a family of stage types below a limit `δ`: the largest
below-top index of a cell of the type at `0`. -/
noncomputable def stableIndex : Ordinal.{u} :=
  (Finset.range (t 0 hδ.pos).card).sup (belowTopIndex t)

/-- The stabilization index is below `δ`. -/
theorem stableIndex_lt : stableIndex hδ t < δ :=
  (Finset.sup_lt_iff (by simpa [Ordinal.bot_eq_zero] using hδ.pos)).mpr fun k _ ↦
    belowTopIndex_lt hδ t k

/-- A family of stage types below `δ` is a **coherent family** when the type at `ξ` reduces to
the type at every `ζ ≤ ξ`. -/
def IsCoherentFamily : Prop :=
  ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ), ζ ≤ ξ → (t ξ hξ).reduce (isSuccPrelimit_blockStage ζ) = t ζ hζ

variable {hδ t}

/-- The types of a coherent family have the same number of cells. -/
theorem IsCoherentFamily.card_eq (hc : IsCoherentFamily t) {ξ : Ordinal.{u}} (hξ : ξ < δ) :
    (t ξ hξ).card = (t 0 hδ.pos).card :=
  congrArg (·.card) (hc 0 hδ.pos ξ hξ zero_le)

/-- **Eventual stabilization of a coherent family**: from the stabilization index on, the types
of a coherent family below a limit are the type at the stabilization index, read at the larger
stage. -/
theorem IsCoherentFamily.eq_castLE (hc : IsCoherentFamily t) {ξ : Ordinal.{u}} (hξ : ξ < δ)
    (h : stableIndex hδ t ≤ ξ) :
    t ξ hξ = (t _ (stableIndex_lt hδ t)).castLE (blockStage_strictMono.le_iff_le.mpr h) := by
  set ξ₀ := stableIndex hδ t
  have h₀ := stableIndex_lt hδ t
  refine (ext (congrArg (·.toScheme) (hc ξ₀ h₀ ξ hξ h)) fun j i hji ↦ ?_)
  -- `j` a cell of `t ξ`, `i` the cell of `t ξ₀` at the same position
  have hred : Label.reduce (blockStage ξ₀) ((t ξ hξ).label j) = (t ξ₀ h₀).label i :=
    label_congr (hc ξ₀ h₀ ξ hξ h) hji
  -- `castLE` keeps the labels (`castLE_label`, by `rfl`); `rw [castLE_label]` does not apply,
  -- since `i` indexes the cells of the relabelled type
  change (t ξ hξ).label j = (t ξ₀ h₀).label i
  by_cases htop : (t ξ hξ).label j = ⊤
  · rw [← hred, htop, reduce_top]
  · rw [← hred, eq_comm, reduce_eq_self_iff]
    by_contra hns
    have hlt : ¬ (t ξ hξ).label j < (blockStage ξ₀ : Label.{u}) := fun hlt ↦ hns (.inl hlt)
    have htop₀ : (t ξ₀ h₀).label i = ⊤ := by
      rw [← hred]; exact reduce_of_le (not_lt.mp hlt)
    obtain ⟨hk, i', hi', hne⟩ := belowTopIndex_spec t ⟨ξ, hξ, j, rfl, htop⟩
    have hle : belowTopIndex t j ≤ ξ₀ :=
      Finset.le_sup (f := belowTopIndex t) (Finset.mem_range.mpr (hc.card_eq (hδ := hδ) hξ ▸ j.2))
    have h' := label_congr (hc _ hk ξ₀ h₀ hle) (i := i) (j := i') (by rw [hi', ← hji])
    exact hne (h'.symm.trans (show Label.reduce _ ((t ξ₀ h₀).label i) = ⊤ by
      rw [htop₀, reduce_top]))

/-- The **glued type** of a family of stage types below a limit `δ`: the type at the
stabilization index, read at the block stage `λ_δ`. -/
noncomputable def glue (hδ : Order.IsSuccLimit δ) (t : ∀ ξ < δ, StageType.{u} (blockStage ξ) n) :
    StageType.{u} (blockStage δ) n :=
  (t _ (stableIndex_lt hδ t)).castLE (blockStage_strictMono.le_iff_le.mpr (stableIndex_lt hδ t).le)

/-- **The glued type reduces to the family**: the reduction of the glued type of a coherent
family to an earlier block stage is the type of the family there. -/
theorem IsCoherentFamily.glue_reduce (hc : IsCoherentFamily t) {ξ : Ordinal.{u}} (hξ : ξ < δ) :
    (glue hδ t).reduce (isSuccPrelimit_blockStage ξ) = t ξ hξ := by
  rw [glue, reduce_castLE]
  rcases le_total ξ (stableIndex hδ t) with h | h
  · exact hc ξ hξ _ _ h
  · rw [reduce_eq_castLE _ _ (blockStage_strictMono.le_iff_le.mpr h), hc.eq_castLE hξ h]

end Coherent

end StageType

namespace Realization

variable {M : Type v}

/-! ### Separation of realizations -/

/-- **Separation of realizations at a limit block stage**: two realizations at `λ_δ`, for a limit
`δ`, with the same stage reduction to every earlier block stage are equal. -/
theorem eq_of_forall_reduce_eq (hδ : Order.IsSuccLimit δ)
    {R R' : Realization.{u, v} (blockStage δ) M}
    (h : ∀ ξ < δ,
      R.reduce (isSuccPrelimit_blockStage ξ) = R'.reduce (isSuccPrelimit_blockStage ξ)) :
    R = R' :=
  ext fun t ↦ StageType.option_eq_of_forall_map_reduce_eq hδ fun ξ hξ ↦ by
    simpa using congrArg (fun R ↦ R.eval t) (h ξ hξ)

/-! ### Modelhood at a limit block stage -/

/-- **A realization at a limit block stage is a model when its reductions are**: if the stage
reduction of `R` to every earlier block stage is a model, `R` is a model.  Every clause is
checked at `λ_δ`: legality, covering and the guarded clauses from the reduction to `λ_0`;
exact consistency by separation of optional types; uniformity and dominance at `γ < λ_δ` from the
reduction to a block stage above `γ`, where reduction changes no label below `γ + ω` and raises a
label to the formal top only from above `γ`. -/
theorem IsModel.of_forall_reduce (hδ : Order.IsSuccLimit δ)
    {R : Realization.{u, v} (blockStage δ) M}
    (h : ∀ ξ < δ, (R.reduce (isSuccPrelimit_blockStage ξ)).IsModel) : R.IsModel := by
  have h0 := h 0 hδ.pos
  have hb0 := isSuccPrelimit_blockStage (0 : Ordinal.{u})
  refine ⟨h0.nonempty, fun n t p hp ↦ ?_, fun m n t p f hp ↦ ?_, ?_, fun x S hne ↦ ?_,
    fun x S ρ hne ↦ ?_, fun x γ hγ hγδ ↦ ?_, fun x γ hγδ ↦ ?_⟩
  · exact (StageType.isLegal_reduce_iff _).mp
      (h0.isLegal t _ (by rw [reduce_eval, hp, Option.map_some]))
  · refine StageType.option_eq_of_forall_map_reduce_eq hδ fun ξ hξ ↦ ?_
    rw [← reduce_eval, ← StageType.restrictFace_reduce]
    exact (h ξ hξ).isConsistent t _ f (by rw [reduce_eval, hp, Option.map_some])
  · exact (isCovering_reduce_iff _).mp h0.isCovering
  · obtain ⟨w, hw, hwS⟩ := hne
    exact (h0.saturation (x.reduce hb0) S ⟨w.reduce hb0, StageType.reduce_mem_cofaces hb0 hw,
      hwS⟩).of_reduce hb0 fun q hq ↦ hq
  · obtain ⟨w, hw, hwS⟩ := hne
    exact (h0.bottomPattern (x.reduce hb0) S ρ ⟨w.reduce hb0, StageType.reduce_mem_cofaces hb0 hw,
      StageType.reduce_mem_bottomPatternFamily hb0 hwS⟩).of_reduce hb0 fun q hq ↦
        (StageType.reduce_mem_bottomPatternFamily_iff hb0).mp hq
  · obtain ⟨ξ, hξ, hγξ⟩ := (lt_blockStage_iff hδ).mp hγδ
    exact ((h ξ hξ).uniformity (x.reduce _) γ hγ hγξ).of_reduce _ fun q hq ↦
      StageType.mem_uniformityFamily_of_reduce _ hγξ hq
  · obtain ⟨ξ, hξ, hγξ⟩ := (lt_blockStage_iff hδ).mp hγδ
    exact ((h ξ hξ).dominance (x.reduce _) γ hγξ).of_reduce _ fun q hq ↦
      StageType.mem_dominanceFamily_of_reduce _ hγξ hq

/-- **Modelhood at a limit block stage is modelhood of the reductions**: a realization at `λ_δ`,
for a limit `δ`, is a model exactly when its stage reduction to every earlier block stage is. -/
theorem isModel_iff_forall_reduce (hδ : Order.IsSuccLimit δ)
    {R : Realization.{u, v} (blockStage δ) M} :
    R.IsModel ↔ ∀ ξ < δ, (R.reduce (isSuccPrelimit_blockStage ξ)).IsModel :=
  ⟨fun hR ξ hξ ↦ hR.reduce (isSuccPrelimit_blockStage δ) (isSuccLimit_blockStage ξ)
    (blockStage_strictMono hξ).le, IsModel.of_forall_reduce hδ⟩

/-! ### Gluing a coherent family of realizations -/

section Glue

variable (R : ∀ ξ < δ, Realization.{u, v} (blockStage ξ) M)

/-- A family of realizations below `δ` is a **coherent family** when the realization at `ξ`
reduces to the realization at every `ζ ≤ ξ`. -/
def IsCoherentFamily : Prop :=
  ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ), ζ ≤ ξ → (R ξ hξ).reduce (isSuccPrelimit_blockStage ζ) = R ζ hζ

open Classical in
/-- The **glued realization** of a family of realizations below a limit `δ`: a tuple typed at
every earlier block stage has the glued type of its types, and any other tuple is untyped. -/
noncomputable def glue (hδ : Order.IsSuccLimit δ) : Realization.{u, v} (blockStage δ) M where
  eval t := if h : ∀ ξ (hξ : ξ < δ), ((R ξ hξ).eval t).isSome then
    some (StageType.glue hδ fun ξ hξ ↦ ((R ξ hξ).eval t).get (h ξ hξ)) else none

variable {R} {hδ : Order.IsSuccLimit δ}

/-- In a coherent family, a tuple is typed at one stage exactly when it is typed at `λ_0`. -/
theorem IsCoherentFamily.isSome_eval (hc : IsCoherentFamily R) {ξ : Ordinal.{u}} (hξ : ξ < δ)
    {n : ℕ} (t : Fin n ↪ M) :
    ((R ξ hξ).eval t).isSome = ((R 0 (hξ.trans_le' zero_le)).eval t).isSome := by
  rw [← hc 0 _ ξ hξ zero_le, isSome_reduce_eval]

/-- **The glued realization reduces to the family**: the stage reduction of the glued realization
of a coherent family to an earlier block stage is the realization of the family there. -/
theorem IsCoherentFamily.glue_reduce (hc : IsCoherentFamily R) {ξ : Ordinal.{u}} (hξ : ξ < δ) :
    (glue R hδ).reduce (isSuccPrelimit_blockStage ξ) = R ξ hξ := by
  ext n t : 1
  rw [reduce_eval]
  by_cases h : ∀ ζ (hζ : ζ < δ), ((R ζ hζ).eval t).isSome
  · have hcoh : StageType.IsCoherentFamily fun ζ hζ ↦ ((R ζ hζ).eval t).get (h ζ hζ) := by
      intro ζ hζ ξ' hξ' hle
      have := congrArg (fun R ↦ R.eval t) (hc ζ hζ ξ' hξ' hle)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h ξ' hξ')
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (h ζ hζ)
      simp only [reduce_eval, hp, hq, Option.map_some, Option.some_inj] at this
      simpa only [hp, hq, Option.get_some] using this
    simp only [glue, h, implies_true, ↓reduceDIte, Option.map_some, hcoh.glue_reduce hξ,
      Option.some_get]
  · have hn : (R ξ hξ).eval t = none := by
      push Not at h
      obtain ⟨ζ, hζ, hn⟩ := h
      rw [← Option.not_isSome_iff_eq_none, hc.isSome_eval hξ, ← hc.isSome_eval hζ]
      simpa using hn
    simp only [glue, h, ↓reduceDIte, Option.map_none, hn]

/-- **Gluing a coherent family of models**: the glued realization of a coherent family of models
below a limit `δ` is a model.  Its stage reductions are the models of the family
(`IsCoherentFamily.glue_reduce`), and every clause of a model is checked at `λ_δ`
(`IsModel.of_forall_reduce`). -/
theorem IsModel.glue (hc : IsCoherentFamily R) (hR : ∀ ξ (hξ : ξ < δ), (R ξ hξ).IsModel) :
    (glue R hδ).IsModel :=
  IsModel.of_forall_reduce hδ fun ξ hξ ↦ hc.glue_reduce hξ ▸ hR ξ hξ

end Glue

end Realization

/-! ### Gluing coherent model expansions -/

section ModelExpansion

variable {M : Type v} [baseLanguage.{u}.Structure M]

/-- The **glued expansion** of a coherent family of model expansions of `M` below a limit `δ`:
the glued realization, a model whose base reduct is that of the expansion at `λ_0`. -/
noncomputable def ModelExpansion.glue (hδ : Order.IsSuccLimit δ)
    (e : ∀ ξ < δ, ModelExpansion M (blockStage ξ))
    (hcoh : ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ) (h : ζ ≤ ξ), (e ξ hξ).reduceBlock h = e ζ hζ) :
    ModelExpansion M (blockStage δ) :=
  have hc : Realization.IsCoherentFamily fun ξ hξ ↦ (e ξ hξ).1 :=
    fun ζ hζ ξ hξ h ↦ congrArg Subtype.val (hcoh ζ hζ ξ hξ h)
  ⟨Realization.glue (fun ξ hξ ↦ (e ξ hξ).1) hδ, Realization.IsModel.glue hc fun ξ hξ ↦
    (e ξ hξ).2.isModel, by
    rw [← Realization.reduce_reduce _ (isSuccPrelimit_blockStage 0) _ (omega0_le_blockStage 0),
      hc.glue_reduce hδ.pos]
    exact (e 0 hδ.pos).2.toStructure_reduce⟩

/-- **The glued expansion reduces to the family**: its reduction to an earlier block stage is the
expansion of the family there. -/
theorem ModelExpansion.glue_reduceBlock {hδ : Order.IsSuccLimit δ}
    {e : ∀ ξ < δ, ModelExpansion M (blockStage ξ)}
    (hcoh : ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ) (h : ζ ≤ ξ), (e ξ hξ).reduceBlock h = e ζ hζ)
    {ξ : Ordinal.{u}} (hξ : ξ < δ) :
    (ModelExpansion.glue hδ e hcoh).reduceBlock hξ.le = e ξ hξ :=
  Subtype.ext (Realization.IsCoherentFamily.glue_reduce
    (fun ζ hζ ξ hξ h ↦ congrArg Subtype.val (hcoh ζ hζ ξ hξ h)) hξ)

/-- **A coherent family of model expansions below a limit glues to a model expansion at the
limit**: for a limit `δ` and model expansions `e ξ` of `M` to `λ_ξ`, `ξ < δ`, each reducing to the
earlier ones, `M` has a model expansion to `λ_δ`, the glued expansion (`ModelExpansion.glue`),
reducing to every `e ξ`.

This glues models and proves every clause of a model for the result
(`Realization.IsModel.of_forall_reduce`); it does not infer modelhood from the coherence of types
(`roadmap/README.md`, Layer 4: coherent assignments are not models by themselves).  Coherence
(`hcoh`) is the explicit premise here, stated for an arbitrary coherent family; it is not assumed
in the expansion domains, and nothing here provides it.  For the limit clause of condition 1 it is
derived in `VaughtConjecture.Expansion.Uniqueness` (`ModelExpansion.reduceBlock_eq`, used by
`ModelExpansion.nonempty_of_forall_lt`) from uniqueness of expansions, whose successor step is a
next-block uniqueness hypothesis on models (a consequence of normalization, output 2 of
higher-stage reconstruction, Layer 4, still to be proved; derived from finite-cut receiving and
forcing donors by `Expansion.NextBlockUniqueness.of_forcingDonors`).  Countability of `δ` is not
used. -/
theorem ModelExpansion.nonempty_of_coherent (hδ : Order.IsSuccLimit δ)
    (e : ∀ ξ < δ, ModelExpansion M (blockStage ξ))
    (hcoh : ∀ ζ (hζ : ζ < δ) ξ (hξ : ξ < δ) (h : ζ ≤ ξ), (e ξ hξ).reduceBlock h = e ζ hζ) :
    Nonempty (ModelExpansion M (blockStage δ)) :=
  ⟨ModelExpansion.glue hδ e hcoh⟩

end ModelExpansion

end VaughtConjecture

end

-- VaughtConjecture.Expansion.Uniqueness
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Expansion.Domains
-- import VaughtConjecture.Realization.Limit
-- import VaughtConjecture.Continuation.Terminal

/-!
# Uniqueness of model expansions and continuity of the expansion domains at limits

Roadmap, the reduction of the main theorem to expansion domains (condition 1, continuity at
nonzero countable limits), Layer 5 (coherent countable-limit expansions), and outputs 4
(uniqueness and coherence of partial expansions) and 5 (limit existence) of higher-stage
reconstruction, Layer 4; semantic contract, items 5 and 9.

**Next-block uniqueness.**  `NextBlockUniqueness` is the statement that two models at the block
stage `λ_{ξ+1} = λ_ξ + ω`, `ξ < ω₁`, on one carrier, with the same stage reduction to `λ_ξ`, are
equal.  It is a consequence of normalization (output 2 of higher-stage reconstruction, Layer 4:
every actual next-block model expansion agrees with the structural candidate read from its
reduction), compiled conditionally on finite-extension receiving and forcing donors
(`Realization.label_eq_stableLabel`); here it is an explicit hypothesis, and it is the only
statement of Layer 4 used in this file.  It is derived from finite-cut receiving of models and
forcing donors (`Expansion.NextBlockUniqueness.of_forcingDonors`, in
`VaughtConjecture.Expansion.UniquenessOfForcing`); the first is still to be proved, the second
compiled in this repository (theorem named) (`forcingDonors_blockStage`).  A stronger hypothesis,
block determination at every countable block (`CoverThresholds.Determines`, in
`VaughtConjecture.Definability.BlockFormulas`), gives uniqueness of model expansions directly
(`ModelExpansion.eq_of_determines`), hence also next-block uniqueness (an example in
`VaughtConjecture.Expansion.UniquenessExamples`).

**Uniqueness of model expansions** (`ModelExpansion.subsingleton`): a base structure has at most
one model expansion to each block stage `λ_ξ`, `ξ < ω₁`, by transfinite induction on `ξ`.
* At `ξ = 0`, unconditionally: a model expansion to `λ_0 = ω` is the realization of its base
  structure (`ModelExpansion.instSubsingletonOmega`).
* At a successor `ξ + 1`, by `NextBlockUniqueness`: the reductions of two expansions to `λ_ξ` are
  expansions there, equal by the induction hypothesis.
* At a nonzero limit `δ`, unconditionally: a realization at `λ_δ` is determined by its reductions
  to the earlier block stages (`Realization.eq_of_forall_reduce_eq`), which are equal by the
  induction hypothesis.

**Limit existence** (`ModelExpansion.nonempty_of_forall_lt`): for a nonzero limit `δ < ω₁`, a
base structure with a model expansion to every `λ_ξ`, `ξ < δ`, has one to `λ_δ`.  The chosen
expansions below `δ` are coherent because the expansion at each `λ_ζ` is unique, so coherence is
derived from uniqueness, never assumed; the coherent family then glues to a model expansion at
`λ_δ` (`ModelExpansion.nonempty_of_coherent`, which proves every clause of a model for the glued
expansion).

**The limit clause of the expansion domains** (`biInter_expansionDomain_subset`): at a nonzero
limit `l < ω₁`, the expansion domain at `l` contains the intersection of the earlier ones.  A class
in the intersection has, for one fixed code, a model expansion to every earlier `λ_ξ`
(`mem_expansionDomain_iff`, by transport along isomorphisms of codes), and limit existence applies
to that code.  The inclusion is the limit clause of `ExpansionDomains`; the reverse inclusion is
the downward closure (`expansionDomain_antitone`).

**Terminal collision** (`ModelExpansion.exists_le_reduceBlock_eq_of_isTerminalAt`): given a
terminal expansion at a countable index, every model expansion of the same base is its reduction.
Next-block uniqueness supplies equality at the terminal index and then at each lower index.
This statement permits arbitrary carrier universes and assumes no countability of the carrier.

The only hypothesis of uniqueness and limit existence is `NextBlockUniqueness`, used at successor
steps; the base case and the limit
step of the induction are unconditional.  No coherence of expansions, no termination of the
expansions of a class below `ω₁`, and no receiving property is assumed.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal FirstOrder Language Structure baseLanguage

namespace Expansion

/-- **Next-block uniqueness of models**: two models at the block stage `λ_{ξ+1} = λ_ξ + ω`,
`ξ < ω₁`, on one carrier in the universe `w`, with the same stage reduction to `λ_ξ`, are equal.  It
is a consequence of normalization (output 2 of higher-stage reconstruction, Layer 4 of the roadmap;
checkpoint 5), compiled conditionally on finite-extension receiving and forcing donors
(`Realization.label_eq_stableLabel`), and is a hypothesis here.  It is derived from finite-cut
receiving of models and forcing donors (`Expansion.NextBlockUniqueness.of_forcingDonors`, in
`VaughtConjecture.Expansion.UniquenessOfForcing`); the first is still to be proved, the second
compiled in this repository (theorem named) (`forcingDonors_blockStage`).  It also follows from
block determination at every countable block, a stronger hypothesis
(`ModelExpansion.eq_of_determines`). -/
structure NextBlockUniqueness : Prop where
  /-- Models at `λ_{ξ+1}` with equal reductions to `λ_ξ` are equal. -/
  eq_of_reduce_eq : ∀ {ξ : Ordinal.{0}} {M : Type w}, ξ < ω₁ →
    ∀ R R' : Realization.{0, w} (blockStage (ξ + 1)) M, R.IsModel → R'.IsModel →
      R.reduce (isSuccPrelimit_blockStage ξ) = R'.reduce (isSuccPrelimit_blockStage ξ) → R = R'

end Expansion

section ModelExpansion

variable {M : Type w} [baseLanguage.{0}.Structure M]

/-- **The successor step of uniqueness**: given next-block uniqueness, two model expansions to
`λ_{ξ+1}`, `ξ < ω₁`, whose reductions to `λ_ξ` are equal, are equal. -/
theorem ModelExpansion.eq_of_reduceBlock_eq (hu : Expansion.NextBlockUniqueness.{w})
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {e e' : ModelExpansion M (blockStage (ξ + 1))}
    (h : e.reduceBlock (Order.le_succ ξ) = e'.reduceBlock (Order.le_succ ξ)) : e = e' :=
  Subtype.ext (hu.eq_of_reduce_eq hξ e.1 e'.1 e.2.isModel e'.2.isModel
    (congrArg Subtype.val h))

/-- **Uniqueness of model expansions**, given next-block uniqueness: a base structure has at most
one model expansion to each block stage `λ_ξ`, `ξ < ω₁`.  By transfinite induction on `ξ`: the
base case `λ_0 = ω` is unconditional (`ModelExpansion.instSubsingletonOmega`); the successor step
is next-block uniqueness, applied to the reductions, which are equal by the induction hypothesis;
the limit step is unconditional, by separation of realizations at a limit block stage
(`Realization.eq_of_forall_reduce_eq`). -/
theorem ModelExpansion.subsingleton (hu : Expansion.NextBlockUniqueness.{w}) {ξ : Ordinal.{0}}
    (hξ : ξ < ω₁) : Subsingleton (ModelExpansion M (blockStage ξ)) := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [blockStage_zero]
    infer_instance
  | add_one ξ ih =>
    have hξ' : ξ < ω₁ := (Order.lt_add_one_iff.mpr le_rfl).trans hξ
    have := ih hξ'
    exact ⟨fun e e' ↦ ModelExpansion.eq_of_reduceBlock_eq hu hξ' (Subsingleton.elim _ _)⟩
  | limit δ hδ ih =>
    refine ⟨fun e e' ↦ Subtype.ext (Realization.eq_of_forall_reduce_eq hδ fun ζ hζ ↦ ?_)⟩
    have := ih ζ hζ (hζ.trans hξ)
    exact congrArg Subtype.val (Subsingleton.elim (e.reduceBlock hζ.le) (e'.reduceBlock hζ.le))

/-- **Literal uniqueness of a terminal expansion**, given next-block uniqueness: every model
expansion of the same base is a reduction of a terminal expansion at a countable index.
The carrier may lie in any universe and need not be countable. -/
theorem ModelExpansion.exists_le_reduceBlock_eq_of_isTerminalAt
    (hu : Expansion.NextBlockUniqueness.{w}) {ρ η : Ordinal.{0}} (hρ : ρ < ω₁)
    (f : ModelExpansion M (blockStage ρ)) (hf : f.1.IsTerminalAt ρ)
    (e : ModelExpansion M (blockStage η)) : ∃ h : η ≤ ρ, f.reduceBlock h = e := by
  have hle : η ≤ ρ := le_of_not_gt fun hlt ↦ by
    let e' := e.reduceBlock (Order.add_one_le_of_lt hlt)
    exact hf e'.1 e'.2.isModel (congrArg Subtype.val
      ((ModelExpansion.subsingleton hu hρ).elim (e'.reduceBlock (Order.le_succ ρ)) f))
  exact ⟨hle, (ModelExpansion.subsingleton hu (hle.trans_lt hρ)).elim _ _⟩

/-- **Coherence from uniqueness**, given next-block uniqueness: for `ζ ≤ ξ < ω₁`, the reduction
to `λ_ζ` of any model expansion to `λ_ξ` is the given model expansion to `λ_ζ`. -/
theorem ModelExpansion.reduceBlock_eq (hu : Expansion.NextBlockUniqueness.{w})
    {ζ ξ : Ordinal.{0}} (hξ : ξ < ω₁) (h : ζ ≤ ξ) (e : ModelExpansion M (blockStage ξ))
    (e' : ModelExpansion M (blockStage ζ)) : e.reduceBlock h = e' :=
  (ModelExpansion.subsingleton hu (h.trans_lt hξ)).elim _ _

/-- **Limit existence**, given next-block uniqueness: for a nonzero limit `δ < ω₁`, a base
structure with a model expansion to every block stage `λ_ξ`, `ξ < δ`, has a model expansion to
`λ_δ`.  Any choice of the expansions below `δ` is coherent, by uniqueness
(`ModelExpansion.reduceBlock_eq`), so coherence is derived, not assumed; the coherent family glues
to a model expansion at `λ_δ` (`ModelExpansion.nonempty_of_coherent`). -/
theorem ModelExpansion.nonempty_of_forall_lt (hu : Expansion.NextBlockUniqueness.{w})
    {δ : Ordinal.{0}} (hδ : Order.IsSuccLimit δ) (hδω : δ < ω₁)
    (h : ∀ ξ < δ, Nonempty (ModelExpansion M (blockStage ξ))) :
    Nonempty (ModelExpansion M (blockStage δ)) :=
  ModelExpansion.nonempty_of_coherent hδ (fun ξ hξ ↦ (h ξ hξ).some)
    fun _ _ _ hξ hle ↦ ModelExpansion.reduceBlock_eq hu (hξ.trans hδω) hle _ _

end ModelExpansion

namespace Expansion

/-- **The limit clause of the expansion domains**, given next-block uniqueness: at a nonzero limit
`l < ω₁`, the expansion domain at `l` contains the intersection of the earlier ones.  For a class
in the intersection, one fixed code has a model expansion to every `λ_ξ`, `ξ < l`
(`mem_expansionDomain_iff`), hence one to `λ_l` (`ModelExpansion.nonempty_of_forall_lt`).  The
reverse inclusion is the downward closure (`expansionDomain_antitone`). -/
theorem biInter_expansionDomain_subset (hu : NextBlockUniqueness.{0}) {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) (hlω : l < ω₁) :
    (⋂ ξ < l, expansionDomain ξ) ⊆ expansionDomain l := by
  intro q hq
  induction q using Quotient.inductionOn with
  | h c =>
    simp only [Set.mem_iInter] at hq
    let := c.1.toStructure
    exact (mem_expansionDomain_iff c).mpr (ModelExpansion.nonempty_of_forall_lt hu hl hlω
      fun ξ hξ ↦ (mem_expansionDomain_iff c).mp (hq ξ hξ))

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Expansion.UniquenessOfForcing
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Normalization
-- import VaughtConjecture.Expansion.Agreement
-- import VaughtConjecture.Expansion.Uniqueness

/-!
# Next-block uniqueness from finite-cut receiving and forcing donors

Roadmap, Layer 5 (coherent countable-limit expansions, through condition 1 of the reduction of
the main theorem to expansion domains), with Layer 4, output 2 of higher-stage reconstruction
(normalization); semantic contract, items 5, 9 and 12.

Next-block uniqueness of models (`Expansion.NextBlockUniqueness`) is the hypothesis of the
successor step of uniqueness of model expansions (`ModelExpansion.subsingleton`).  Here it is
derived from two statements, both still to be proved:
* (R1) of the table of Layer 3, finite-cut receiving of models at countable limit stages
  (`Expansion.FiniteCutReceiving`), which gives finite-extension receiving of models
  (`Expansion.FiniteCutReceiving.finiteExtensionReceiving`);
* forcing donors (`ForcingDonors ξ`, in `VaughtConjecture.Continuation.Normalization`) at every
  countable block index `ξ`, a finite statement about legal stage types with no realization.

**The argument.**  Two models at `λ_{ξ+1}`, `ξ < ω₁`, with equal reductions to `λ_ξ` are exactly
consistent and have legal types; since `λ_{ξ+1}` is a countable limit stage
(`isSuccLimit_blockStage`, `blockStage_lt_omega_one`), finite-extension receiving of models
applies to both.  Determination by the reduction (`Realization.eq_of_reduce_eq_of_forcingDonors`,
which carries no hypothesis on the stage beyond `λ_{ξ+1} = λ_ξ + ω` and asks for forcing donors at
`ξ` only) then gives equality.  The countability `ξ < ω₁` is the binder of
`NextBlockUniqueness`; it is used only to apply receiving at `λ_{ξ+1}` and to select the forcing
donors at `ξ`.

**Not assumed and not claimed.**  No uniqueness or coherence of expansions is assumed: both are
derived (`ModelExpansion.subsingleton`, `ModelExpansion.reduceBlock_eq`).  Neither (R1) nor
forcing donors is proved here, so next-block uniqueness remains conditional on both.  Block
determination (`CoverThresholds.Determines`, of the quantitative reconstruction pathway) is not
used.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe w

namespace VaughtConjecture

open Ordinal

namespace Expansion

/-- **Determination of models at a block stage by their reduction**, conditional on finite-extension
receiving of models (from (R1), still to be proved) and on forcing donors at `ξ` (compiled in this
repository (theorem named) at every block index, `forcingDonors_blockStage`): two models at
`λ_{ξ+1}`, `ξ < ω₁`, with equal reductions to `λ_ξ` are equal.  Receiving applies at `λ_{ξ+1}`, a
countable limit stage. -/
theorem FiniteExtensionReceiving.eq_of_reduce_eq_of_forcingDonors
    (hrec : FiniteExtensionReceiving.{w}) {ξ : Ordinal.{0}} (hF : ForcingDonors.{0} ξ)
    (hξ : ξ < ω₁) {M : Type w} {R R' : Realization.{0, w} (blockStage (ξ + 1)) M}
    (hR : R.IsModel) (hR' : R'.IsModel)
    (h : R.reduce (isSuccPrelimit_blockStage ξ) = R'.reduce (isSuccPrelimit_blockStage ξ)) :
    R = R' :=
  have hα := isSuccLimit_blockStage (ξ + 1)
  have hαω := blockStage_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)
  Realization.eq_of_reduce_eq_of_forcingDonors hF hR.isConsistent hR'.isConsistent
    hR.hasLegalTypes hR'.hasLegalTypes (hrec.receive hα hαω R hR) (hrec.receive hα hαω R' hR') h

/-- **Next-block uniqueness from finite-cut receiving and forcing donors**: (R1) of the table of
Layer 3 (`hrec`, still to be proved) and forcing donors at every countable block index (`hF`;
compiled in this repository (theorem named), `forcingDonors_blockStage`) give next-block uniqueness
of models on the carriers in the universe `w`. -/
theorem NextBlockUniqueness.of_forcingDonors (hrec : FiniteCutReceiving.{w})
    (hF : ∀ ξ < ω₁, ForcingDonors.{0} ξ) : NextBlockUniqueness.{w} :=
  ⟨fun hξ _ _ hR hR' h ↦
    hrec.finiteExtensionReceiving.eq_of_reduce_eq_of_forcingDonors (hF _ hξ) hξ hR hR' h⟩

end Expansion

end VaughtConjecture

end

-- VaughtConjecture.Realization.ReceivingLimit
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Realization.Limit
-- import VaughtConjecture.Realization.Receiving

/-!
# Receiving at a limit block stage

Roadmap, Layer 3 (receiving for finite extensions) and Layer 2 (reduction of models); semantic
contract, item 12 (receiving one permitted cutoff at a time).

**The class of receiving models.**  A **receiving model** (`Realization.IsReceivingModel`) is a
model with the finite-cut receiving property.  At a stage `α`, the receiving models form an
auxiliary class `𝒞_α`, in which receiving is a clause of the class and not a theorem about all
models; finite-cut receiving of every model, (R1) of the table of Layer 3, is not claimed here.

**Recovery on the same carrier** (`StageType.reduce_mem_receivingFamily_reduce_iff`,
`Realization.realizesOver_receivingFamily_reduce_iff`).  For a cutoff `c ≤ β`, a stage type `q` is
in the receiving family of `d` at `c` exactly when its reduction to `β` is in the receiving family
of the reduction of `d`: reduction keeps the scheme and does not change the observation at a cap
`c ≤ β` (`Label.min_reduce_of_le`).  So a realization realizes, over a tuple, a member of the
receiving family of `d` at `c` exactly when its stage reduction to `β` realizes a member of the
receiving family of the reduction of `d` at `c`, with the same new point: the actual type of the
received tuple is the type whose reduction was received.  No clause of a model is used.

**The receiving-limit lemma** (`Realization.hasFiniteCutReceiving_of_forall_reduce_blockStage`).
Let `η` be a limit and `R` a realization at the block stage `λ_η`.  If the stage reduction of `R`
to every earlier block stage `λ_ξ`, `ξ < η`, has the finite-cut receiving property, then so does
`R`.  Given an occurrence `x`, a coface `d` of its type, and a permitted cutoff `c < λ_η`: some
earlier block stage `λ_ξ` lies above `c` (`Label.exists_lt_blockStage_of_lt`), and `ξ` depends on
`c` only; the reduction of `d` is a coface of the reduction of the type of `x`
(`StageType.reduce_mem_cofaces`), and `c` is a permitted cutoff at `λ_ξ`; receiving in the
reduction gives a new point, and recovery on the same carrier gives the requested agreement of the
actual type below `c`.  The general form (`Realization.HasFiniteCutReceiving.of_forall_reduce`)
asks, for each permitted cutoff, for one stage `β` that is zero or a limit, above the cutoff, at
which the reduction receives.

*Which earlier reductions.*  Stage reduction is defined only to stages that are zero or a limit,
and the nonzero ones are exactly the block stages (`exists_blockStage_eq_of_isSuccLimit`); at
stage `0` there is no permitted cutoff.  So "every earlier block stage" and "every earlier stage
that is zero or a limit" are the same hypothesis, and the block-stage form is the one the limit
step of a recursion over block stages meets.  At a successor index `η + 1` the lemma has no
analogue: a cutoff `λ_η + k` lies below no block stage below `λ_{η+1}`, so receiving at those
cutoffs is not inherited from any reduction; it belongs to the continuation step.

*No consistency, covering or modelhood* is used by the receiving-limit lemma: the recovery of
the actual occurrence is by the definition of the stage reduction of a realization.

**Converse and characterization**
(`Realization.hasFiniteCutReceiving_iff_forall_reduce_blockStage`).  Conversely receiving
descends to the earlier block stages (`HasFiniteCutReceiving.reduce`), so at a limit block stage
receiving is exactly receiving of every earlier reduction, and likewise for receiving models
(`Realization.isReceivingModel_iff_forall_reduce`).  The glued realization of a coherent family
of receiving models is a receiving model (`Realization.IsReceivingModel.glue`).

**Status.**  The receiving-limit lemma, its converse, and the limit step for receiving models are
proved here.  Receiving at a successor block stage is not inherited from reductions; the
continuation of a receiving model, which must conclude receiving as well as modelhood, is stated
in `VaughtConjecture.Expansion.ReceivingModels` (`Expansion.ReceivingContinuationCriterion`).
Existence of receiving models is not treated.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Label

/-! ### Recovery of the receiving family along stage reduction -/

namespace StageType

variable {β : Ordinal.{u}} {α : Ordinal.{u}} {n : ℕ}

/-- **Receiving families and stage reduction**: for a cutoff `c ≤ β`, the reduction of `q` to `β`
is in the receiving family of the reduction of `d` at `c` exactly when `q` is in the receiving
family of `d` at `c`.  Reduction keeps the scheme and the observation at a cap at most `β`. -/
theorem reduce_mem_receivingFamily_reduce_iff (hβ : Order.IsSuccPrelimit β)
    {d q : StageType.{u} α n} {c : Label.{u}} (hc : c ≤ β) :
    q.reduce hβ ∈ receivingFamily (d.reduce hβ) c ↔ q ∈ receivingFamily d c := by
  refine and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_)
  -- the labels of a reduction are the reduced labels (`StageType.reduce_label`)
  change min (Label.reduce β (q.label i)) c = min (Label.reduce β (d.label j)) c ↔ _
  exact min_reduce_eq_min_reduce_iff hc

end StageType

namespace Realization

variable {α β : Ordinal.{u}} {M : Type v} {n : ℕ}

/-- **Receiving recovers on the same carrier**: for a cutoff `c ≤ β`, the stage reduction of `R`
to `β` realizes over `t` a member of the receiving family of the reduction of `d` at `c` exactly
when `R` realizes over `t` a member of the receiving family of `d` at `c`.  The new point is the
same; its actual type is the type whose reduction is received. -/
theorem realizesOver_receivingFamily_reduce_iff {R : Realization.{u, v} α M}
    (hβ : Order.IsSuccPrelimit β) {t : Fin n ↪ M} {d : StageType.{u} α (n + 1)}
    {c : Label.{u}} (hc : c ≤ β) :
    (R.reduce hβ).RealizesOver t (StageType.receivingFamily (d.reduce hβ) c) ↔
      R.RealizesOver t (StageType.receivingFamily d c) :=
  ⟨fun h ↦ h.of_reduce hβ fun _ hq ↦ (StageType.reduce_mem_receivingFamily_reduce_iff hβ hc).mp hq,
    fun h ↦ h.reduce hβ fun _ hq ↦ (StageType.reduce_mem_receivingFamily_reduce_iff hβ hc).mpr hq⟩

/-- **Receiving from reductions above each cutoff**: if, for every permitted cutoff `c` at `α`,
some stage `β` that is zero or a limit and above `c` has a stage reduction of `R` with the
finite-cut receiving property, then `R` has it.  The donor and the occurrence are reduced to the
stage chosen for the cutoff, received there at `c`, and recovered on the same carrier
(`realizesOver_receivingFamily_reduce_iff`). -/
theorem HasFiniteCutReceiving.of_forall_reduce {R : Realization.{u, v} α M}
    (h : ∀ c : Label.{u}, IsPermittedCutoff α c → ∃ (β : Ordinal.{u})
      (hβ : Order.IsSuccPrelimit β), c < β ∧ (R.reduce hβ).HasFiniteCutReceiving) :
    R.HasFiniteCutReceiving := by
  intro x d hd c hc
  obtain ⟨β, hβ, hcβ, hrec⟩ := h c hc
  exact (realizesOver_receivingFamily_reduce_iff hβ hcβ.le).mp
    (hrec (x.reduce hβ) (d.reduce hβ) (StageType.reduce_mem_cofaces hβ hd) c ⟨hc.1, hcβ⟩)

/-! ### The receiving-limit lemma -/

variable {η : Ordinal.{u}}

/-- **The receiving-limit lemma**: at a limit block stage `λ_η`, a realization whose stage
reduction to every earlier block stage `λ_ξ`, `ξ < η`, has the finite-cut receiving property has
it.  For a permitted cutoff `c < λ_η`, the earlier block stage is any `λ_ξ > c`
(`Label.exists_lt_blockStage_of_lt`); it depends on `c` only.  No clause of a model is used. -/
theorem hasFiniteCutReceiving_of_forall_reduce_blockStage (hη : Order.IsSuccLimit η)
    {R : Realization.{u, v} (blockStage η) M}
    (h : ∀ ξ < η, (R.reduce (isSuccPrelimit_blockStage ξ)).HasFiniteCutReceiving) :
    R.HasFiniteCutReceiving :=
  HasFiniteCutReceiving.of_forall_reduce fun _ hc ↦
    let ⟨ξ, hξ, hcξ⟩ := Label.exists_lt_blockStage_of_lt hη hc.2
    ⟨_, isSuccPrelimit_blockStage ξ, hcξ, h ξ hξ⟩

/-- **Receiving at a limit block stage is receiving of the earlier reductions**: a realization at
`λ_η`, for a limit `η`, has the finite-cut receiving property exactly when its stage reduction to
every earlier block stage has it.  The forward direction is the descent of receiving
(`HasFiniteCutReceiving.reduce`). -/
theorem hasFiniteCutReceiving_iff_forall_reduce_blockStage (hη : Order.IsSuccLimit η)
    {R : Realization.{u, v} (blockStage η) M} :
    R.HasFiniteCutReceiving ↔
      ∀ ξ < η, (R.reduce (isSuccPrelimit_blockStage ξ)).HasFiniteCutReceiving :=
  ⟨fun h _ hξ ↦ h.reduce (isSuccPrelimit_blockStage η) _ (blockStage_strictMono hξ).le,
    hasFiniteCutReceiving_of_forall_reduce_blockStage hη⟩

/-! ### Receiving models -/

variable (R : Realization.{u, v} α M) in
/-- A **receiving model**: a model with the finite-cut receiving property.  The receiving models
at a stage form the auxiliary class `𝒞_α`. -/
def IsReceivingModel : Prop :=
  R.IsModel ∧ R.HasFiniteCutReceiving

/-- **Stage reduction of a receiving model**: the reduction of a receiving model at a stage that
is zero or a limit to a smaller limit stage is a receiving model (`IsModel.reduce`,
`HasFiniteCutReceiving.reduce`). -/
theorem IsReceivingModel.reduce {R : Realization.{u, v} α M} (hR : R.IsReceivingModel)
    (hα : Order.IsSuccPrelimit α) (hβ : Order.IsSuccLimit β) (hβα : β ≤ α) :
    (R.reduce hβ.isSuccPrelimit).IsReceivingModel :=
  ⟨hR.1.reduce hα hβ hβα, hR.2.reduce hα hβ.isSuccPrelimit hβα⟩

/-- **Receiving models at a limit block stage**: a realization at `λ_η`, for a limit `η`, is a
receiving model exactly when its stage reduction to every earlier block stage is. -/
theorem isReceivingModel_iff_forall_reduce (hη : Order.IsSuccLimit η)
    {R : Realization.{u, v} (blockStage η) M} :
    R.IsReceivingModel ↔
      ∀ ξ < η, (R.reduce (isSuccPrelimit_blockStage ξ)).IsReceivingModel := by
  rw [IsReceivingModel, isModel_iff_forall_reduce hη,
    hasFiniteCutReceiving_iff_forall_reduce_blockStage hη]
  exact ⟨fun h ξ hξ ↦ ⟨h.1 ξ hξ, h.2 ξ hξ⟩, fun h ↦ ⟨fun ξ hξ ↦ (h ξ hξ).1, fun ξ hξ ↦ (h ξ hξ).2⟩⟩

/-- **Gluing a coherent family of receiving models**: the glued realization of a coherent family
of receiving models below a limit `η` is a receiving model.  Its stage reductions are the members
of the family (`IsCoherentFamily.glue_reduce`). -/
theorem IsReceivingModel.glue {R : ∀ ξ < η, Realization.{u, v} (blockStage ξ) M}
    {hη : Order.IsSuccLimit η} (hc : IsCoherentFamily R)
    (hR : ∀ ξ (hξ : ξ < η), (R ξ hξ).IsReceivingModel) : (glue R hη).IsReceivingModel :=
  (isReceivingModel_iff_forall_reduce hη).mpr fun ξ hξ ↦ hc.glue_reduce hξ ▸ hR ξ hξ

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Expansion.ReceivingModels
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.Continuation
-- import VaughtConjecture.Expansion.UniquenessOfForcing
-- import VaughtConjecture.Realization.ReceivingLimit

/-!
# Uniqueness and continuation for receiving models

Roadmap, Layer 5 (coherent countable-limit expansions) and Layer 4, outputs 3 and 4 of
higher-stage reconstruction, for the auxiliary class `𝒞_α` of receiving models
(`Realization.IsReceivingModel`: models with the finite-cut receiving property); semantic
contract, items 5, 9 and 12.

In the class of receiving models, finite-cut receiving is a clause of the class, so the per-model
theorems that take receiving of the given models as an explicit hypothesis apply by
instantiation, without (R1) of the table of Layer 3.  The interfaces below are new statements
about receiving models, not renamings of the statements about all models: each is compared with
its form for models.

**Next-block uniqueness** (`Expansion.ReceivingNextBlockUniqueness`): two receiving models at
`λ_{ξ+1}`, `ξ < ω₁`, with equal reductions to `λ_ξ` are equal.  It follows from forcing donors
alone (`Expansion.ReceivingNextBlockUniqueness.of_forcingDonors`, by instantiation of
`Realization.eq_of_reduce_eq_of_forcingDonors`, which takes receiving of the two given
realizations); (R1) is not used.  Next-block uniqueness of models gives it
(`Expansion.NextBlockUniqueness.receivingNextBlockUniqueness`); conversely it gives next-block
uniqueness of models given (R1) (`Expansion.ReceivingNextBlockUniqueness.nextBlockUniqueness`).

**Uniqueness of receiving models** (`Realization.IsReceivingModel.eq_of_reduce_zero_eq`,
`ModelExpansion.eq_of_hasFiniteCutReceiving`): given next-block uniqueness of receiving models,
two receiving models at `λ_ξ`, `ξ < ω₁`, with the same reduction to `λ_0 = ω` are equal; so a base
structure has at most one model expansion with finite-cut receiving to each countable block
stage.  The induction is that of `ModelExpansion.subsingleton`, inside the class: the reductions
of a receiving model are receiving models (`Realization.IsReceivingModel.reduce`), so the
successor step stays in the class, and the limit step is separation of realizations.

**Continuation** (`Expansion.ReceivingContinuationCriterion`): a receiving model at `λ_ξ`,
`ξ < ω₁`, not cover-hollow and with top-grade supremum `⊤`, is the reduction of a receiving model
at `λ_{ξ+1}`.  The conclusion is receiving **and** modelhood of the successor; the continuation
criterion for models (`ContinuationCriterion`) concludes modelhood only.  It follows from the
receiving form of (R4) (`Expansion.ReceivingStableCappedReceiving`, (R4) asked only of receiving
models) and the coface instances at the next block stages
(`Expansion.ReceivingContinuationCriterion.of_receivingStableCappedReceiving`): the candidate
receives by the argument of `Realization.hasFiniteCutReceiving_stableCandidate`, and is a model by
the cap-to-model theorem.  (R4) gives its receiving form
(`Expansion.StableCappedReceiving.receivingStableCappedReceiving`); the converse is not claimed.

**Terminality** (`Realization.IsReceivingTerminalAt`): no receiving model at the next block stage
reduces to the realization.  A terminal realization is receiving-terminal
(`Realization.IsTerminalAt.isReceivingTerminalAt`); the converse holds when every model successor
receives (`Realization.isReceivingTerminalAt_iff_isTerminalAt`), in particular under (R1)
(`Realization.isReceivingTerminalAt_iff_isTerminalAt_of_finiteCutReceiving`), and is not claimed
otherwise: "no receiving successor" is not shown to give "no model successor".  Under the receiving
continuation criterion, a receiving-terminal receiving model with top-grade supremum `⊤` is
cover-hollow (`Realization.IsReceivingTerminalAt.isCoverHollow`).

**Status.**  Proved: the statements above, each from the explicit hypotheses named.  Forcing
donors at every block index and the coface instances at every next block stage are compiled in
this repository (theorem named) (`forcingDonors_blockStage`;
`MainTheorem.hasNonemptyCofaceInstances_blockStage_add_one`, from
`StageType.hasApexCoatomExtensions_blockStage`); the statements here keep them as hypotheses
because this module does not import those theorems.  The receiving form of (R4) is still to be
proved.

## Placement

This file belongs to Layer 5 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Ordinal Label StageType

/-! ### Next-block determination of receiving models -/

namespace Realization

section Determination

variable {η : Ordinal.{u}} {M : Type v} {R R' : Realization.{u, v} (blockStage (η + 1)) M}

/-- **Determination of receiving models by their reduction**, conditional on forcing donors at
`η`: two receiving models at `λ_{η+1}` with equal reductions to `λ_η` are equal.  Receiving of the
two models is a clause of the class; (R1) is not used. -/
theorem IsReceivingModel.eq_of_reduce_eq_of_forcingDonors (hF : ForcingDonors.{u} η)
    (hR : R.IsReceivingModel) (hR' : R'.IsReceivingModel)
    (h : R.reduce (isSuccPrelimit_blockStage η) = R'.reduce (isSuccPrelimit_blockStage η)) :
    R = R' :=
  have hα := isSuccPrelimit_blockStage (η + 1)
  Realization.eq_of_reduce_eq_of_forcingDonors hF hR.1.isConsistent hR'.1.isConsistent
    hR.1.hasLegalTypes hR'.1.hasLegalTypes (hR.2.hasFiniteExtensionReceiving hR.1.isConsistent hα)
    (hR'.2.hasFiniteExtensionReceiving hR'.1.isConsistent hα) h

end Determination

end Realization

namespace Expansion

/-- **Next-block uniqueness of receiving models** on the carriers in the universe `w`: two
receiving models at `λ_{ξ+1}`, `ξ < ω₁`, on one carrier, with the same stage reduction to `λ_ξ`,
are equal. -/
structure ReceivingNextBlockUniqueness : Prop where
  /-- Receiving models at `λ_{ξ+1}` with equal reductions to `λ_ξ` are equal. -/
  eq_of_reduce_eq : ∀ {ξ : Ordinal.{0}} {M : Type w}, ξ < ω₁ →
    ∀ R R' : Realization.{0, w} (blockStage (ξ + 1)) M, R.IsReceivingModel →
      R'.IsReceivingModel →
        R.reduce (isSuccPrelimit_blockStage ξ) = R'.reduce (isSuccPrelimit_blockStage ξ) → R = R'

/-- Next-block uniqueness of models gives it for receiving models. -/
theorem NextBlockUniqueness.receivingNextBlockUniqueness (h : NextBlockUniqueness.{w}) :
    ReceivingNextBlockUniqueness.{w} :=
  ⟨fun hξ R R' hR hR' ↦ h.eq_of_reduce_eq hξ R R' hR.1 hR'.1⟩

/-- **Next-block uniqueness of receiving models from forcing donors**: forcing donors at every
countable block index give next-block uniqueness of receiving models.  (R1) is not used. -/
theorem ReceivingNextBlockUniqueness.of_forcingDonors (hF : ∀ ξ < ω₁, ForcingDonors.{0} ξ) :
    ReceivingNextBlockUniqueness.{w} :=
  ⟨fun hξ _ _ hR hR' ↦ hR.eq_of_reduce_eq_of_forcingDonors (hF _ hξ) hR'⟩

/-- **Back to models under (R1)**: next-block uniqueness of receiving models and (R1) give
next-block uniqueness of models, since under (R1) every model at `λ_{ξ+1}` receives. -/
theorem ReceivingNextBlockUniqueness.nextBlockUniqueness (hu : ReceivingNextBlockUniqueness.{w})
    (hrec : FiniteCutReceiving.{w}) : NextBlockUniqueness.{w} :=
  ⟨fun hξ R R' hR hR' ↦
    have hα := isSuccLimit_blockStage (_ + 1)
    have hαω := blockStage_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)
    hu.eq_of_reduce_eq hξ R R' ⟨hR, hrec.receive hα hαω R hR⟩ ⟨hR', hrec.receive hα hαω R' hR'⟩⟩

end Expansion

/-! ### Uniqueness of receiving models -/

namespace Realization

/-- **Uniqueness of receiving models**, given next-block uniqueness of receiving models: two
receiving models at `λ_ξ`, `ξ < ω₁`, on one carrier, with the same reduction to `λ_0` are equal.
By induction on `ξ`: at `0` the reduction to `λ_0` is the identity; at a successor the reductions
to `λ_ξ` are receiving models (`IsReceivingModel.reduce`), equal by the induction hypothesis; at a
limit the reductions to the earlier block stages are equal, and separation applies
(`eq_of_forall_reduce_eq`). -/
theorem IsReceivingModel.eq_of_reduce_zero_eq (hu : Expansion.ReceivingNextBlockUniqueness.{w})
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {M : Type w} {R R' : Realization.{0, w} (blockStage ξ) M}
    (hR : R.IsReceivingModel) (hR' : R'.IsReceivingModel)
    (h : R.reduce (isSuccPrelimit_blockStage 0) = R'.reduce (isSuccPrelimit_blockStage 0)) :
    R = R' := by
  induction ξ using Ordinal.limitRecOn with
  | zero => rwa [reduce_self, reduce_self] at h
  | add_one ξ ih =>
    have hξ' : ξ < ω₁ := (Order.lt_add_one_iff.mpr le_rfl).trans hξ
    have hle : blockStage ξ ≤ blockStage (ξ + 1) := blockStage_mono (Order.le_succ ξ)
    have h0 : blockStage 0 ≤ blockStage ξ := blockStage_mono zero_le
    refine hu.eq_of_reduce_eq hξ' R R' hR hR' (ih hξ'
      (hR.reduce (isSuccPrelimit_blockStage _) (isSuccLimit_blockStage ξ) hle)
      (hR'.reduce (isSuccPrelimit_blockStage _) (isSuccLimit_blockStage ξ) hle) ?_)
    rwa [reduce_reduce _ _ _ h0, reduce_reduce _ _ _ h0]
  | limit δ hδ ih =>
    refine eq_of_forall_reduce_eq hδ fun ζ hζ ↦ ?_
    have hle : blockStage ζ ≤ blockStage δ := blockStage_mono hζ.le
    have h0 : blockStage 0 ≤ blockStage ζ := blockStage_mono zero_le
    refine ih ζ hζ (hζ.trans hξ)
      (hR.reduce (isSuccPrelimit_blockStage _) (isSuccLimit_blockStage ζ) hle)
      (hR'.reduce (isSuccPrelimit_blockStage _) (isSuccLimit_blockStage ζ) hle) ?_
    rwa [reduce_reduce _ _ _ h0, reduce_reduce _ _ _ h0]

end Realization

section ModelExpansion

variable {M : Type w} [baseLanguage.{0}.Structure M]

/-- **Uniqueness of receiving model expansions**, given next-block uniqueness of receiving
models: two model expansions of `M` to `λ_ξ`, `ξ < ω₁`, with the finite-cut receiving property
are equal.  Their reductions to `λ_0 = ω` are expansions there, hence equal
(`ModelExpansion.instSubsingletonOmega`). -/
theorem ModelExpansion.eq_of_hasFiniteCutReceiving
    (hu : Expansion.ReceivingNextBlockUniqueness.{w}) {ξ : Ordinal.{0}} (hξ : ξ < ω₁)
    {e e' : ModelExpansion M (blockStage ξ)} (he : e.1.HasFiniteCutReceiving)
    (he' : e'.1.HasFiniteCutReceiving) : e = e' := by
  have : Subsingleton (ModelExpansion M (blockStage 0)) := by
    rw [blockStage_zero]
    infer_instance
  have h := congrArg Subtype.val
    (Subsingleton.elim (e.reduceBlock (zero_le : 0 ≤ ξ)) (e'.reduceBlock zero_le))
  rw [ModelExpansion.reduceBlock_val, ModelExpansion.reduceBlock_val] at h
  exact Subtype.ext (Realization.IsReceivingModel.eq_of_reduce_zero_eq hu hξ ⟨e.2.isModel, he⟩
    ⟨e'.2.isModel, he'⟩ h)

end ModelExpansion

/-! ### Continuation of receiving models -/

namespace Expansion

/-- **The continuation criterion for receiving models** on the carriers in the universe `w`: a
receiving model at `λ_ξ`, `ξ < ω₁`, that is not cover-hollow and has top-grade supremum `⊤` is the
stage reduction of a receiving model at `λ_{ξ+1}`.  The successor is required to receive, as well
as to be a model. -/
structure ReceivingContinuationCriterion : Prop where
  /-- A receiving model that is not cover-hollow and has unbounded top-grade growth is the
  reduction of a receiving model at the next block stage. -/
  exists_receivingModel ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) :
    ξ < ω₁ → R.IsReceivingModel → ¬ R.IsCoverHollow → R.topGradeSup = ⊤ →
      ∃ R' : Realization.{0, w} (blockStage (ξ + 1)) M, R'.IsReceivingModel ∧
        R'.reduce (isSuccPrelimit_blockStage ξ) = R

/-- **(R4) for receiving models**: the statement of `StableCappedReceiving`, asked only of models
`R` that have the finite-cut receiving property. -/
structure ReceivingStableCappedReceiving : Prop where
  /-- Receiving of the stable candidate of a receiving model over positive roots, capped at every
  `γ < λ_{ξ+1}`. -/
  receive ⦃ξ : Ordinal.{0}⦄ ⦃M : Type w⦄ (R : Realization.{0, w} (blockStage ξ) M) :
    ξ < ω₁ → ∀ hR : R.IsModel, R.HasFiniteCutReceiving → ¬ R.IsCoverHollow →
      R.topGradeSup = ⊤ → ∀ x : (R.stableCandidate hR.isStablyLawful).Occurrence, 0 < x.arity →
        ∀ D ∈ x.type.cofaces, ∀ γ : Ordinal.{0}, γ < blockStage (ξ + 1) →
          ∃ u : Fin (x.arity + 1) ↪ M, Fin.castSuccEmb.trans u = x.tuple ∧
            ∃ Q, (R.stableCandidate hR.isStablyLawful).eval u = some Q ∧
              Q.toScheme = D.toScheme ∧ ∀ (i : Fin Q.card) (j : Fin D.card), (i : ℕ) = j →
                (D.label j ≠ ⊤ → Q.label i = D.label j) ∧
                  (D.label j = ⊤ → (γ : Label.{0}) < Q.label i)

/-- (R4) gives its form for receiving models. -/
theorem StableCappedReceiving.receivingStableCappedReceiving (h : StableCappedReceiving.{w}) :
    ReceivingStableCappedReceiving.{w} :=
  ⟨fun _ _ R hξ hR _ ↦ h.receive R hξ hR⟩

end Expansion

namespace Realization

variable {ξ : Ordinal.{0}} {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}

/-- **Finite-cut receiving of the candidate of a receiving model**, conditional on the receiving
form of (R4): over positive roots by that form at the cutoff `γ`, and over the empty root by the
amalgam over the empty face at `λ_{ξ+1}` (the argument of `hasFiniteCutReceiving_stableCandidate`,
with (R4) asked only of `R`). -/
theorem IsReceivingModel.hasFiniteCutReceiving_stableCandidate (hξ : ξ < ω₁)
    (hR : R.IsReceivingModel) (hnh : ¬ R.IsCoverHollow) (hgrow : R.topGradeSup = ⊤)
    (hR4 : Expansion.ReceivingStableCappedReceiving.{w})
    (hinst : StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    (R.stableCandidate hR.1.isStablyLawful).HasFiniteCutReceiving := by
  refine hasFiniteCutReceiving_of_pos hR.1.nonempty
    (hasLegalTypes_stableCandidate hR.1.hasLegalTypes)
    (isConsistent_stableCandidate hR.1.isConsistent hR.1.isCovering)
    (isCovering_stableCandidate hR.1.isCovering) hinst.exists_amalgam_empty
    fun x hx D hD c hc ↦ ?_
  induction c using Label.recBotCoeTop with
  | bot => exact absurd hc not_isPermittedCutoff_bot
  | top => exact absurd hc not_isPermittedCutoff_top
  | coe γ =>
    obtain ⟨u, hu, Q, hQ, hS, hl⟩ :=
      hR4.receive R hξ hR.1 hR.2 hnh hgrow x hx D hD γ (isPermittedCutoff_coe.mp hc)
    exact ⟨u, hu, Q, mem_receivingFamily_of_capped hS hl, hQ⟩

/-- **The candidate of a receiving model is a receiving model**, conditional on the receiving form
of (R4) and the coface instances at `λ_{ξ+1}`. -/
theorem IsReceivingModel.isReceivingModel_stableCandidate (hξ : ξ < ω₁)
    (hR : R.IsReceivingModel) (hnh : ¬ R.IsCoverHollow) (hgrow : R.topGradeSup = ⊤)
    (hR4 : Expansion.ReceivingStableCappedReceiving.{w})
    (hinst : StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    (R.stableCandidate hR.1.isStablyLawful).IsReceivingModel :=
  have hrec := hR.hasFiniteCutReceiving_stableCandidate hξ hnh hgrow hR4 hinst
  ⟨isModel_stableCandidate_of_hasFiniteCutReceiving hR.1 hinst hrec, hrec⟩

end Realization

namespace Expansion

/-- **The continuation criterion for receiving models from the receiving form of (R4)** and the
coface instances at every `λ_{ξ+1}` with `ξ < ω₁`: the successor is the stable candidate, a
receiving model reducing to the given one. -/
theorem ReceivingContinuationCriterion.of_receivingStableCappedReceiving
    (hR4 : ReceivingStableCappedReceiving.{w})
    (hinst : ∀ ξ < ω₁, StageType.HasNonemptyCofaceInstances.{0} (blockStage (ξ + 1))) :
    ReceivingContinuationCriterion.{w} :=
  ⟨fun _ _ _ hξ hR hnh hgrow ↦
    ⟨_, hR.isReceivingModel_stableCandidate hξ hnh hgrow hR4 (hinst _ hξ),
      Realization.stableCandidate_reduce⟩⟩

/-- **From the criterion for models, under (R1)**: the continuation criterion for models and (R1)
give the criterion for receiving models, since under (R1) the model successor receives. -/
theorem ReceivingContinuationCriterion.of_continuationCriterion
    (hcont : ContinuationCriterion.{w}) (hrec : FiniteCutReceiving.{w}) :
    ReceivingContinuationCriterion.{w} :=
  ⟨fun _ _ R hξ hR hnh hgrow ↦
    let ⟨R', hR', hred⟩ := hcont.exists_model R hξ hR.1 hnh hgrow
    ⟨R', ⟨hR', hrec.receive (isSuccLimit_blockStage _)
      (blockStage_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)) R' hR'⟩, hred⟩⟩

end Expansion

/-! ### Terminality for receiving models -/

namespace Realization

section Terminal

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

variable (ξ R) in
/-- A realization `R` at `λ_ξ` is **receiving-terminal at `ξ`** when no receiving model at the
next block stage on the same carrier has `R` as its stage reduction to `λ_ξ`. -/
def IsReceivingTerminalAt : Prop :=
  ∀ R' : Realization.{u, v} (blockStage (ξ + 1)) M, R'.IsReceivingModel →
    R'.reduce (isSuccPrelimit_blockStage ξ) ≠ R

/-- A terminal realization is receiving-terminal: a receiving successor is a model successor. -/
theorem IsTerminalAt.isReceivingTerminalAt (h : R.IsTerminalAt ξ) : R.IsReceivingTerminalAt ξ :=
  fun R' hR' ↦ h R' hR'.1

/-- **Receiving-terminal is terminal when the model successors receive**: if every model at
`λ_{ξ+1}` reducing to `R` has the finite-cut receiving property, then `R` is receiving-terminal
exactly when it is terminal. -/
theorem isReceivingTerminalAt_iff_isTerminalAt
    (hfid : ∀ R' : Realization.{u, v} (blockStage (ξ + 1)) M, R'.IsModel →
      R'.reduce (isSuccPrelimit_blockStage ξ) = R → R'.HasFiniteCutReceiving) :
    R.IsReceivingTerminalAt ξ ↔ R.IsTerminalAt ξ :=
  ⟨fun h R' hR' hred ↦ h R' ⟨hR', hfid R' hR' hred⟩ hred, IsTerminalAt.isReceivingTerminalAt⟩

end Terminal

/-- Under (R1), receiving-terminal at a countable index is terminal. -/
theorem isReceivingTerminalAt_iff_isTerminalAt_of_finiteCutReceiving
    (hrec : Expansion.FiniteCutReceiving.{w}) {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {M : Type w}
    {R : Realization.{0, w} (blockStage ξ) M} : R.IsReceivingTerminalAt ξ ↔ R.IsTerminalAt ξ :=
  isReceivingTerminalAt_iff_isTerminalAt fun R' hR' _ ↦ hrec.receive (isSuccLimit_blockStage _)
    (blockStage_lt_omega_one ((Cardinal.isSuccLimit_omega 1).succ_lt hξ)) R' hR'

/-- **Receiving-terminal receiving models with unbounded growth are cover-hollow**, under the
continuation criterion for receiving models: otherwise the criterion gives a receiving successor.
-/
theorem IsReceivingTerminalAt.isCoverHollow (hcont : Expansion.ReceivingContinuationCriterion.{w})
    {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {M : Type w} {R : Realization.{0, w} (blockStage ξ) M}
    (ht : R.IsReceivingTerminalAt ξ) (hR : R.IsReceivingModel) (hgrow : R.topGradeSup = ⊤) :
    R.IsCoverHollow :=
  not_not.mp fun hnh ↦
    let ⟨R', hR', hred⟩ := hcont.exists_receivingModel R hξ hR hnh hgrow
    ht R' hR' hred

end Realization

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.Scatteredness
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Descriptive.BFScatteredSentence

/-!
# Thinness from countably many back-and-forth classes at every level

Roadmap, Layer 6 (thinness) and "Reduction to full presentations" (the third conclusion of the
fundamental theorem there); `IMPLEMENTATION.md`, "The full-presentation route" (the scatteredness
form of the thinness composition).

**The statement.**  Let `K` be a set of codes on `ℕ` of structures in a countable relational
language `L`.  If for every `η < ω₁` the codes in `K` fall into only countably many classes of
back-and-forth equivalence at level `η` (the infinitary-logic library's `CodeBFEquiv η`,
restricted to `K`), then `K` contains no nonempty perfect set of pairwise nonisomorphic codes
(`isThinOn_of_countable_bfClasses`).  The hypothesis counts **classes** of the relation restricted
to `K`, not codes: the quotient of `K` by `CodeBFEquiv η` is countable.  For the models of a
sentence `φ` this is `isThinOnNatModels_of_countable_bfClasses`, with the library's
restriction `bfEquivSetoid φ η` of `CodeBFEquiv η` to the codes of models of `φ`; the conclusion
is the library's thinness `φ.IsThinOnNatModels`, the form of
`isThinOnNatModels_of_countable_truth_sides`.  Cf. the scattered sentences of [Mon, §XII.1]
(countably many `≡_α`-classes of models for every `α < ω₁`), recalled in the module docstring of
`VaughtConjecture.MainTheorem.Spectrum`; no comparison of `CodeBFEquiv η` with [Mon]'s `≡_α`
is used or proved here.

**Quotations.**  Both theorems are quotations of InfinitaryLogic (at the pin): the hypothesis of
`isThinOn_of_countable_bfClasses` is, by definition, InfinitaryLogic's
`FirstOrder.Language.BFScattered K`, and the two theorems are its
`FirstOrder.Language.isThinOn_of_bfScattered` (`Descriptive/BFScattered`) and
`FirstOrder.Language.Sentenceω.isThinOnNatModels_of_bfScattered`
(`Descriptive/BFScatteredSentence`).  Their statements here are unchanged.  Neither is more
general than InfinitaryLogic's (the hypotheses and conclusions are the same), so neither is kept
for generality.  InfinitaryLogic's proof: the range of a Cantor antichain in `K` is analytic, so
the library's **uniform back-and-forth separation** (`exists_uniform_bfSeparation`: an analytic
set of nonisomorphic pairs is separated at one level, by boundedness of the analytic family of the
forced back-and-forth trees), applied to the off-diagonal of the range, gives one level `η < ω₁`
at which its distinct points are not back-and-forth equivalent; the class map at `η` then injects
Cantor space into the countable quotient of `K`; and a perfect antichain in the (completely
metrizable) space of codes yields a Cantor antichain.  The level is the one of the library's
theorem, an `Ordinal.{0}` below `Ordinal.omega 1`, with no `Ordinal.lift` and no offset.

**The lemmas on closed antichains.**  The steps of the same argument for a nonempty perfect
pairwise nonisomorphic `P ⊆ K` are kept with their statements:

* the **off-diagonal** `P.offDiag` (Mathlib's `Set.offDiag`), the pairs of distinct points of `P`,
  is analytic when `P` is closed (`analyticSet_offDiag`), and has no isomorphic pair
  (`offDiag_noniso`, a quotation of InfinitaryLogic's
  `FirstOrder.Language.not_structureIso_of_mem_offDiag`);
* one level `η < ω₁` separates the distinct points of a closed antichain
  (`exists_forall_not_codeBFEquiv_of_isClosed`, a quotation of InfinitaryLogic's
  `FirstOrder.Language.exists_forall_not_codeBFEquiv_of_analyticSet`, which separates every
  analytic antichain);
* a nonempty perfect set of codes is uncountable (`not_countable_of_perfect`; the library's
  `Perfect.mk_eq_continuum`, in the Polish space of codes).  InfinitaryLogic states this only in a
  metric space (`Perfect.mk_eq_continuum` assumes `MetricSpace`), and the space of codes carries
  a metric only after a choice of compatible complete metric
  (`TopologicalSpace.upgradeIsCompletelyMetrizable`), so the statement for codes, with no metric
  in it, is kept here.

**Back-and-forth equivalence as a setoid.**  `codeBFEquivSetoid L η` is the library's
`CodeBFEquiv η` on all codes, an equivalence relation by reflexivity, symmetry, and transitivity
of `BFEquiv`; it is InfinitaryLogic's `FirstOrder.Language.codeBFEquivSetoid L η` by definition.
The library's `bfEquivSetoid φ η` is its restriction to the codes of models of `φ`
(`bfEquivSetoid_eq_comap`, true by definition and a quotation of InfinitaryLogic's statement), as
`isoSetoid φ` is the restriction of `structureIsoSetoid L`.

**Scatteredness from countable complements.**  Let `S η` be a set of isomorphism classes of coded
models of `φ` for each level `η`.  If, for every `η < ω₁`, the complement of `S η` is countable and
any two codes whose classes lie in `S η` are back-and-forth equivalent at `η`, then the codes of
models of `φ` are back-and-forth scattered (InfinitaryLogic's `BFScattered (ModelsOf φ)`;
`bfScattered_of_countable_compl`; no countability of the language is used).  The proof is
InfinitaryLogic's `bfScattered_of_countable_bfObservations` for the observation at `η` sending a
code to `none` when its class lies in `S η` and to `some` of its class otherwise: its realized
values are `none` and the countably many classes outside `S η`; equal observations `none` give
back-and-forth equivalence by the hypothesis on `S η`, and equal observations `some q` give
isomorphic codes, which are back-and-forth equivalent at every level (InfinitaryLogic's
`isoSetoid_refines_bfEquivSetoid`).  It is applied to the expansion domains of the density
sentence in `VaughtConjecture.MainTheorem.ScatteredDomains`.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.

## References

Scattered sentences are [Mon, §XII.1], for A. Montalbán, *Computable Structure Theory: Beyond
the arithmetic* (draft, 22 April 2025).  The boundedness of analytic families of well-founded
trees behind `exists_uniform_bfSeparation` is [MarDST, Corollary 5.16], for D. Marker,
*Descriptive Set Theory* (lecture notes, Math 512).
-/

universe u v

namespace VaughtConjecture.MainTheorem

open FirstOrder Language Cardinal Set MeasureTheory

variable {L : Language.{u, v}} [L.IsRelational]

/-! ### Back-and-forth equivalence of codes as a setoid -/

variable (L) in
/-- **Back-and-forth equivalence at level `α`** on all codes on `ℕ`: the library's
`CodeBFEquiv α`, an equivalence relation.  By definition the library's
`FirstOrder.Language.codeBFEquivSetoid L α`. -/
def codeBFEquivSetoid (α : Ordinal.{0}) : Setoid (StructureSpace L) :=
  FirstOrder.Language.codeBFEquivSetoid L α

/-- The library's back-and-forth setoid on the codes of models of `φ` is the restriction of
`codeBFEquivSetoid L α`.  A quotation of InfinitaryLogic's
`FirstOrder.Language.bfEquivSetoid_eq_comap` (at the pin). -/
theorem bfEquivSetoid_eq_comap (φ : L.Sentenceω) (α : Ordinal.{0}) :
    bfEquivSetoid φ α = (codeBFEquivSetoid L α).comap (Subtype.val : ModelsOf φ → _) :=
  FirstOrder.Language.bfEquivSetoid_eq_comap φ α

/-! ### The off-diagonal of a set of codes -/

omit [L.IsRelational] in
/-- **The off-diagonal of a closed set of codes is analytic**: a closed set is Borel, hence
analytic in the Polish space of codes, and the off-diagonal of an analytic set in a Hausdorff space
is analytic (InfinitaryLogic's `MeasureTheory.AnalyticSet.offDiag`, at the pin). -/
theorem analyticSet_offDiag [Countable (Σ l, L.Relations l)] {P : Set (StructureSpace L)}
    (hP : IsClosed P) : AnalyticSet P.offDiag :=
  hP.measurableSet.analyticSet.offDiag

/-- **The off-diagonal of a pairwise nonisomorphic set of codes has no isomorphic pair.**  The
hypothesis is pairwise nonisomorphism in the form of the library's `HasPerfectAntichainOn`.  A
quotation of InfinitaryLogic's `FirstOrder.Language.not_structureIso_of_mem_offDiag` (at the
pin). -/
theorem offDiag_noniso {P : Set (StructureSpace L)}
    (hP : ∀ x ∈ P, ∀ y ∈ P, (structureIsoSetoid L).r x y → x = y) :
    ∀ p ∈ P.offDiag, ¬ (structureIsoSetoid L).r p.1 p.2 :=
  not_structureIso_of_mem_offDiag hP

/-! ### Back-and-forth scatteredness from countable complements -/

open Classical in
/-- **Back-and-forth scatteredness from cocountable sets of back-and-forth equivalent classes**:
if for every `η < ω₁` the set `S η` of classes of coded models of `φ` has countable complement and
any two codes with classes in `S η` are back-and-forth equivalent at `η`, then the codes of models
of `φ` are back-and-forth scattered (InfinitaryLogic's `BFScattered`).  By InfinitaryLogic's
`bfScattered_of_countable_bfObservations`, with the observation at `η` that forgets the class of a
code exactly when it lies in `S η`. -/
theorem bfScattered_of_countable_compl {φ : L.Sentenceω}
    (S : Ordinal.{0} → Set (Quotient (isoSetoid φ)))
    (hS : ∀ η < Ordinal.omega 1, (S η)ᶜ.Countable)
    (hbf : ∀ η < Ordinal.omega 1, ∀ c d : ModelsOf φ, Quotient.mk _ c ∈ S η →
      Quotient.mk _ d ∈ S η → CodeBFEquiv η c.1 d.1) :
    BFScattered (ModelsOf φ) := by
  refine bfScattered_of_countable_bfObservations (ModelsOf φ)
    (fun η c ↦ if Quotient.mk (isoSetoid φ) c ∈ S η then none else some (Quotient.mk _ c))
    (fun η hη ↦ (((hS η hη).image some).insert none).mono ?_) fun η hη c d h ↦ ?_
  · rintro _ ⟨c, rfl⟩
    by_cases hc : Quotient.mk (isoSetoid φ) c ∈ S η
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      exact Or.inr ⟨_, hc, rfl⟩
  · by_cases hc : Quotient.mk (isoSetoid φ) c ∈ S η <;>
      by_cases hd : Quotient.mk (isoSetoid φ) d ∈ S η <;>
      simp only [hc, hd, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
    · exact hbf η hη c d hc hd
    · -- `bfEquivSetoid φ η` is `CodeBFEquiv η` on the underlying codes
      exact codeBFEquivSetoid_r_iff.mp <| (Setoid.comap_rel _ _ c d).mp <|
        FirstOrder.Language.bfEquivSetoid_eq_comap φ η ▸
          isoSetoid_refines_bfEquivSetoid φ η (Quotient.exact h)

/-! ### Thinness -/

variable [Countable (Σ l, L.Relations l)]

omit [L.IsRelational] in
/-- **A nonempty perfect set of codes is uncountable**: it has the cardinality of the continuum
(the library's `Perfect.mk_eq_continuum`), in the Polish space of codes.  Kept here because
InfinitaryLogic's `Perfect.mk_eq_continuum` assumes a metric space, and the space of codes gets
one only after a choice of compatible complete metric
(`TopologicalSpace.upgradeIsCompletelyMetrizable`), made inside the proof; the statement has no
metric in it. -/
theorem not_countable_of_perfect {P : Set (StructureSpace L)} (hperf : Perfect P)
    (hne : P.Nonempty) : ¬ P.Countable := by
  -- a complete metric compatible with the topology; `hperf` is unaffected
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (StructureSpace L)
  rw [← le_aleph0_iff_set_countable, hperf.mk_eq_continuum hne, not_le]
  exact aleph0_lt_continuum

/-- **One back-and-forth level separates a closed antichain**: for a closed set `P` of pairwise
nonisomorphic codes, there is `η < ω₁` at which no two distinct points of `P` are
back-and-forth equivalent (the library's `exists_uniform_bfSeparation`, applied to the
off-diagonal).  A quotation of InfinitaryLogic's
`FirstOrder.Language.exists_forall_not_codeBFEquiv_of_analyticSet` (at the pin), which separates
every analytic antichain; a closed set of codes is analytic. -/
theorem exists_forall_not_codeBFEquiv_of_isClosed {P : Set (StructureSpace L)} (hP : IsClosed P)
    (hanti : ∀ x ∈ P, ∀ y ∈ P, (structureIsoSetoid L).r x y → x = y) :
    ∃ η : Ordinal.{0}, η < Ordinal.omega 1 ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ CodeBFEquiv η x y :=
  exists_forall_not_codeBFEquiv_of_analyticSet hP.measurableSet.analyticSet hanti

/-- **Thinness from countably many back-and-forth classes at every level**: if for every
`η < ω₁` the restriction of `CodeBFEquiv η` to a set `K` of codes has countably many classes,
then `K` contains no nonempty perfect set of pairwise nonisomorphic codes.  A quotation of
InfinitaryLogic's `FirstOrder.Language.isThinOn_of_bfScattered` (at the pin): the hypothesis is
`FirstOrder.Language.BFScattered K`, by definition. -/
theorem isThinOn_of_countable_bfClasses {K : Set (StructureSpace L)}
    (hK : ∀ η : Ordinal.{0}, η < Ordinal.omega 1 →
      Countable (Quotient ((codeBFEquivSetoid L η).comap (Subtype.val : K → _)))) :
    IsThinOn (structureIsoSetoid L) K :=
  isThinOn_of_bfScattered hK

/-- **Thinness of a sentence from countably many back-and-forth classes at every level**: if for
every `η < ω₁` the codes of models of `φ` fall into countably many classes of back-and-forth
equivalence at level `η` (the library's `bfEquivSetoid φ η`), then `φ` is thin on its coded
models.  A quotation of InfinitaryLogic's
`FirstOrder.Language.Sentenceω.isThinOnNatModels_of_bfScattered` (at the pin). -/
theorem isThinOnNatModels_of_countable_bfClasses {φ : L.Sentenceω}
    (h : ∀ η : Ordinal.{0}, η < Ordinal.omega 1 → Countable (Quotient (bfEquivSetoid φ η))) :
    φ.IsThinOnNatModels :=
  Sentenceω.isThinOnNatModels_of_bfScattered h

end VaughtConjecture.MainTheorem

end

-- VaughtConjecture.Counting.Filtration
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.OrdinalCountability

/-!
# Filtrations of a class space by countable-loss domains

Roadmap, Layer 0, "Counting and observation", and the counting theorem of Layer 6 via Scott
separation.
A `Filtration X` on a type `X` of isomorphism classes is a family of domains `D ξ ⊆ X` indexed by
the ordinals, of which only the stages `ξ < ω₁` carry information, with

* `D 0 = univ`, `D` antitone, and continuity at limit stages below `ω₁`;
* countable successor losses `D ξ \ D (ξ + 1)` for `ξ < ω₁`;
* cofinally many nonempty successor losses below `ω₁`;
* `D ξ = ∅` for `ω₁ ≤ ξ`, so no data is carried at or above `ω₁` and two filtrations agreeing
  below `ω₁` are equal (`Filtration.ext`).

The **persistent core** `Filtration.core` is `⋂ ξ < ω₁, D ξ`.  Countable complements
(`Filtration.compl_countable`) are InfinitaryLogic's `InfinitaryLogic.compl_countable_of_loss`,
not restated.  The counting theorems are in `VaughtConjecture.Counting.Separation`.

Cf. the proof of [Mon, Lemma XII.8]: for a scattered, minimally unbounded sentence
[Mon, Definition XII.4], the unique unbounded `≡_β`-classes of its models, `β < ω₁`, decrease
and are continuous at limits.  No back-and-forth relation is used here.

## The filtration by a rank

A **rank** on `X` is a map `r : X → Ordinal.{0}` into the countable ordinals (`r x < ω₁`) whose
fibres `{x | r x = α}` over the countable ordinals `α < ω₁` are countable (the form of
InfinitaryLogic's `InfinitaryLogic.countable_iff_rank_bounded`).  Its **tails**
`InfinitaryLogic.rankTail r η = {x | η ≤ r x}` form a filtration (`Filtration.ofRank`) exactly
when `X` is uncountable:

* the tail at `0` is everything, the tails decrease, and they are continuous at limits because
  the condition `η ≤ r x` is closed under suprema of `η`; the loss at `η` is the fibre over `η`
  (`Filtration.sdiff_domain_ofRank`), hence countable;
* every tail at a stage `≥ ω₁` is empty, and so is the persistent core
  (`Filtration.core_ofRank`): every class leaves the tail just above its rank;
* nonempty losses occur cofinally below `ω₁` exactly when the ranks are unbounded below `ω₁`,
  that is, exactly when `X` is uncountable (InfinitaryLogic's
  `InfinitaryLogic.countable_iff_rank_bounded`, and `InfinitaryLogic.rankTail_cofinal_losses_iff`
  in the form of the losses).  Uncountability is the only hypothesis of `Filtration.ofRank` beyond
  the rank itself.

The complement of the tail at a countable stage, the classes of smaller rank, is countable with
no hypothesis on `X` (InfinitaryLogic's `InfinitaryLogic.countable_of_forall_rank_lt`).

A **countable cover** `Q α` (`α < ω₁`) of `X` by countable sets gives a rank, the **least level**
`leastLevel Q x`, the least `α < ω₁` with `x ∈ Q α`; its fibres lie in the sets `Q α`, and the
tail at `η` is the set of classes in no `Q α` with `α < η`
(`Filtration.domain_ofCountableCover`).  The resulting filtration is
`Filtration.ofCountableCover`.  The bound `#X ≤ ℵ₁` for a rank, and for a countable cover, is in
`VaughtConjecture.Counting.Separation`.

## InfinitaryLogic's rank tails and least levels

The results about ranks and least levels are proved as quotations of InfinitaryLogic's
`OrdinalCountability` (at the pin), with the statements kept in the form used here.

* `Filtration.ofRank` has domain `InfinitaryLogic.rankTail r`, each field one lemma of
  InfinitaryLogic, so `Filtration.domain_ofRank` holds by definition.
* The fibres are sets here, `{x | r x = α}.Countable`, and subtypes there,
  `Countable {x // r x = α}`; `Set.Countable.to_subtype` converts.
* `leastLevel Q` is by definition InfinitaryLogic's `InfinitaryLogic.leastLevel` of the family
  restricted to levels below `ω₁` (`leastLevel_eq_leastLevel_inter`), and under the cover it is
  InfinitaryLogic's least level of `Q` itself (`leastLevel_eq_leastLevel_of_cover`).
  InfinitaryLogic's is `sInf {α | x ∈ Q α}` with the global cover `(⋃ α < ω₁, Q α) = univ`;
  `leastLevel` is `sInf {α | α < ω₁ ∧ x ∈ Q α}` with the pointwise cover
  `∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α` (`biUnion_lt_omega_one_eq_univ`).  They differ only at a point with
  a level at or above `ω₁` and none below, where `leastLevel` is `0`; `leastLevel` is always below
  `ω₁`.  The examples at the end of this file record the levels at or above `ω₁`, the degenerate
  cases, and the equality of `Filtration.ofCountableCover` with the filtration by
  InfinitaryLogic's least level (by `Filtration.ext`, not by definition).

Kept here, with no counterpart in InfinitaryLogic: the structure `Filtration` and
`Filtration.ext`, `Filtration.core` and `Filtration.mem_core_iff`.  The structure is the
hypothesis of the counting theorem with a countable persistent core
(`Filtration.mk_eq_aleph_one_of_separation` of `VaughtConjecture.Counting.Separation`), which
allows a nonempty core; InfinitaryLogic's `InfinitaryLogic.mk_eq_aleph_one_of_domains` requires
every point to leave some domain.  The restriction `α < ω₁` inside `leastLevel` is kept so that
the least level is below `ω₁` with no hypothesis.

## Indexing

The index is `Ordinal.{0}` with the bound `ξ < ω₁`, and the successor stage is `ξ + 1`.  This
is the form of the hypotheses of `compl_countable_of_loss`, and for ordinals `Order.succ ξ` is
definitionally `ξ + 1`, so `exists_injective_mem_sdiff_succ` of `Counting.Domains` applies
unchanged.  The roadmap sketch `SentenceAgreementDomains` indexes its domains by
`Set.Iio (aleph 1).ord` and assumes countable complements outright; here the complements are
derived from countable losses and limit continuity, and the stages at or above `ω₁` carry no
data: every such domain is empty (`(aleph 1).ord = ω₁` by `Cardinal.ord_aleph`).  Restricting
`domain` to `Set.Iio ω₁` is therefore injective and gives the sketch's `domain` and
`complement_countable` fields; its `homogeneous` and `separates` fields are the hypotheses of
`Filtration.mk_eq_aleph_one_of_separation`.

## References

Scattered sentences are those of [Mon, §XII.1] (countably many `≡_α`-classes for every
`α < ω₁`); minimally unbounded sentences are [Mon, Definition XII.4], and the decreasing unbounded
`≡_β`-classes are in the proof of [Mon, Lemma XII.8], for A. Montalbán, *Computable Structure
Theory: Beyond the arithmetic* (draft, 22 April 2025).
-/

namespace VaughtConjecture.Counting

open Set
open scoped Ordinal

universe u

/-- A **filtration** of a type `X` of classes by domains indexed by the countable ordinals:
`D 0 = univ`, antitone, continuous at limits below `ω₁`, with countable successor losses below
`ω₁` and cofinally many nonempty successor losses below `ω₁`.  The domains at stages `ξ ≥ ω₁`
are empty, so a filtration is determined by its stages below `ω₁`. -/
structure Filtration (X : Type u) where
  /-- The domain at stage `ξ`. -/
  domain : Ordinal.{0} → Set X
  /-- The first domain is everything. -/
  zero : domain 0 = univ
  /-- The domains decrease. -/
  antitone : Antitone domain
  /-- At a limit stage below `ω₁` the domain contains the intersection of the earlier ones. -/
  limit : ∀ l, Order.IsSuccLimit l → l < ω₁ → (⋂ ξ < l, domain ξ) ⊆ domain l
  /-- Each successor loss below `ω₁` is countable. -/
  loss_countable : ∀ ξ, ξ < ω₁ → (domain ξ \ domain (ξ + 1)).Countable
  /-- Nonempty successor losses occur cofinally below `ω₁`. -/
  cofinal_losses : ∀ β, β < ω₁ → ∃ ξ, β ≤ ξ ∧ ξ < ω₁ ∧ (domain ξ \ domain (ξ + 1)).Nonempty
  /-- No data is carried at or above `ω₁`: the domains there are empty. -/
  domain_eq_empty_of_omega_one_le : ∀ ξ, ω₁ ≤ ξ → domain ξ = ∅

namespace Filtration

variable {X : Type u} (F : Filtration X)

/-- Two filtrations agreeing below `ω₁` are equal: at and above `ω₁` both domains are empty. -/
@[ext]
theorem ext {F G : Filtration X} (h : ∀ ξ, ξ < ω₁ → F.domain ξ = G.domain ξ) : F = G := by
  obtain ⟨D, _, _, _, _, _, hD⟩ := F
  obtain ⟨E, _, _, _, _, _, hE⟩ := G
  congr
  funext ξ
  rcases lt_or_ge ξ ω₁ with hξ | hξ
  · exact h ξ hξ
  · rw [hD ξ hξ, hE ξ hξ]

/-- The **persistent core**: the classes lying in every domain below `ω₁`. -/
def core : Set X := ⋂ ξ < ω₁, F.domain ξ

@[simp]
theorem mem_core_iff {x : X} : x ∈ F.core ↔ ∀ ξ, ξ < ω₁ → x ∈ F.domain ξ :=
  mem_iInter₂

/-- Countable losses and limit continuity give countable complements below `ω₁`
(InfinitaryLogic's `compl_countable_of_loss`). -/
theorem compl_countable {β : Ordinal.{0}} (hβ : β < ω₁) : (F.domain β)ᶜ.Countable :=
  InfinitaryLogic.compl_countable_of_loss F.domain F.zero F.loss_countable F.limit β hβ

end Filtration

/-! ### The filtration by a rank -/

section Rank

variable {X : Type u} (r : X → Ordinal.{0})

namespace Filtration

/-- **The filtration by a rank**: for a rank `r` into the countable ordinals with countable
fibres on an uncountable type, the tails `InfinitaryLogic.rankTail r η = {x | η ≤ r x}`.  Each
field is one lemma of InfinitaryLogic's `OrdinalCountability` (at the pin): the loss at `η` is the
fibre over `η` (`rankTail_loss_countable`), continuity at limits is
`rankTail_eq_iInter_of_isSuccLimit`, and uncountability gives the cofinal nonempty losses
(`rankTail_cofinal_losses_iff`). -/
def ofRank (hr : ∀ x, r x < ω₁) (hfib : ∀ α, α < ω₁ → {x | r x = α}.Countable)
    (hX : ¬ Countable X) : Filtration X where
  domain := InfinitaryLogic.rankTail r
  zero := InfinitaryLogic.rankTail_zero r
  antitone := InfinitaryLogic.rankTail_antitone r
  limit _ hl _ := (InfinitaryLogic.rankTail_eq_iInter_of_isSuccLimit r hl).ge
  loss_countable ξ _ :=
    InfinitaryLogic.rankTail_loss_countable r hr (fun α hα ↦ (hfib α hα).to_subtype) ξ
  cofinal_losses :=
    (InfinitaryLogic.rankTail_cofinal_losses_iff r hr fun α hα ↦ (hfib α hα).to_subtype).2 hX
  domain_eq_empty_of_omega_one_le _ h := InfinitaryLogic.rankTail_eq_empty_of_omega1_le r hr h

variable {r} {hr : ∀ x, r x < ω₁} {hfib : ∀ α, α < ω₁ → {x | r x = α}.Countable}
  {hX : ¬ Countable X}

/-- The domain of the filtration by a rank at `η` is the tail `{x | η ≤ r x}`, which is
InfinitaryLogic's `InfinitaryLogic.rankTail r η` by definition. -/
theorem domain_ofRank (η : Ordinal.{0}) : (ofRank r hr hfib hX).domain η = {x | η ≤ r x} :=
  rfl

/-- A class lies in the domain of the filtration by a rank at `η` exactly when its rank is at
least `η`.  A quotation of InfinitaryLogic's `InfinitaryLogic.mem_rankTail` (at the pin). -/
@[simp]
theorem mem_domain_ofRank {η : Ordinal.{0}} {x : X} :
    x ∈ (ofRank r hr hfib hX).domain η ↔ η ≤ r x :=
  InfinitaryLogic.mem_rankTail

/-- The loss of the filtration by a rank at `η` is the fibre over `η`.  A quotation of
InfinitaryLogic's `InfinitaryLogic.rankTail_diff_succ` (at the pin); `Order.succ η` is
definitionally `η + 1`. -/
theorem sdiff_domain_ofRank (η : Ordinal.{0}) :
    (ofRank r hr hfib hX).domain η \ (ofRank r hr hfib hX).domain (η + 1) = {x | r x = η} :=
  InfinitaryLogic.rankTail_diff_succ r η

/-- **The persistent core of the filtration by a rank is empty.**  A quotation of
InfinitaryLogic's `InfinitaryLogic.biInter_rankTail_eq_empty` (at the pin), which needs only the
bound `r x < ω₁`. -/
@[simp]
theorem core_ofRank : (ofRank r hr hfib hX).core = ∅ :=
  InfinitaryLogic.biInter_rankTail_eq_empty r hr

end Filtration

/-! ### The least level of a countable cover -/

variable {r}

/-- The **least level** of `x` in a family `Q α` of sets indexed by the ordinals: the least
`α < ω₁` with `x ∈ Q α` (`0` if there is none).

This is by definition InfinitaryLogic's `InfinitaryLogic.leastLevel` of the family restricted to
levels below `ω₁`, `fun α ↦ {x | α < ω₁ ∧ x ∈ Q α}` (`leastLevel_eq_leastLevel_inter`).  The two
conventions differ as follows.

* InfinitaryLogic's least level is `sInf {α | x ∈ Q α}`, over all ordinals.  Its lemmas assume
  the global cover `(⋃ α < ω₁, Q α) = univ`, except `InfinitaryLogic.leastLevel_le_of_mem` and
  `InfinitaryLogic.leastLevel_mem_of_exists`, which assume none.
* `leastLevel` is `sInf {α | α < ω₁ ∧ x ∈ Q α}`, so it is below `ω₁` with no hypothesis (an
  example at the end of this file), and the lemmas below assume the pointwise cover
  `∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α`, which gives the global one (`biUnion_lt_omega_one_eq_univ`).
* They differ exactly at a point with a level at or above `ω₁` and none below: if
  `Q α = univ` for `ω₁ ≤ α` and `Q α = ∅` below, `leastLevel` is `0` and InfinitaryLogic's is
  `ω₁`.  Under the cover they are equal (`leastLevel_eq_leastLevel_of_cover`), so every lemma below
  with a covering hypothesis is a quotation of InfinitaryLogic's. -/
noncomputable def leastLevel (Q : Ordinal.{0} → Set X) (x : X) : Ordinal.{0} :=
  sInf {α | α < ω₁ ∧ x ∈ Q α}

variable {Q : Ordinal.{0} → Set X}

/-- The least level `leastLevel Q` is InfinitaryLogic's `InfinitaryLogic.leastLevel` of the
family restricted to levels below `ω₁`, by definition. -/
theorem leastLevel_eq_leastLevel_inter (Q : Ordinal.{0} → Set X) :
    leastLevel Q = InfinitaryLogic.leastLevel fun α ↦ {x | α < ω₁ ∧ x ∈ Q α} :=
  rfl

/-- The pointwise cover by the sets `Q α`, `α < ω₁`, is InfinitaryLogic's covering hypothesis
`(⋃ α < ω₁, Q α) = univ`. -/
theorem biUnion_lt_omega_one_eq_univ (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) :
    (⋃ α < ω₁, Q α) = univ :=
  eq_univ_of_forall fun x ↦ (hcover x).elim fun α h ↦ mem_iUnion₂.2 ⟨α, h.1, h.2⟩

/-- For a cover by the sets `Q α` with `α < ω₁`, the least level of `x` is a countable ordinal
`α` with `x ∈ Q α`.  A quotation of InfinitaryLogic's `InfinitaryLogic.leastLevel_mem_of_exists`
(at the pin) for the family restricted to levels below `ω₁`, through the definitional equality
`leastLevel_eq_leastLevel_inter`. -/
theorem leastLevel_lt_and_mem (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) (x : X) :
    leastLevel Q x < ω₁ ∧ x ∈ Q (leastLevel Q x) :=
  InfinitaryLogic.leastLevel_mem_of_exists (Q := fun α ↦ {x | α < ω₁ ∧ x ∈ Q α}) (hcover x)

/-- The least level of `x` is at most every level of a set `Q α` containing `x`.  For `α < ω₁`
this is a quotation of InfinitaryLogic's `InfinitaryLogic.leastLevel_le_of_mem` (at the pin) for
the family restricted to levels below `ω₁`, through the definitional equality
`leastLevel_eq_leastLevel_inter`; for `ω₁ ≤ α` it holds because the least level is below `ω₁`
with no hypothesis. -/
theorem leastLevel_le {α : Ordinal.{0}} {x : X} (hx : x ∈ Q α) : leastLevel Q x ≤ α := by
  rcases lt_or_ge α ω₁ with hα | hα
  · exact InfinitaryLogic.leastLevel_le_of_mem (Q := fun α ↦ {x | α < ω₁ ∧ x ∈ Q α}) ⟨hα, hx⟩
  · refine le_trans ?_ hα
    rcases {α | α < ω₁ ∧ x ∈ Q α}.eq_empty_or_nonempty with h | h
    · rw [leastLevel, h, Ordinal.sInf_empty]
      exact zero_le
    · exact (csInf_mem h).1.le

/-- **The least level is InfinitaryLogic's under the cover.**  For a cover by the sets `Q α` with
`α < ω₁`, `leastLevel Q` is InfinitaryLogic's `InfinitaryLogic.leastLevel Q`: each is at most the
other, by `InfinitaryLogic.leastLevel_le_of_mem` and `leastLevel_le`. -/
theorem leastLevel_eq_leastLevel_of_cover (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) :
    leastLevel Q = InfinitaryLogic.leastLevel Q :=
  have hU := biUnion_lt_omega_one_eq_univ hcover
  funext fun x ↦ le_antisymm
    (leastLevel_le (InfinitaryLogic.leastLevel_mem Q hU x))
    (InfinitaryLogic.leastLevel_le_of_mem (leastLevel_lt_and_mem hcover x).2)

/-- For a cover by countable sets `Q α` with `α < ω₁`, the fibres of the least level over the
countable ordinals are countable: the fibre over `α` lies in `Q α`.  A quotation of
InfinitaryLogic's `InfinitaryLogic.setOf_leastLevel_eq_subset` (at the pin), through
`leastLevel_eq_leastLevel_of_cover`. -/
theorem countable_setOf_leastLevel_eq (hQ : ∀ α, α < ω₁ → (Q α).Countable)
    (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) (α : Ordinal.{0}) (hα : α < ω₁) :
    {x | leastLevel Q x = α}.Countable := by
  rw [leastLevel_eq_leastLevel_of_cover hcover]
  exact (hQ α hα).mono
    (InfinitaryLogic.setOf_leastLevel_eq_subset Q (biUnion_lt_omega_one_eq_univ hcover) α)

namespace Filtration

/-- **The filtration by a countable cover**: for a cover of an uncountable type by countable sets
`Q α` with `α < ω₁`, the filtration by the least level, whose domain at `η` is the set of classes
in no `Q α` with `α < η` (`domain_ofCountableCover`).  It is the filtration by InfinitaryLogic's
`InfinitaryLogic.leastLevel Q`, equal to it by `Filtration.ext` (not by definition, since the two
least levels are only equal under the cover). -/
noncomputable def ofCountableCover (Q : Ordinal.{0} → Set X)
    (hQ : ∀ α, α < ω₁ → (Q α).Countable) (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α)
    (hX : ¬ Countable X) : Filtration X :=
  ofRank (leastLevel Q) (fun x ↦ (leastLevel_lt_and_mem hcover x).1)
    (countable_setOf_leastLevel_eq hQ hcover) hX

/-- The domain of the filtration by a countable cover at `η` is the set of classes in no `Q α`
with `α < η`.  A quotation of InfinitaryLogic's `InfinitaryLogic.rankTail_leastLevel` (at the
pin), through `leastLevel_eq_leastLevel_of_cover`. -/
theorem domain_ofCountableCover {hQ : ∀ α, α < ω₁ → (Q α).Countable}
    {hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α} {hX : ¬ Countable X} (η : Ordinal.{0}) :
    (ofCountableCover Q hQ hcover hX).domain η = (⋃ α < η, Q α)ᶜ :=
  (congrArg (InfinitaryLogic.rankTail · η) (leastLevel_eq_leastLevel_of_cover hcover)).trans
    (InfinitaryLogic.rankTail_leastLevel Q (biUnion_lt_omega_one_eq_univ hcover) η)

end Filtration

end Rank

/-! ### Examples: levels at or above `ω₁` and the degenerate cases -/

section Examples

open InfinitaryLogic in
/-- The filtration by a rank has InfinitaryLogic's tails as its domains, by definition. -/
example {X : Type u} (r : X → Ordinal.{0}) (hr : ∀ x, r x < ω₁)
    (hfib : ∀ α, α < ω₁ → {x | r x = α}.Countable) (hX : ¬ Countable X) :
    (Filtration.ofRank r hr hfib hX).domain = rankTail r :=
  rfl

open InfinitaryLogic in
/-- The filtration by a countable cover is the filtration by InfinitaryLogic's least level, by
`Filtration.ext`. -/
example {X : Type u} (Q : Ordinal.{0} → Set X) (hQ : ∀ α, α < ω₁ → (Q α).Countable)
    (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) (hX : ¬ Countable X) :
    Filtration.ofCountableCover Q hQ hcover hX = Filtration.ofRank (InfinitaryLogic.leastLevel Q)
      (leastLevel_lt_omega1 Q (biUnion_lt_omega_one_eq_univ hcover))
      (fun α hα ↦ (hQ α hα).mono
        (setOf_leastLevel_eq_subset Q (biUnion_lt_omega_one_eq_univ hcover) α)) hX :=
  Filtration.ext fun η _ ↦ (Filtration.domain_ofCountableCover η).trans
    (rankTail_leastLevel Q (biUnion_lt_omega_one_eq_univ hcover) η).symm

/-- The least level `leastLevel Q` is below `ω₁` with no covering hypothesis. -/
example {X : Type u} (Q : Ordinal.{0} → Set X) (x : X) : leastLevel Q x < ω₁ := by
  rcases {α | α < ω₁ ∧ x ∈ Q α}.eq_empty_or_nonempty with h | h
  · rw [leastLevel, h, Ordinal.sInf_empty]
    exact Ordinal.omega_pos 1
  · exact (csInf_mem h).1

/-- **Levels at or above `ω₁`.**  For the family whose levels are exactly the ordinals at or above
`ω₁`, `leastLevel` is `0` and InfinitaryLogic's least level is `ω₁`: there is no cover below `ω₁`.
For a family whose levels start above `ω₁`, at `ω₁ + 1` say, InfinitaryLogic's least level is that
first level, `ω₁ + 1`, while `leastLevel` is still `0`. -/
example : leastLevel (fun α ↦ {_u : Unit | ω₁ ≤ α}) () = 0 ∧
    InfinitaryLogic.leastLevel (fun α ↦ {_u : Unit | ω₁ ≤ α}) () = ω₁ := by
  refine ⟨?_, csInf_Ici⟩
  rw [leastLevel, ← Ordinal.sInf_empty]
  exact congrArg sInf (eq_empty_of_forall_notMem fun α hα ↦ hα.1.not_ge hα.2)

/-- With no cover, the two least levels still agree when the family is empty from `ω₁` on, as for
the levels `MainTheorem.FullPresentations.presentedAt` of full presentations. -/
example {X : Type u} {Q : Ordinal.{0} → Set X} (hQ : ∀ α, ω₁ ≤ α → Q α = ∅) :
    leastLevel Q = InfinitaryLogic.leastLevel Q :=
  funext fun x ↦ congrArg sInf <| Set.ext fun α ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨not_le.1 fun hα ↦ by simp [hQ α hα] at h, h⟩⟩

/-- **Overlapping levels**: when every `Q α` is everything, both least levels are `0`. -/
example {X : Type u} (x : X) : leastLevel (fun _ ↦ (univ : Set X)) x = 0 ∧
    InfinitaryLogic.leastLevel (fun _ ↦ (univ : Set X)) x = 0 :=
  ⟨nonpos_iff_eq_zero.1 (leastLevel_le (mem_univ x)),
    nonpos_iff_eq_zero.1 (InfinitaryLogic.leastLevel_le_of_mem (mem_univ x))⟩

/-- **An empty type** is covered by every family, and the two least levels agree. -/
example (Q : Ordinal.{0} → Set Empty) : leastLevel Q = InfinitaryLogic.leastLevel Q :=
  leastLevel_eq_leastLevel_of_cover (·.elim)

open InfinitaryLogic in
/-- **A countable type has no cofinal losses**: for the rank `n ↦ n` on `ℕ`, nonempty losses of
the tails do not occur cofinally below `ω₁`, so `ℕ` carries no filtration by a rank. -/
example : ¬ ∀ β < ω₁, ∃ ξ, β ≤ ξ ∧ ξ < ω₁ ∧
    (rankTail (fun n : ℕ ↦ (n : Ordinal.{0})) ξ \
      rankTail (fun n : ℕ ↦ (n : Ordinal.{0})) (Order.succ ξ)).Nonempty := fun h ↦
  (rankTail_cofinal_losses_iff _ (fun n ↦ (Ordinal.natCast_lt_omega0 n).trans
    Ordinal.omega0_lt_omega_one) fun _ _ ↦ inferInstance).1 h inferInstance

/-- From `ω₁` on, the domains of the filtration by a countable cover are empty: every class lies
in some `Q α` with `α < ω₁`. -/
example {X : Type u} {Q : Ordinal.{0} → Set X} (hQ : ∀ α, α < ω₁ → (Q α).Countable)
    (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) (hX : ¬ Countable X) {η : Ordinal.{0}}
    (hη : ω₁ ≤ η) : (⋃ α < η, Q α)ᶜ = ∅ :=
  (Filtration.domain_ofCountableCover (hQ := hQ) (hcover := hcover) (hX := hX) η).symm.trans
    ((Filtration.ofCountableCover Q hQ hcover hX).domain_eq_empty_of_omega_one_le η hη)

end Examples

end VaughtConjecture.Counting

end

-- VaughtConjecture.Counting.Separation
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Counting.Domains
-- import VaughtConjecture.Counting.Filtration

/-!
# Counting classes: cofinal losses, a countable persistent core, and Scott separation

Roadmap, Layer 0, "Counting and observation", and the counting theorem of Layer 6 via Scott
separation.
For decreasing domains `D ξ` on a type `X` of classes, indexed by the countable
ordinals as in `VaughtConjecture.Counting.Filtration`:

* `aleph_one_le_mk_of_cofinal`: cofinally many nonempty successor losses below `ω₁` give
  `ℵ₁ ≤ #X`.  One point is chosen from each nonempty loss (`exists_injective_mem_sdiff_succ`);
  a cofinal set of countable ordinals is uncountable (Mathlib's `Ordinal.iSup_lt_omega_one`).
  Neither countability of losses nor continuity is used.
* `mk_eq_aleph_one_of_countable_core`: with countable complements below `ω₁` and a countable
  persistent core `⋂ ξ < ω₁, D ξ`, in fact `#X = ℵ₁`.  Outside the core every point leaves some
  domain below `ω₁`, so InfinitaryLogic's `InfinitaryLogic.mk_eq_aleph_one_of_domains` (a union
  of `ℵ₁` countable complements) applies to the complement of the core; the core adds only
  countably many points.  Eventual departure of every point is **not** assumed, and no
  perfect-set argument is used.
* `persistent_subsingleton_of_separation`: if observations separate distinct classes and each
  observation is constant on some domain below `ω₁`, then the persistent core has at most one
  point.  It need not be empty.

The `Filtration` versions combine these with InfinitaryLogic's `compl_countable_of_loss`:
`Filtration.mk_eq_aleph_one_of_separation` is the counting theorem, and
`Filtration.countable_truth_side` is the sentence split of `countable_split_of_uniform_domain`.

*Scott separation* is the hypothesis that the observations separate distinct classes; for the
classes of countable models of a sentence, observed by the sentences of `L_{ω₁,ω}`, it holds
because each class is defined by a Scott sentence ([Mon, Theorem II.9];
`MainTheorem.classTruth_separates`).  A countable truth side or false side for every sentence is
sentence minimality, the hypothesis of `MainTheorem.isThinOnNatModels_of_countable_truth_sides`
(cf. [Mon, Definition XII.4]).

For the filtration by a rank (`Filtration.ofRank`) the persistent core is empty, so the count
needs no Scott separation on the core: `mk_eq_aleph_one_of_rank` gives `#X = ℵ₁` for an
uncountable type with a rank into the countable ordinals with countable fibres, and
`mk_le_aleph_one_of_rank` and `mk_le_aleph_one_of_countable_cover` give `#X ≤ ℵ₁` with no
uncountability hypothesis.  These three are quotations of InfinitaryLogic's
`InfinitaryLogic.mk_eq_aleph_one_of_countable_fibers` and
`InfinitaryLogic.mk_le_aleph_one_of_countable_fibers` (at the pin), with the fibres as sets and,
for a cover, the least level `InfinitaryLogic.leastLevel`; the counting theorems above, which
allow a nonempty persistent core, have no counterpart there.

Examples close the file: the tail filtration of the countable ordinals satisfies every
hypothesis, and adjoining a persistent summand of size `2 ^ ℵ₁` keeps every filtration axiom but
not the cardinality, so the countable-core hypothesis cannot be dropped; an empty type and a
countable type are the degenerate cases of the counts by a rank and a cover.

## References

Scott sentences are [Mon, Theorem II.9] and minimally unbounded sentences
[Mon, Definition XII.4], for A. Montalbán, *Computable Structure Theory: Beyond the arithmetic*
(draft, 22 April 2025).
-/

namespace VaughtConjecture.Counting

open Cardinal Set
open scoped Ordinal

universe u v

/-- A set of countable ordinals that is cofinal in `ω₁` is uncountable: the supremum of a
countable set of countable ordinals is countable (Mathlib's `Ordinal.iSup_lt_omega_one`), and
its successor is still below `ω₁`. -/
private theorem not_countable_of_cofinal {T : Set Ordinal.{0}} (hT : ∀ ξ ∈ T, ξ < ω₁)
    (hcof : ∀ β, β < ω₁ → ∃ ξ ∈ T, β ≤ ξ) : ¬ T.Countable := fun hc ↦ by
  have := hc.to_subtype
  have hs := Ordinal.iSup_lt_omega_one fun x : T ↦ hT x x.2
  obtain ⟨ξ, hξ, hle⟩ := hcof _ ((isSuccLimit_omega 1).succ_lt hs)
  exact (Order.lt_succ _).not_ge (hle.trans (Ordinal.le_iSup (fun x : T ↦ x.1) ⟨ξ, hξ⟩))

/-- **Lower bound from cofinal losses.**  If nonempty successor losses of an antitone family of
domains occur cofinally below `ω₁`, then there are at least `ℵ₁` classes. -/
theorem aleph_one_le_mk_of_cofinal {X : Type u} {D : Ordinal.{0} → Set X} (hD : Antitone D)
    (hloss : ∀ β, β < ω₁ → ∃ ξ, β ≤ ξ ∧ ξ < ω₁ ∧ (D ξ \ D (ξ + 1)).Nonempty) :
    ℵ₁ ≤ #X := by
  obtain ⟨f, hf, -⟩ := exists_injective_mem_sdiff_succ hD
    (S := {ξ | ξ < ω₁ ∧ (D ξ \ D (ξ + 1)).Nonempty}) fun ξ hξ ↦ hξ.2
  rw [aleph_one_le_iff, ← not_le, mk_le_aleph0_iff]
  intro hX
  refine not_countable_of_cofinal ?_ (fun β hβ ↦ ?_) hf.countable
  · exact fun ξ hξ ↦ hξ.1
  obtain ⟨ξ, hβξ, hξ, hne⟩ := hloss β hβ
  exact ⟨ξ, ⟨hξ, hne⟩, hβξ⟩

/-- **Exact cardinality with a countable persistent core.**  Antitone domains with countable
complements below `ω₁`, cofinally many nonempty successor losses below `ω₁`, and a countable
persistent core give exactly `ℵ₁` classes.  No point is required to leave. -/
theorem mk_eq_aleph_one_of_countable_core {X : Type u} {D : Ordinal.{0} → Set X}
    (hD : Antitone D) (hcompl : ∀ β, β < ω₁ → (D β)ᶜ.Countable)
    (hloss : ∀ β, β < ω₁ → ∃ ξ, β ≤ ξ ∧ ξ < ω₁ ∧ (D ξ \ D (ξ + 1)).Nonempty)
    (hcore : (⋂ ξ < ω₁, D ξ).Countable) : #X = ℵ₁ := by
  set C := ⋂ ξ < ω₁, D ξ with hC
  have hout : #(Cᶜ : Set X) = ℵ₁ := by
    refine InfinitaryLogic.mk_eq_aleph_one_of_domains (fun β ↦ Subtype.val ⁻¹' D β)
      (fun β γ h ↦ preimage_mono (hD h)) (fun β hβ ↦ (hcompl β hβ).preimage Subtype.val_injective)
      (fun β hβ ↦ ?_) fun x ↦ ?_
    · obtain ⟨ξ, hβξ, hξ, x, hx, hx'⟩ := hloss β hβ
      exact ⟨⟨x, fun hxC ↦ hx' (mem_iInter₂.1 hxC _ ((isSuccLimit_omega 1).succ_lt hξ))⟩,
        hD hβξ hx⟩
    · have hx : x.1 ∉ C := x.2
      simp only [hC, mem_iInter₂, not_forall] at hx
      obtain ⟨β, hβ, hxβ⟩ := hx
      exact ⟨β, hβ, hxβ⟩
  rw [← mk_sum_compl C, hout]
  exact add_eq_right (aleph0_le_aleph 1)
    ((mk_le_aleph0_iff.2 hcore.to_subtype).trans (aleph0_le_aleph 1))

/-- **Scott separation bounds the persistent core.**  If the observations `truth s` separate
distinct classes and each observation is constant on some domain below `ω₁`, then at most one
class lies in every domain below `ω₁`.  The core need not be empty. -/
theorem persistent_subsingleton_of_separation {X : Type u} {S : Type v}
    (D : Ordinal.{0} → Set X) (truth : S → X → Prop)
    (separates : ∀ p q, p ≠ q → ∃ s, ¬ (truth s p ↔ truth s q))
    (homogeneous : ∀ s, ∃ ξ, ξ < ω₁ ∧ ∀ p ∈ D ξ, ∀ q ∈ D ξ, (truth s p ↔ truth s q)) :
    (⋂ ξ < ω₁, D ξ).Subsingleton := by
  intro p hp q hq
  by_contra hne
  obtain ⟨s, hs⟩ := separates p q hne
  obtain ⟨ξ, hξ, hh⟩ := homogeneous s
  exact hs (hh p (mem_iInter₂.1 hp ξ hξ) q (mem_iInter₂.1 hq ξ hξ))

namespace Filtration

variable {X : Type u} (F : Filtration X)

include F in
/-- A filtration has at least `ℵ₁` classes. -/
theorem aleph_one_le_mk : ℵ₁ ≤ #X :=
  aleph_one_le_mk_of_cofinal F.antitone F.cofinal_losses

/-- A filtration with countable persistent core has exactly `ℵ₁` classes. -/
theorem mk_eq_aleph_one (hcore : F.core.Countable) : #X = ℵ₁ :=
  mk_eq_aleph_one_of_countable_core F.antitone (fun _ ↦ F.compl_countable) F.cofinal_losses hcore

/-- Under Scott separation by observations constant on domains below `ω₁`, the persistent core
of a filtration has at most one class. -/
theorem core_subsingleton {S : Type v} (truth : S → X → Prop)
    (separates : ∀ p q, p ≠ q → ∃ s, ¬ (truth s p ↔ truth s q))
    (homogeneous : ∀ s, ∃ ξ, ξ < ω₁ ∧ ∀ p ∈ F.domain ξ, ∀ q ∈ F.domain ξ,
      (truth s p ↔ truth s q)) :
    F.core.Subsingleton :=
  persistent_subsingleton_of_separation F.domain truth separates homogeneous

/-- **Counting theorem.**  A filtration whose classes are separated by observations, each
constant on some domain below `ω₁`, has exactly `ℵ₁` classes. -/
theorem mk_eq_aleph_one_of_separation {S : Type v} (truth : S → X → Prop)
    (separates : ∀ p q, p ≠ q → ∃ s, ¬ (truth s p ↔ truth s q))
    (homogeneous : ∀ s, ∃ ξ, ξ < ω₁ ∧ ∀ p ∈ F.domain ξ, ∀ q ∈ F.domain ξ,
      (truth s p ↔ truth s q)) :
    #X = ℵ₁ :=
  F.mk_eq_aleph_one (F.core_subsingleton truth separates homogeneous).countable

/-- **Countable truth side.**  A predicate constant on some domain below `ω₁` holds at only
countably many classes or fails at only countably many classes. -/
theorem countable_truth_side (P : X → Prop) {ξ : Ordinal.{0}} (hξ : ξ < ω₁)
    (huniform : ∀ p ∈ F.domain ξ, ∀ q ∈ F.domain ξ, P p ↔ P q) :
    {q | P q}.Countable ∨ {q | ¬ P q}.Countable :=
  countable_split_of_uniform_domain P (F.compl_countable hξ) huniform

end Filtration

/-! ### Counting by a rank -/

section Rank

variable {X : Type u} {r : X → Ordinal.{0}}

/-- **Exactly `ℵ₁` classes from a rank on an uncountable type**: a rank into the countable
ordinals with countable fibres on an uncountable type.  A quotation of InfinitaryLogic's
`InfinitaryLogic.mk_eq_aleph_one_of_countable_fibers` (at the pin): the tails of the rank have
countable complements below `ω₁` and every class leaves the tail just above its rank, which gives
`#X ≤ ℵ₁`, and uncountability gives `ℵ₁ ≤ #X`.  Neither the filtration nor Scott separation is
used. -/
theorem mk_eq_aleph_one_of_rank (hr : ∀ x, r x < ω₁)
    (hfib : ∀ α, α < ω₁ → {x | r x = α}.Countable) (hX : ¬ Countable X) : #X = ℵ₁ :=
  InfinitaryLogic.mk_eq_aleph_one_of_countable_fibers r hr (fun α hα ↦ (hfib α hα).to_subtype) hX

/-- **At most `ℵ₁` classes from a rank** into the countable ordinals with countable fibres.  A
quotation of InfinitaryLogic's `InfinitaryLogic.mk_le_aleph_one_of_countable_fibers` (at the
pin). -/
theorem mk_le_aleph_one_of_rank (hr : ∀ x, r x < ω₁)
    (hfib : ∀ α, α < ω₁ → {x | r x = α}.Countable) : #X ≤ ℵ₁ :=
  InfinitaryLogic.mk_le_aleph_one_of_countable_fibers r hr fun α hα ↦ (hfib α hα).to_subtype

/-- **At most `ℵ₁` classes from a countable cover**: a type covered by countable sets `Q α` with
`α < ω₁` has at most `ℵ₁` elements.  A quotation of InfinitaryLogic's
`InfinitaryLogic.mk_le_aleph_one_of_countable_fibers` (at the pin) for the least level
`InfinitaryLogic.leastLevel Q`, whose countable fibres are
`InfinitaryLogic.countable_fibers_leastLevel`. -/
theorem mk_le_aleph_one_of_countable_cover {Q : Ordinal.{0} → Set X}
    (hQ : ∀ α, α < ω₁ → (Q α).Countable) (hcover : ∀ x, ∃ α, α < ω₁ ∧ x ∈ Q α) : #X ≤ ℵ₁ :=
  have hU := biUnion_lt_omega_one_eq_univ hcover
  InfinitaryLogic.mk_le_aleph_one_of_countable_fibers _ (InfinitaryLogic.leastLevel_lt_omega1 Q hU)
    (InfinitaryLogic.countable_fibers_leastLevel Q hU hQ)

end Rank

/-! ### Examples -/

section Examples

/-- The tail filtration of the countable ordinals: stage `ξ` keeps the ordinals `≥ ξ`, so each
successor loss is the single ordinal `ξ`. -/
private def tail : Filtration (Iio (ω₁ : Ordinal.{0})) where
  domain ξ := {x | ξ ≤ x.1}
  zero := eq_univ_of_forall fun x ↦ (zero_le : (0 : Ordinal) ≤ x.1)
  antitone _ _ h _ hx := h.trans hx
  limit l hl _ x hx := by
    by_contra h
    exact (Order.lt_succ x.1).not_ge (mem_iInter₂.1 hx _ (hl.succ_lt (not_le.1 h)))
  loss_countable ξ _ := by
    have key : ∀ x ∈ {x : Iio ω₁ | ξ ≤ x.1} \ {x | ξ + 1 ≤ x.1}, x.1 = ξ := fun x hx ↦
      (Order.lt_add_one_iff.1 (not_le.1 hx.2)).antisymm hx.1
    exact Subsingleton.countable fun a ha b hb ↦ Subtype.ext ((key a ha).trans (key b hb).symm)
  cofinal_losses β hβ := ⟨β, le_rfl, hβ, ⟨⟨β, hβ⟩, le_refl β,
    (Order.lt_add_one_iff.2 (le_refl β)).not_ge⟩⟩
  domain_eq_empty_of_omega_one_le _ h :=
    eq_empty_of_forall_notMem fun x hx ↦ (h.trans hx).not_gt x.2

/-- Membership in a tail domain. -/
private theorem mem_tail_domain {ξ : Ordinal.{0}} {x : Iio (ω₁ : Ordinal.{0})} :
    x ∈ tail.domain ξ ↔ ξ ≤ x.1 :=
  Iff.rfl

/-- No countable ordinal lies in the tail domain just above it. -/
private theorem notMem_tail_domain_add_one (x : Iio (ω₁ : Ordinal.{0})) :
    x ∉ tail.domain (x.1 + 1) :=
  fun h ↦ (Order.lt_add_one_iff.2 (le_refl x.1)).not_ge (mem_tail_domain.1 h)

/-- The tail filtration is separated by the observations "is the ordinal `s`", each constant
(false) on the domain at stage `s + 1`. -/
private theorem mk_tail : #(Iio (ω₁ : Ordinal.{0})) = ℵ₁ :=
  tail.mk_eq_aleph_one_of_separation (fun s x ↦ x = s)
    (fun p q h ↦ ⟨p, by simp [Ne.symm h]⟩)
    fun s ↦ ⟨s.1 + 1, (isSuccLimit_omega 1).succ_lt s.2, fun p hp q hq ↦ by
      have hp' : p ≠ s := by rintro rfl; exact notMem_tail_domain_add_one p hp
      have hq' : q ≠ s := by rintro rfl; exact notMem_tail_domain_add_one q hq
      simp only [hp', hq']⟩

/-- Adjoining a persistent summand `Y` to a filtration: the classes of `Y` lie in every domain
below `ω₁`.  All filtration axioms survive, and the persistent core contains `Y`. -/
private def adjoin {X : Type u} (F : Filtration X) (Y : Type u) : Filtration (X ⊕ Y) where
  domain ξ := {z | Sum.elim (· ∈ F.domain ξ) (fun _ ↦ ξ < ω₁) z}
  zero := eq_univ_of_forall fun
    | .inl x => by simp [F.zero]
    | .inr _ => Ordinal.omega_pos 1
  antitone _ _ h
    | .inl _, hx => F.antitone h hx
    | .inr _, hx => h.trans_lt hx
  limit l hl hlt
    | .inl x, hx => F.limit l hl hlt (mem_iInter₂.2 fun ξ hξ ↦ mem_iInter₂.1 hx ξ hξ)
    | .inr _, _ => hlt
  loss_countable ξ hξ := by
    refine ((F.loss_countable ξ hξ).image Sum.inl).mono ?_
    rintro (x | y) ⟨h₁, h₂⟩
    · exact mem_image_of_mem _ ⟨h₁, h₂⟩
    · exact (h₂ ((isSuccLimit_omega 1).succ_lt h₁)).elim
  cofinal_losses β hβ := by
    obtain ⟨ξ, hβξ, hξ, x, hx⟩ := F.cofinal_losses β hβ
    exact ⟨ξ, hβξ, hξ, .inl x, hx⟩
  domain_eq_empty_of_omega_one_le ξ h := eq_empty_of_forall_notMem fun
    | .inl x, hx => by simp [F.domain_eq_empty_of_omega_one_le ξ h] at hx
    | .inr _, hx => h.not_gt hx

/-- The tail filtration satisfies every hypothesis, and its classes number exactly `ℵ₁`. -/
example : #(Iio (ω₁ : Ordinal.{0})) = ℵ₁ ∧ tail.core = ∅ := by
  refine ⟨mk_tail, eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  exact notMem_tail_domain_add_one x (tail.mem_core_iff.1 hx _ ((isSuccLimit_omega 1).succ_lt x.2))

/-- **The countable-core hypothesis is needed.**  Adjoining `2 ^ ℵ₁` persistent classes to the
tail filtration gives a filtration (every axiom holds) with an uncountable core and more than
`ℵ₁` classes. -/
example : ¬ (adjoin tail (Set (Iio (ω₁ : Ordinal.{0})))).core.Countable ∧
    ℵ₁ < #(Iio (ω₁ : Ordinal.{0}) ⊕ Set (Iio (ω₁ : Ordinal.{0}))) := by
  have hlt : ℵ₁ < #(Iio (ω₁ : Ordinal.{0}) ⊕ Set (Iio (ω₁ : Ordinal.{0}))) := by
    calc ℵ₁ < 2 ^ ℵ₁ := cantor _
      _ = #(Set (Iio (ω₁ : Ordinal.{0}))) := by rw [mk_set, mk_tail]
      _ ≤ _ := mk_le_of_injective Sum.inr_injective
  exact ⟨fun h ↦ hlt.ne' ((adjoin tail _).mk_eq_aleph_one h), hlt⟩

/-- **An empty type** is covered by every family, and has at most `ℵ₁` elements. -/
example (Q : Ordinal.{0} → Set Empty) : #Empty ≤ ℵ₁ :=
  mk_le_aleph_one_of_countable_cover (Q := Q) (fun _ _ ↦ Set.to_countable _) (·.elim)

/-- **A countable type** has a rank with countable fibres (`n ↦ n` on `ℕ`) and at most `ℵ₁`
elements, but no filtration by it: its ranks are bounded below `ω₁` (InfinitaryLogic's
`InfinitaryLogic.countable_iff_rank_bounded`). -/
example : #ℕ ≤ ℵ₁ ∧ ¬ ∀ β, β < ω₁ → ∃ n : ℕ, β ≤ (n : Ordinal.{0}) :=
  have hr (n : ℕ) : (n : Ordinal.{0}) < ω₁ :=
    (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one
  ⟨mk_le_aleph_one_of_rank hr fun _ _ ↦ Set.to_countable _,
    fun h ↦ by
      obtain ⟨β, hβ, hlt⟩ := (InfinitaryLogic.countable_iff_rank_bounded _ hr
        (fun _ _ ↦ inferInstance) univ).1 countable_univ
      obtain ⟨n, hn⟩ := h β hβ
      exact (hlt n (mem_univ n)).not_ge hn⟩

end Examples

end VaughtConjecture.Counting

end

-- VaughtConjecture.MainTheorem.Spectrum
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import InfinitaryLogic.Descriptive.CodeTransport
-- import InfinitaryLogic.Descriptive.ScottDefinability
-- import InfinitaryLogic.Descriptive.StructureIsoSetoid
-- import VaughtConjecture.Counting.Separation
-- import VaughtConjecture.Language.Density

/-!
# The spectrum of a sentence on coded countable models

Roadmap, Layer 6 (thinness by descriptive separation and the upper bound by Scott separation on
the persistent core, neither using the other; and the reduction to `ℕ` of the models on all
countable carriers; the lower bound is a hypothesis of
`VaughtConjecture.MainTheorem.Assembly`) and the reduction of the main theorem to expansion
domains; `IMPLEMENTATION.md`, checkpoint 6 (thinness and the reduction to `ℕ`); semantic
contract, item 1.

**The statement.**  `HasThinAlephOneSpectrum φ` is the statement of the roadmap sketch
`Suggested.lean`, verbatim: the models of `φ` coded on `ℕ` have exactly `ℵ₁` isomorphism classes
(`Quotient (isoSetoid φ)`, the infinitary-logic library's classes of coded models), and there is
no perfect set of pairwise nonisomorphic such models.  Thinness (the library's
`IsThinOnNatModels`) is absence of a perfect isomorphism antichain, not a bound below the
continuum.

**Standard terminology.**  Cf. the notions of [Mon, Chapter XII], stated for the sentence `φ`:
`φ` is *scattered* if it has countably many `≡_α`-classes of models for every `α < ω₁`
[Mon, §XII.1], equivalently if its class of models is `Σ^in_α`-small for every `α < ω₁`
([Mon, §XII.1], after Definition XII.2); it is *unbounded* if it has models of arbitrarily high
Scott rank below `ω₁` [Mon, Definition XII.1]; and it is a *counterexample to Vaught's
Conjecture* if it is scattered and unbounded [Mon, §XII.1].  The `≡_α`-class of a structure `A`
is defined by a sentence `ψ_{A,α}` [Mon, Lemma XII.5], as its isomorphism class is by a Scott
sentence [Mon, Theorem II.9].  [Mon, §XII.1] relates these notions to the number of models
through Silver's theorem and [Mon, Proposition II.26] (a structure of Scott rank `α` has a
`Σ^in_{α+2}` Scott sentence).  None of these relations is used or proved here: the main theorem
is stated by the number of classes and thinness, without `≡_α` or Scott ranks.

**Truth on classes.**  For a countable relational language `L` and a sentence `φ`, the truth of
a sentence `θ` on a class of coded models of `φ` (`classTruth φ θ`) is actual satisfaction of `θ`
by any representative code; it is well defined because the models of a sentence form an
isomorphism-invariant set of codes (the library's `isomorphismInvariant_modelsOf`).  The quotient
map is a presentation of the classes in the sense of the library's descriptive theorems, and
the truth of a sentence on the class of a code is its satisfaction by the code (`classTruth_mk`).

* **Scott separation** (`classTruth_separates`): distinct classes are separated by a sentence,
  since each class is isolated by a Scott sentence ([Mon, Theorem II.9];
  `exists_classTruth_iff_eq`, the library's `isolatedPresentation_of_surjective`).
* **Descriptive separation** (`isThinOnNatModels_of_countable_truth_sides`): if every sentence
  has a countable truth side or a countable false side on the classes, then `φ` is thin on its
  coded models, an instantiation of the library's
  `SmallVocabulary.isThinOnNatModels_of_countable_sentence_splits` (invariant analytic separation
  and López–Escobar, transported to an arbitrary countable relational language through the
  small-vocabulary presentation).  It is used for thinness only.  Its hypothesis, that for every
  sentence `θ` one of `φ ∧ θ` and `φ ∧ ¬θ` has only countably many classes of models, is the
  **sentence minimality** of `φ`; it implies the second clause of *minimally unbounded*
  [Mon, Definition XII.4] (for every `θ`, one of `φ ∧ θ` and `φ ∧ ¬θ` is bounded), since Scott
  rank is an isomorphism invariant, the Scott rank of a countable structure is a countable
  ordinal, and countably many countable ordinals are bounded below `ω₁` (finite models, if any,
  have Scott rank `1`).

**The counting composition.**  For a `Filtration` of the classes (`Counting.Filtration`) on
whose domains every sentence is eventually uniform (`IsUniformOnFiltration`):

* thinness (`isThinOnNatModels_of_filtration`): every sentence has a countable truth side
  (`Filtration.countable_truth_side`), and descriptive separation applies;
* exactly `ℵ₁` classes (`mk_eq_aleph_one_of_filtration`): Scott separation and uniformity make
  the persistent core a subsingleton, and its complement is covered by the `ℵ₁` many countable
  exceptions (`Filtration.mk_eq_aleph_one_of_separation`);
* together, `hasThinAlephOneSpectrum_of_filtration` for a language in `Language.{0, 1}`.

Uniformity follows from the sharp comparison, agreement of the classes in the domain at `η` on
the sentences of quantifier rank at most `η` (`IsUniformOnFiltration.of_qrank_le`), since every
sentence has countable quantifier rank.

**The base language.**  For the density sentence (`baseLanguage.densitySentence`):

* a code satisfies the density sentence exactly when it is a type assignment whose realization
  is exactly consistent, covering, and has the finite-cut receiving property
  (`mem_modelsOf_densitySentence_iff`); isomorphism of two coded models is isomorphism of their
  realizations (`structureIsoSetoid_r_iff_isIso`), so the classes are the classes of the coded
  realizations (`mk_eq_mk_iff_isIso`);
* the **reduction to `ℕ`** (`exists_mem_modelsOf_equiv`): every countably infinite model of a
  sentence, on a carrier in any universe, is isomorphic to a coded model on `ℕ`.  The absence of
  finite models of the density sentence rests on the cap-to-model theorem of Layer 3
  (`infinite_of_realize_densitySentence_of_capToModel`), so the reduction of every countable model
  of the density sentence to a code is stated with that hypothesis, in
  `VaughtConjecture.MainTheorem.Assembly`.

**Infinitary satisfaction across carrier universes.**  Isomorphic structures on carriers in
different universes satisfy the same infinitary formulas (`realize_boundedFormulaω_equiv`,
`realize_sentenceω_equiv`), which the reduction to `ℕ` uses; every infinitary formula has
countable quantifier rank (`qrank_lt_omega_one`), which gives logical agreement from agreement up
to each quantifier rank.

Nothing in this file assumes a statement of Layers 3–6.  Of Layer 6 it proves the parts that need
no construction: Scott and descriptive separation on the classes, thinness and exactly `ℵ₁`
classes from a filtration on whose domains every sentence is eventually uniform (the filtration
and the uniformity are hypotheses of those theorems), and the reduction to `ℕ` of countably
infinite models.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`; the statements here that belong upstream are
listed in `roadmap/COMPANIONS.md`, A3, **Upstream ingredients**.

## References

The cardinality statement of the main theorem, exactly `ℵ₁` countable models up to isomorphism,
is [Kni26, Theorem 11.1.9], for R. W. Knight, *A counterexample to Vaught's Conjecture using
generalised Stone spaces* (draft, 20 February 2026).

Scattered sentences and counterexamples to Vaught's Conjecture are [Mon, §XII.1], unbounded
sentences [Mon, Definition XII.1], `Σ^in_α`-small classes [Mon, Definition XII.2], minimally
unbounded sentences [Mon, Definition XII.4], Scott sentences [Mon, Theorem II.9], the sentences
defining the `≡_α`-class of a structure [Mon, Lemma XII.5], and the Scott sentences of a
structure of given Scott rank [Mon, Proposition II.26], for A. Montalbán, *Computable Structure
Theory: Beyond the arithmetic* (draft, 22 April 2025).
-/

universe u v w z

namespace VaughtConjecture.MainTheorem

open FirstOrder Language Structure Cardinal Set Counting
open scoped Ordinal

/-! ### Infinitary satisfaction across carrier universes -/

section CarrierUniverses

variable {L : Language.{u, v}} {M : Type w} {N : Type z} [L.Structure M] [L.Structure N]

/-- **Isomorphisms preserve infinitary satisfaction across carrier universes.** -/
theorem realize_boundedFormulaω_equiv (e : M ≃[L] N) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormulaω α n) (v : α → M) (xs : Fin n → M) :
    φ.Realize v xs ↔ φ.Realize (e ∘ v) (e ∘ xs) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => exact (e.toEmbedding.realize_equal_comp t₁ t₂).symm
  | rel R ts => exact (e.toEmbedding.realize_rel_comp R ts).symm
  | imp φ ψ ihφ ihψ =>
    simp only [BoundedFormulaInf.Realize]
    exact Iff.imp (ihφ xs) (ihψ xs)
  | all φ ih =>
    simp only [BoundedFormulaInf.Realize]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have h1 := (ih (Fin.snoc xs (e.symm y))).mp (h (e.symm y))
      rwa [Fin.comp_snoc, e.apply_symm_apply] at h1
    · have h1 := h (e x)
      rw [← Fin.comp_snoc] at h1
      exact (ih (Fin.snoc xs x)).mpr h1
  | iSup φs ih =>
    simp only [BoundedFormulaInf.Realize]
    exact exists_congr fun i ↦ ih i xs
  | iInf φs ih =>
    simp only [BoundedFormulaInf.Realize]
    exact forall_congr' fun i ↦ ih i xs

/-- **Isomorphic structures satisfy the same infinitary sentences**, for carriers in different
universes. -/
theorem realize_sentenceω_equiv (e : M ≃[L] N) (φ : L.Sentenceω) :
    φ.Realize M ↔ φ.Realize N := by
  have h := realize_boundedFormulaω_equiv e φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M)
  rwa [comp_empty_elim e, comp_fin_elim0 e] at h

/-- **Every infinitary formula has countable quantifier rank.**  Proved by the upstream lemma
`BoundedFormulaω.qrank_lt_omega1` of InfinitaryLogic, whose elaborated statement is the same. -/
theorem qrank_lt_omega_one {α : Type*} {n : ℕ} (φ : L.BoundedFormulaω α n) : φ.qrank < ω₁ :=
  BoundedFormulaω.qrank_lt_omega1 φ

end CarrierUniverses

/-! ### The statement -/

/-- **Thin `ℵ₁` spectrum**: the models of `φ` coded on `ℕ` have exactly `ℵ₁` isomorphism
classes, and there is no perfect set of pairwise nonisomorphic such models.  This is the
statement of the roadmap, whose binders include the countability of the language: it is part of
the intended statement (a countable relational language), though the body does not use it.  Cf.
the scattered, unbounded sentences of [Mon, §XII.1], the counterexamples to Vaught's Conjecture
there, recalled in the module docstring. -/
@[nolint unusedArguments]
def HasThinAlephOneSpectrum {L : Language.{0, 1}} [L.IsRelational]
    [Countable (Σ n, L.Relations n)] (φ : L.Sentenceω) : Prop :=
  Cardinal.mk (Quotient (isoSetoid φ)) = Cardinal.aleph 1 ∧
    ¬ φ.HasPerfectSetOfPairwiseNonisomorphicNatModels

/-! ### Truth on the classes of coded models -/

section ClassTruth

variable {L : Language.{u, v}} [L.IsRelational]

variable (φ : L.Sentenceω)

/-- The **truth of a sentence on a class** of coded models of `φ`: satisfaction by any
representative code (well defined by the library's `isomorphismInvariant_modelsOf`). -/
def classTruth (θ : L.Sentenceω) : Quotient (isoSetoid φ) → Prop :=
  Quotient.lift (fun c : ModelsOf φ ↦ c.1 ∈ ModelsOf θ) fun _ _ h ↦
    propext (isomorphismInvariant_modelsOf θ _ _ (isoSetoid_r_iff.mp h))

variable {φ}

/-- Truth on the class of a code is satisfaction by the code. -/
@[simp] theorem classTruth_mk (θ : L.Sentenceω) (c : ModelsOf φ) :
    classTruth φ θ (Quotient.mk (isoSetoid φ) c) ↔ c.1 ∈ ModelsOf θ :=
  Iff.rfl

variable [Countable (Σ n, L.Relations n)]

/-- **Scott isolation of a class**: each class of coded models is defined by a sentence, the
Scott sentence of a representative code (the library's `isolatedPresentation_of_surjective`, for
the quotient map as a presentation).  Scott sentences are [Mon, Theorem II.9]. -/
theorem exists_classTruth_iff_eq (q : Quotient (isoSetoid φ)) :
    ∃ σ : L.Sentenceω, ∀ p, classTruth φ σ p ↔ p = q :=
  isolatedPresentation_of_surjective Subtype.val (Quotient.mk (isoSetoid φ))
    Quotient.mk_surjective (fun _ _ h ↦ Quotient.sound h) (classTruth φ) (fun _ _ ↦ Iff.rfl) q

/-- **Scott separation**: distinct classes of coded models are separated by a sentence. -/
theorem classTruth_separates {p q : Quotient (isoSetoid φ)} (h : p ≠ q) :
    ∃ θ : L.Sentenceω, ¬ (classTruth φ θ p ↔ classTruth φ θ q) := by
  obtain ⟨σ, hσ⟩ := exists_classTruth_iff_eq q
  exact ⟨σ, by simp [hσ, h]⟩

/-- **Descriptive separation**: if every sentence holds on only countably many classes or fails
on only countably many classes, then `φ` is thin on its coded models (an instantiation of the
library's `SmallVocabulary.isThinOnNatModels_of_countable_sentence_splits`).  The hypothesis is
the sentence minimality of `φ` of the module docstring (cf. [Mon, Definition XII.4]). -/
theorem isThinOnNatModels_of_countable_truth_sides
    (hsplit : ∀ θ : L.Sentenceω, {q | classTruth φ θ q}.Countable ∨
      {q | ¬ classTruth φ θ q}.Countable) :
    φ.IsThinOnNatModels :=
  SmallVocabulary.isThinOnNatModels_of_countable_sentence_splits L φ (Quotient.mk (isoSetoid φ))
    (classTruth φ) (fun _ _ ↦ Iff.rfl) hsplit

end ClassTruth

/-! ### The counting composition -/

section Composition

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ n, L.Relations n)]
  {φ : L.Sentenceω}

variable (φ) in
/-- **Uniformity of sentences on a filtration** of the classes of coded models of `φ`: the truth
of each sentence is constant on some domain below `ω₁`. -/
def IsUniformOnFiltration (F : Filtration (Quotient (isoSetoid φ))) : Prop :=
  ∀ θ : L.Sentenceω, ∃ ξ, ξ < ω₁ ∧
    ∀ p ∈ F.domain ξ, ∀ q ∈ F.domain ξ, (classTruth φ θ p ↔ classTruth φ θ q)

omit [Countable (Σ n, L.Relations n)] in
/-- **Uniformity from the sharp comparison**: if the classes in each domain `F.domain η` below
`ω₁` agree on every sentence of quantifier rank at most `η`, then every sentence is uniform on
some domain below `ω₁` (its quantifier rank is countable).  This is the counterpart for a
`Filtration` of `ExpansionDomains.HasLogicalAgreement.of_qrank_le`. -/
theorem IsUniformOnFiltration.of_qrank_le {F : Filtration (Quotient (isoSetoid φ))}
    (h : ∀ η, η < ω₁ → ∀ p ∈ F.domain η, ∀ q ∈ F.domain η, ∀ θ : L.Sentenceω,
      θ.qrank ≤ η → (classTruth φ θ p ↔ classTruth φ θ q)) :
    IsUniformOnFiltration φ F :=
  fun θ ↦ ⟨θ.qrank, qrank_lt_omega_one θ, fun p hp q hq ↦
    h _ (qrank_lt_omega_one θ) p hp q hq θ le_rfl⟩

/-- **Thinness from a filtration**: if every sentence is uniform on some domain of a filtration of
the classes, then `φ` is thin on its coded models. -/
theorem isThinOnNatModels_of_filtration (F : Filtration (Quotient (isoSetoid φ)))
    (hF : IsUniformOnFiltration φ F) : φ.IsThinOnNatModels :=
  isThinOnNatModels_of_countable_truth_sides fun θ ↦
    have ⟨_, hξ, h⟩ := hF θ
    F.countable_truth_side _ hξ h

/-- **Exactly `ℵ₁` classes from a filtration**: if every sentence is uniform on some domain of a
filtration of the classes, the coded models of `φ` have exactly `ℵ₁` isomorphism classes. -/
theorem mk_eq_aleph_one_of_filtration (F : Filtration (Quotient (isoSetoid φ)))
    (hF : IsUniformOnFiltration φ F) : #(Quotient (isoSetoid φ)) = ℵ₁ :=
  F.mk_eq_aleph_one_of_separation (classTruth φ) (fun _ _ ↦ classTruth_separates) hF

/-- **The thin `ℵ₁` spectrum from a filtration**: a filtration of the classes of coded models of
`φ` on whose domains every sentence is eventually uniform gives exactly `ℵ₁` classes and no
perfect set of pairwise nonisomorphic coded models. -/
theorem hasThinAlephOneSpectrum_of_filtration {L : Language.{0, 1}} [L.IsRelational]
    [Countable (Σ n, L.Relations n)] {φ : L.Sentenceω} (F : Filtration (Quotient (isoSetoid φ)))
    (hF : IsUniformOnFiltration φ F) : HasThinAlephOneSpectrum φ :=
  ⟨mk_eq_aleph_one_of_filtration F hF, isThinOnNatModels_of_filtration F hF⟩

end Composition

/-! ### The reduction to `ℕ` -/

section Carrier

variable {L : Language.{u, v}} [L.IsRelational]

/-- **The reduction to `ℕ`**: a countably infinite model of `φ`, on a carrier in any universe,
is isomorphic to the structure of a coded model of `φ` on `ℕ`. -/
theorem exists_mem_modelsOf_equiv {φ : L.Sentenceω} {M : Type w} [L.Structure M] [Countable M]
    [Infinite M] (h : φ.Realize M) :
    ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
      Nonempty (@Language.Equiv L M ℕ _ c.toStructure) := by
  obtain ⟨_⟩ := nonempty_denumerable M
  let e : M ≃ ℕ := Denumerable.eqv M
  refine ⟨StructureSpaceOn.encodeViaEquiv e, ?_, StructureSpaceOn.encodeViaEquiv_iso e⟩
  obtain ⟨i⟩ := StructureSpaceOn.encodeViaEquiv_iso (L := L) e
  exact (SmallVocabulary.mem_modelsOf_iff_realize L _ φ).mpr
    ((@realize_sentenceω_equiv L M ℕ _ (StructureSpaceOn.encodeViaEquiv e).toStructure i φ).mp h)

end Carrier

/-! ### The density sentence on coded models -/

section Density

open baseLanguage

/-- The **realization of a code** of a structure of the base language on `ℕ`. -/
noncomputable def codeRealization (c : StructureSpace baseLanguage.{u}) :
    Realization.{u, 0} ω ℕ :=
  @toRealization ℕ c.toStructure

/-- **Coded models of the density sentence**: a code satisfies the density sentence exactly when
it is a type assignment whose realization is exactly consistent, covering, and has the finite-cut
receiving property. -/
theorem mem_modelsOf_densitySentence_iff (c : StructureSpace baseLanguage.{u}) :
    c ∈ ModelsOf densitySentence.{u} ↔ @IsTypeAssignment ℕ c.toStructure ∧
      (codeRealization c).IsConsistent ∧ (codeRealization c).IsCovering ∧
        (codeRealization c).HasFiniteCutReceiving := by
  rw [SmallVocabulary.mem_modelsOf_iff_realize, @realize_densitySentence_iff ℕ c.toStructure]
  exact ⟨fun ⟨hT, _, h⟩ ↦ ⟨hT, h⟩, fun ⟨hT, h⟩ ↦ ⟨hT, inferInstance, h⟩⟩

/-- A code satisfying the density sentence is a type assignment. -/
theorem isTypeAssignment_of_mem_modelsOf_densitySentence {c : StructureSpace baseLanguage.{u}}
    (hc : c ∈ ModelsOf densitySentence.{u}) : @IsTypeAssignment ℕ c.toStructure :=
  ((mem_modelsOf_densitySentence_iff c).mp hc).1

/-- **Isomorphism of coded models of the density sentence is isomorphism of their
realizations.** -/
theorem structureIsoSetoid_r_iff_isIso {c d : StructureSpace baseLanguage.{u}}
    (hc : c ∈ ModelsOf densitySentence.{u}) (hd : d ∈ ModelsOf densitySentence.{u}) :
    (structureIsoSetoid baseLanguage.{u}).r c d ↔
      (codeRealization c).IsIso (codeRealization d) :=
  (@isIso_toRealization_iff ℕ ℕ c.toStructure d.toStructure
    (isTypeAssignment_of_mem_modelsOf_densitySentence hc)
    (isTypeAssignment_of_mem_modelsOf_densitySentence hd)).symm

/-- **The classes of coded models of the density sentence are the classes of their
realizations**: two coded models have the same class exactly when their realizations are
isomorphic. -/
theorem mk_eq_mk_iff_isIso {c d : ModelsOf densitySentence.{u}} :
    Quotient.mk (isoSetoid densitySentence.{u}) c = Quotient.mk (isoSetoid densitySentence) d ↔
      (codeRealization c.1).IsIso (codeRealization d.1) :=
  Quotient.eq.trans (isoSetoid_r_iff.trans (structureIsoSetoid_r_iff_isIso c.2 d.2))

end Density

end VaughtConjecture.MainTheorem

end
