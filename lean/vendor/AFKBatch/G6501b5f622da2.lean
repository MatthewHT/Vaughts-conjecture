-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.G99a568bc99f5b
import AFKBatch.Gf4ea621f161c7
import VaughtConjecture.Extension.SmallArityOne
import AFKBatch.G2fbf0719f4b32
import AFKBatch.Gede2e8602cda1
import AFKBatch.G00a8ce34eb7c1
import AFKBatch.G2021fa9b6b506
import AFKBatch.Gd535b871c3fd8


-- VaughtConjecture.Continuation.StableRecoveryAdmittedSelfSeed
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedBountiful
-- import VaughtConjecture.Extension.CoupledGatedExtensionCounterexample

/-!
# The admitted completion for self-seeds at the arity one

Roadmap, Layer 3, 3.1, (R6) (the completion below the full grade with a restricted catalogue at the
reading grades) and 3.3 (the (R4) cap); the generalization from the private type `P` of
`VaughtConjecture.Continuation.StableRecoveryAdmittedBountiful`.

Let `I` be a seed on three points whose two coatom types are equal to a legal stage type `T` on two
points, and `b` a cell of `T` of grade `2` (the cap; it has full scope).  The **admission with the
marker at the cap** (`Seed.admS I hLR b`) on the labellings of the doubled lower layer reads a
labelling `e` on the private copy (`Seed.privS`) and the donor copy (`Seed.donS`) of the cells of
`T`: if the private copy is in the **bottom class** (`Seed.InClassS`: `⊥` exactly at the cells of
grade `1`), the donor copy reads every cell of grade `2` at least as the private copy reads the cap
(the capped reading, which is capped correctness with the marker at the cap when the cells of
grade `1` are dead).

**The two hypotheses on `T`** (explicit; neither is a consequence of legality):

* `StageType.HasDeadLowCells T`: every cell of grade `1` reads itself at `⊥` (so every lawful
  labelling is `⊥` there);
* `StageType.HasTopFullCells T`: every cell of grade `2` is labelled `⊤`.

Under these (`Seed.isLegalBelowFullGrade_admittedLayerS`), the admitted layer at the grade `2` over
the doubled lower layer of the seed of `T` with itself is legal below the full grade: **one
completion per input**.  The lift provisions, for every prescription and every cap, from both
coatoms (`Seed.botProvisionS_left`, `Seed.capProvisionS_left`, `Seed.botProvisionS_right`,
`Seed.capProvisionS_right`), use:

* the raise `min (label of T) v` (lawful by the min-closure of lawful labellings, and `v` at every
  cell of grade `2` by `HasTopFullCells`);
* the lowering `min (private copy of the entry) m`, `m` the least donor value of the prescription
  at the cells of grade `2` (min-closure);
* capped correctness of the entry (the admission);
* the dead cells, for the agreement of the two copies at the common face (its cells have grade
  `1`), the bottom pattern of the class, and the lifts at the grade `1`.

The private type `P` is an instance (`GatedExtensionCounterexample.hasDeadLowCells_P`,
`GatedExtensionCounterexample.hasTopFullCells_P`).  **The gap** is exact at the type of
`VaughtConjecture.Extension.CoupledGatedExtensionCounterexample`: a legal type on two points with a
cell of grade `1` labelled `1` (`CoupledGatedExtensionCounterexample.not_hasDeadLowCells_P`); for
such types the fills above are not available (the two copies of a live cell need not agree, and the
donor's live cells are not requested), and neither the provision nor its failure is proved here.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ}

/-- Every cell of grade `1` of `T` **reads itself at `⊥`**: it is dead. -/
def HasDeadLowCells (T : StageType.{u} α n) : Prop :=
  ∀ z, T.toCellScheme.grade z = 1 →
    T.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥

/-- Every cell of grade `2` of `T` is **labelled `⊤`**. -/
def HasTopFullCells (T : StageType.{u} α n) : Prop :=
  ∀ z, T.toCellScheme.grade z = 2 → T.label z = ⊤

/-- A lawful labelling is `⊥` at a dead cell. -/
theorem HasDeadLowCells.eq_bot {T : StageType.{u} α n} (hT : T.HasDeadLowCells)
    {s : Fin T.card → Label.{u}} (hs : T.rows.IsLawful s) {z : Fin T.card}
    (hz : T.toCellScheme.grade z = 1) : s z = ⊥ := by
  have h := (hs.locality z).eq_bot (d := ⟨z, CellScheme.mem_below_gradedIndex _ z⟩) (hT z hz)
  simpa using h

end StageType

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right)

/-! ### Copies, class, admission -/

/-- The private copy of a labelling of the doubled lower layer. -/
noncomputable def privS (e : Fin (I.doubledLower hLR).card → Label.{u}) (z : Fin I.left.card) :
    Label.{u} :=
  e (Fin.castAdd _ (StageType.faceCell I.restrictFace_left z))

/-- The donor copy of a labelling of the doubled lower layer. -/
noncomputable def donS (e : Fin (I.doubledLower hLR).card → Label.{u}) (z : Fin I.left.card) :
    Label.{u} :=
  e (Fin.castAdd _ (StageType.faceCell (I.restrictFace_right_left hLR) z))

/-- The **bottom class**: `⊥` exactly at the cells of grade `1`. -/
def InClassS (s : Fin I.left.card → Label.{u}) : Prop :=
  ∀ z, s z = ⊥ ↔ I.left.toCellScheme.grade z = 1

/-- **The admission with the marker at the cap `b`**: in the bottom class of the private copy, the
donor copy reads every cell of grade `2` at least as the private copy reads the cap. -/
def admS (b : Fin I.left.card) (e : Fin (I.doubledLower hLR).card → Label.{u}) : Prop :=
  I.InClassS (I.privS hLR e) →
    ∀ y, I.left.toCellScheme.grade y = 2 → I.privS hLR e b ≤ I.donS hLR e y

/-- **The admitted layer** at the grade `2` over the doubled lower layer. -/
noncomputable abbrev admittedLayerS (b : Fin I.left.card) : Scheme.{u} 3 :=
  (I.doubledLower hLR).admittedFieldLayer 2 (I.admS hLR b) (I.not_univ_two_le_doubledLower hLR)

variable {I hLR}

/-- The cells of `T` have grade `1` or `2`. -/
theorem grade_one_or_two (z : Fin I.left.card) :
    I.left.toCellScheme.grade z = 1 ∨ I.left.toCellScheme.grade z = 2 := by
  have h0 : 0 < I.left.toCellScheme.grade z :=
    (I.left.isWellFormed.isWellFormed.gradedIndex_mem z).2.1
  have h2 := I.left.grade_le z
  omega

/-- A cell of `T` avoiding the last point has grade `1`. -/
theorem grade_eq_one_of_last_notMem {z : Fin I.left.card}
    (hz : Fin.last 1 ∉ I.left.toCellScheme.scope z) : I.left.toCellScheme.grade z = 1 := by
  have h0 : 0 < I.left.toCellScheme.grade z :=
    (I.left.isWellFormed.isWellFormed.gradedIndex_mem z).2.1
  have hc : I.left.toCellScheme.grade z ≤ #(I.left.toCellScheme.scope z) :=
    I.left.isWellFormed.isWellFormed.grade_le_card z
  have hs : I.left.toCellScheme.scope z ⊆ univ.erase (Fin.last 1) :=
    fun x hx ↦ mem_erase.mpr ⟨fun he ↦ hz (he ▸ hx), mem_univ x⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_univ _)] at this
  simp at this
  omega

/-- The constant `⊥` is admitted: it is not in the bottom class at the cap. -/
theorem admS_bot {b : Fin I.left.card} (hb : I.left.toCellScheme.grade b = 2) :
    I.admS hLR b (fun _ ↦ ⊥) :=
  fun hcl ↦ absurd ((hcl b).mp rfl) (by omega)

/-- The private copy of the orbit code is the orbit map of the private copy. -/
theorem privS_orbitCode (g : Fin (I.doubledLower hLR).card → Label.{u}) :
    I.privS hLR (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) =
      fun z ↦ orbitMap 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)
        (I.privS hLR g z) := by
  funext z
  simp only [privS, orbitCode_apply]
  rw [CellScheme.splice_of_le]
  exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans_le
    (Nat.lt_succ_iff.mp (I.grade_lt _))

/-- The donor copy of the orbit code is the orbit map of the donor copy. -/
theorem donS_orbitCode (g : Fin (I.doubledLower hLR).card → Label.{u}) :
    I.donS hLR (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) =
      fun z ↦ orbitMap 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)
        (I.donS hLR g z) := by
  funext z
  simp only [donS, orbitCode_apply]
  rw [CellScheme.splice_of_le]
  exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans_le
    (Nat.lt_succ_iff.mp (I.grade_lt _))

/-- **The orbit code of a labelling with the capped reading is admitted.** -/
theorem admS_orbitCode {b : Fin I.left.card} {g : Fin (I.doubledLower hLR).card → Label.{u}}
    (hT : ∀ y, I.left.toCellScheme.grade y = 2 → I.privS hLR g b ≤ I.donS hLR g y) :
    I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  intro _ y hy
  rw [privS_orbitCode, donS_orbitCode]
  exact monotone_orbitMap 2 _ (hT y hy)

/-- A labelling whose private copy is not in the bottom class has its orbit code admitted. -/
theorem admS_orbitCode_of_not {b : Fin I.left.card} {g : Fin (I.doubledLower hLR).card → Label.{u}}
    (hg : ¬ I.InClassS (I.privS hLR g)) :
    I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  intro hcl
  refine absurd (fun z ↦ ?_) hg
  rw [privS_orbitCode] at hcl
  have := hcl z
  simpa only [orbitMap_eq_bot_iff] using this

/-- The bottom class passes along an agreement capped at a positive cap. -/
theorem inClassS_of_min_eq {s t : Fin I.left.card → Label.{u}} {h : Label.{u}} (hh : ⊥ < h)
    (hst : ∀ z, min (s z) h = min (t z) h) (hs : I.InClassS s) : I.InClassS t := by
  intro z
  rw [← hs z]
  have e := hst z
  constructor
  · intro ht
    rw [ht, min_bot_left] at e
    rcases min_eq_bot.mp e with h' | h'
    · exact h'
    · exact absurd h' hh.ne'
  · intro hs'
    rw [hs', min_bot_left] at e
    rcases min_eq_bot.mp e.symm with h' | h'
    · exact h'
    · exact absurd h' hh.ne'

/-! ### Gluing, the coatom pairs, and the cells of grade `1` -/

variable (hd : I.left.HasDeadLowCells)
include hd

/-- **Gluing lawful labellings of `T` on the doubled lower layer**, `⊥` at the new cells. -/
theorem exists_glueS (hI : I.left.IsLegal) {sL sR : Fin I.left.card → Label.{u}}
    (hL : I.left.rows.IsLawful sL) (hR : I.left.rows.IsLawful sR) :
    ∃ g : Fin (I.doubledLower hLR).card → Label.{u}, (I.doubledLower hLR).rows.IsLawful g ∧
      I.privS hLR g = sL ∧ I.donS hLR g = sR ∧ ∀ i, g (Fin.natAdd _ i) = ⊥ := by
  obtain ⟨w, hw, hwL, hwR⟩ := I.exists_isLawful_glue hLR hL hR fun z hz ↦ by
    rw [hd.eq_bot hL (grade_eq_one_of_last_notMem hz),
      hd.eq_bot hR (grade_eq_one_of_last_notMem hz)]
  have hw1 (d : Fin I.amalgam.card) (hd1 : I.amalgam.toCellScheme.grade d = 1) : w d = ⊥ := by
    rcases I.eq_faceCell_or hLR d with h | h
    · rw [← h, hwL]
      rw [← h, StageType.grade_faceCell] at hd1
      exact hd.eq_bot hL hd1
    · rw [← h, hwR]
      rw [← h, StageType.grade_faceCell] at hd1
      exact hd.eq_bot hR hd1
  obtain ⟨c, hc⟩ := hI.isComplete ((univ : Finset (Fin 2)), 1)
    ⟨I.left.univ_mem_faces, one_pos, by simp⟩
  obtain ⟨i₀, -⟩ := Scheme.exists_fullCell_eq hc
  refine ⟨Fin.append w fun _ ↦ ⊥, Scheme.isLawful_appendFullCells (h := I.not_univ_le 1)
    ?_ (fun _ ↦ ?_) (fun i ↦ ?_) fun s hs ↦ ⟨i₀, ?_⟩, ?_, ?_, fun i ↦ Fin.append_right _ _ i⟩
  · convert hw using 1
    funext d
    exact Fin.append_left _ _ d
  · rw [Fin.append_right]
    exact isSelfVisible_bot _
  · convert TransformsTo.bot _ _ using 1
    funext t
    rw [Fin.append_right, min_bot_right]
  · rw [Fin.append_right]
    induction s using Fin.addCases with
    | left d =>
      rw [Fin.append_left, hw1 d (by
        rw [← Scheme.appendFullCellsScheme_grade_castAdd]; exact hs)]
    | right j => rw [Fin.append_right]
  · funext z
    exact (Fin.append_left _ _ _).trans (hwL z)
  · funext z
    exact (Fin.append_left _ _ _).trans (hwR z)

omit hd in
private theorem not_univ_one_le_erase {x : Fin 3} {g : ℕ} :
    ¬ ((univ : Finset (Fin 3)), 1) ≤ (univ.erase x, g) :=
  fun h ↦ Finset.notMem_erase x univ (h.1 (mem_univ x))

omit hd in
/-- The private copy of a labelling lawful below the private coatom pair is lawful on `T`. -/
theorem isLawful_privS {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    I.left.rows.IsLawful (I.privS hLR f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := I.amalgam.toScheme) (k := 1)
    (M := I.nFull 1) (r := I.lowerRow hLR) (h := I.not_univ_le 1) not_univ_one_le_erase).mp hf
  have hpair : ((univ.erase (Fin.last 2), 2) : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.left 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_left]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace I.restrictFace_left) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, I.left.grade_le d⟩

omit hd in
/-- The donor copy of a labelling lawful below the donor coatom pair is lawful on `T`. -/
theorem isLawful_donS {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    I.left.rows.IsLawful (I.donS hLR f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := I.amalgam.toScheme) (k := 1)
    (M := I.nFull 1) (r := I.lowerRow hLR) (h := I.not_univ_le 1) not_univ_one_le_erase).mp hf
  have hpair : ((univ.erase (Fin.castSucc (Fin.last 1)), 2) : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.right 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_right]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace (I.restrictFace_right_left hLR)) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, I.left.grade_le d⟩

omit hd in
/-- A cell below the private coatom pair is a private copy. -/
theorem exists_left_of_mem_belowS {d : Fin (I.doubledLower hLR).card}
    (hdm : d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2)) :
    ∃ z, d = Fin.castAdd _ (StageType.faceCell I.restrictFace_left z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hdm.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ (Fin.last 2)))
  | left e =>
    have h : I.amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.left 1) := by
      have h' := hdm.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_left]
      exact h'
    exact ⟨I.doublingCell hLR e, by rw [I.faceCell_left_of_subset hLR h]⟩

omit hd in
/-- A cell below the donor coatom pair is a donor copy. -/
theorem exists_right_of_mem_belowS {d : Fin (I.doubledLower hLR).card}
    (hdm : d ∈ (I.doubledLower hLR).toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2)) :
    ∃ z, d = Fin.castAdd _ (StageType.faceCell (I.restrictFace_right_left hLR) z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hdm.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ _))
  | left e =>
    have h : I.amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.right 1) := by
      have h' := hdm.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_right]
      exact h'
    exact ⟨I.doublingCell hLR e, by rw [I.faceCell_right_of_subset hLR h]⟩

omit hd in
/-- The private copies lie below the private coatom pair. -/
theorem left_mem_belowS (z : Fin I.left.card) :
    Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left z) ∈
      (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2) := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨(StageType.scope_faceCell I.restrictFace_left z).trans_subset
    ((map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_left (m := 1)).subset),
    (StageType.grade_faceCell I.restrictFace_left z).trans_le (I.left.grade_le z)⟩

omit hd in
/-- The donor copies lie below the donor coatom pair. -/
theorem right_mem_belowS (z : Fin I.left.card) :
    Fin.castAdd (I.nFull 1) (StageType.faceCell (I.restrictFace_right_left hLR) z) ∈
      (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨(StageType.scope_faceCell (I.restrictFace_right_left hLR) z).trans_subset
    ((map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_right (m := 1)).subset),
    (StageType.grade_faceCell (I.restrictFace_right_left hLR) z).trans_le (I.left.grade_le z)⟩

/-- The cells of grade `1` of the doubled lower layer read themselves at `⊥`. -/
theorem row_self_eq_bot_lowerS {s : Fin (I.doubledLower hLR).card}
    (hs : (I.doubledLower hLR).toCellScheme.grade s = 1) :
    (I.doubledLower hLR).rows.row s ⟨s, CellScheme.mem_below_gradedIndex _ s⟩ = ⊥ := by
  have hD := I.isDoubling_doubledLower hLR
  rw [← Scheme.rowAt_of_mem, hD.rowAt_eq s s (CellScheme.mem_below_gradedIndex _ s)]
  have hz : I.left.toCellScheme.grade (I.lowerCell hLR s) = 1 := (hD.grade_eq s).trans hs
  rw [Scheme.rowAt_of_mem (CellScheme.mem_below_gradedIndex _ _)]
  exact hd _ hz

/-- A labelling lawful below a pair is `⊥` at the cells of grade `1` below it. -/
theorem eq_bot_lowerS {X : Finset (Fin 3) × ℕ} {w : Fin (I.doubledLower hLR).card → Label.{u}}
    (hw : (I.doubledLower hLR).rows.IsLawfulBelow X (fun d ↦ w d))
    {s : Fin (I.doubledLower hLR).card} (hsX : s ∈ (I.doubledLower hLR).toCellScheme.below X)
    (hs : (I.doubledLower hLR).toCellScheme.grade s = 1) : w s = ⊥ := by
  have h := ((CellScheme.Rows.isLawfulBelow_iff_forall.mp hw).2.1 s hsX).eq_bot
    (d := ⟨s, CellScheme.mem_below_gradedIndex _ s⟩) (row_self_eq_bot_lowerS hd hs)
  simpa using h

/-- **The lifts of the doubled lower layer at the grade `1`**: the cells there are dead. -/
theorem cappedLift_lowerS_one (U : Finset (Fin 3)) :
    (I.doubledLower hLR).rows.CappedLift (X := (U, 1)) (Y := ((univ : Finset (Fin 3)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  rw [CellScheme.Rows.cappedLift_iff_forall_exists]
  intro c _ p q hp hq _
  have hpos (d : Fin (I.doubledLower hLR).card) : 0 < (I.doubledLower hLR).toCellScheme.grade d :=
    ((I.isWellFormed_doubledLower hLR).isWellFormed.gradedIndex_mem d).2.1
  have hbot {X : Finset (Fin 3) × ℕ} (hX : X.2 = 1)
      {r : (I.doubledLower hLR).toCellScheme.below X → Label.{u}}
      (hr : (I.doubledLower hLR).rows.IsLawfulBelow X r) (d) : r d = ⊥ := by
    have h := eq_bot_lowerS hd (CellScheme.Rows.isLawfulBelow_extendBot.mpr hr) d.2
      (le_antisymm (d.2.2.trans hX.le) (hpos d.1))
    rwa [CellScheme.Rows.extendBot_of_mem r d.2] at h
  refine ⟨fun _ ↦ ⊥, CellScheme.Rows.isLawfulBelow_const_bot _, fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [hbot rfl hq d]
  · exact (hbot rfl hp d).symm

/-! ### The lift provisions -/

variable {b : Fin I.left.card}

/-- The cells of grade at most `2` of the doubled lower layer: copies, and the dead new cells. -/
theorem min_eq_of_copiesS {W a : Fin (I.doubledLower hLR).card → Label.{u}} {h : Label.{u}}
    (ha : (I.doubledLower hLR).rows.IsLawful a) (hWN : ∀ i, W (Fin.natAdd _ i) = ⊥)
    (hL : ∀ z, min (I.privS hLR W z) h = min (I.privS hLR a z) h)
    (hR : ∀ z, min (I.donS hLR W z) h = min (I.donS hLR a z) h)
    (d : Fin (I.doubledLower hLR).card) : min (W d) h = min (a d) h := by
  induction d using Fin.addCases with
  | right i =>
    rw [hWN, eq_bot_lowerS hd (ha.isLawfulBelow ((univ : Finset (Fin 3)), 2))
      (s := Fin.natAdd _ i) ⟨subset_univ _,
        (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le.trans (by omega)⟩
      (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)]
  | left e =>
    rcases I.eq_faceCell_or hLR e with he | he
    · rw [← he]; exact hL _
    · rw [← he]; exact hR _

/-- **The lift provision at the cap `⊥` from the private coatom**: the raise of `T`'s labelling to
the private cap value on the donor copy. -/
theorem botProvisionS_left (hI : I.left.IsLegal) (ht : I.left.HasTopFullCells)
    (hb : I.left.toCellScheme.grade b = 2) {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL := isLawful_privS hf
  have hvs : IsSelfVisible 2 (I.privS hLR f b) := hb ▸ hsL.orderly b
  have hD : I.left.rows.IsLawful fun z ↦ min (I.left.label z) (I.privS hLR f b) :=
    I.left.isLawful.min_const_of_isSelfVisible (K := 2) (fun d ↦ I.left.grade_le d) hvs
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glueS hd hI hsL hD
  refine ⟨g, hg.isLawfulBelow _, fun d hdm ↦ ?_, admS_orbitCode fun y hy ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_belowS hdm
    exact congrFun hgL z
  · rw [hgL, hgR]
    simp only [ht y hy, min_top_left, le_refl]

/-- **The lift provision at a positive cap from the private coatom**: the donor copy of the entry,
or the raise when the prescription is in the bottom class and the entry reads a cell of grade `2`
of the donor below the private cap of the prescription (then all values involved lie at least at
`h`, by capped correctness of the entry). -/
theorem capProvisionS_left (hI : I.left.IsLegal) (ht : I.left.HasTopFullCells)
    (hb : I.left.toCellScheme.grade b = 2) {h : Label.{u}} (hbh : ⊥ < h)
    {a : Fin (I.doubledLower hLR).card → Label.{u}} (ha : (I.doubledLower hLR).rows.IsLawful a)
    (hA : I.admS hLR b a) {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, (I.doubledLower hLR).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsL := isLawful_privS hf
  have heL := isLawful_privS (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have heR := isLawful_donS (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hagL (z : Fin I.left.card) : min (I.privS hLR f z) h = min (I.privS hLR a z) h :=
    hfa _ (left_mem_belowS z)
  obtain ⟨D, hD, hDa, hDT⟩ : ∃ D : Fin I.left.card → Label.{u}, I.left.rows.IsLawful D ∧
      (∀ z, min (D z) h = min (I.donS hLR a z) h) ∧
      (I.InClassS (I.privS hLR f) → ∀ y, I.left.toCellScheme.grade y = 2 →
        I.privS hLR f b ≤ D y) := by
    by_cases hraise : I.InClassS (I.privS hLR f) ∧
        ¬ ∀ y, I.left.toCellScheme.grade y = 2 → I.privS hLR f b ≤ I.donS hLR a y
    · obtain ⟨hcl, hnot⟩ := hraise
      have hcorr := hA (inClassS_of_min_eq hbh hagL hcl)
      push Not at hnot
      obtain ⟨y₀, hy₀, hlt⟩ := hnot
      have hhe : h ≤ I.privS hLR a b :=
        GatedExtensionCounterexample.le_of_min_eq_of_lt ((hcorr y₀ hy₀).trans_lt hlt) (hagL b)
      have hsh : h ≤ I.privS hLR f b := hhe.trans ((hcorr y₀ hy₀).trans hlt.le)
      have hvs : IsSelfVisible 2 (I.privS hLR f b) := hb ▸ hsL.orderly b
      refine ⟨fun z ↦ min (I.left.label z) (I.privS hLR f b),
        I.left.isLawful.min_const_of_isSelfVisible (K := 2) (fun d ↦ I.left.grade_le d) hvs,
        fun z ↦ ?_, fun _ y hy ↦ by simp only [ht y hy, min_top_left, le_refl]⟩
      rcases grade_one_or_two z with hz | hz
      · simp only
        rw [hd.eq_bot I.left.isLawful hz, min_bot_left, hd.eq_bot heR hz]
      · simp only
        rw [ht z hz, min_top_left, min_eq_right hsh, min_eq_right (hhe.trans (hcorr z hz))]
    · exact ⟨I.donS hLR a, heR, fun _ ↦ rfl, fun hcl ↦ not_not.mp fun hc ↦ hraise ⟨hcl, hc⟩⟩
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glueS hd hI hsL hD
  refine ⟨g, hg.isLawfulBelow _, fun d hdm ↦ ?_,
    fun d _ ↦ min_eq_of_copiesS hd ha hgN (fun z ↦ by rw [hgL]; exact hagL z)
      (fun z ↦ by rw [hgR]; exact hDa z) d, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_belowS hdm
    exact congrFun hgL z
  · by_cases hcl : I.InClassS (I.privS hLR f)
    · exact admS_orbitCode fun y hy ↦ by rw [hgL, hgR]; exact hDT hcl y hy
    · exact admS_orbitCode_of_not (by rw [hgL]; exact hcl)

/-- **The lift provision at the cap `⊥` from the donor coatom**: `⊥` on the private copy. -/
theorem botProvisionS_right (hI : I.left.IsLegal) (hb : I.left.toCellScheme.grade b = 2)
    {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glueS hd hI
    (CellScheme.Rows.isLawful_const_bot (R := I.left.rows)) (isLawful_donS hf)
  refine ⟨g, hg.isLawfulBelow _, fun d hdm ↦ ?_, admS_orbitCode_of_not ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_belowS hdm
    exact congrFun hgR z
  · rw [hgL]
    exact fun hcl ↦ absurd ((hcl b).mp rfl) (by omega)

/-- **The lift provision at a positive cap from the donor coatom**: the private copy of the entry,
or its lowering to the least donor value of the prescription at the cells of grade `2` when the
entry is in the bottom class and reads its private cap above a donor value of the prescription
(then that least value lies at least at `h`). -/
theorem capProvisionS_right (hI : I.left.IsLegal) (hb : I.left.toCellScheme.grade b = 2)
    {h : Label.{u}} {a : Fin (I.doubledLower hLR).card → Label.{u}}
    (ha : (I.doubledLower hLR).rows.IsLawful a) (hA : I.admS hLR b a)
    {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ (I.doubledLower hLR).toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2), min (f d) h = min (a d) h) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      (∀ d, (I.doubledLower hLR).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admS hLR b (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsR := isLawful_donS hf
  have heL := isLawful_privS (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hagR (z : Fin I.left.card) : min (I.donS hLR f z) h = min (I.donS hLR a z) h :=
    hfa _ (right_mem_belowS z)
  set F : Finset (Fin I.left.card) := univ.filter fun y ↦ I.left.toCellScheme.grade y = 2
  have hbF : b ∈ F := mem_filter.mpr ⟨mem_univ _, hb⟩
  obtain ⟨L, hL, hLa, hLT⟩ : ∃ L : Fin I.left.card → Label.{u}, I.left.rows.IsLawful L ∧
      (∀ z, min (L z) h = min (I.privS hLR a z) h) ∧
      (I.InClassS L → ∀ y, I.left.toCellScheme.grade y = 2 → L b ≤ I.donS hLR f y) := by
    by_cases hlow : I.InClassS (I.privS hLR a) ∧
        ¬ ∀ y, I.left.toCellScheme.grade y = 2 → I.privS hLR a b ≤ I.donS hLR f y
    · obtain ⟨hcl, hnot⟩ := hlow
      have hcorr := hA hcl
      push Not at hnot
      obtain ⟨y₀, hy₀, hlt⟩ := hnot
      have hhy : h ≤ I.donS hLR f y₀ := GatedExtensionCounterexample.le_of_min_eq_of_lt
        (hlt.trans_le (hcorr y₀ hy₀)) (hagR y₀).symm
      have hhe : h ≤ I.privS hLR a b := hhy.trans hlt.le
      have hge (y : Fin I.left.card) (hy : I.left.toCellScheme.grade y = 2) :
          h ≤ I.donS hLR f y := by
        have e := hagR y
        rw [min_eq_right (hhe.trans (hcorr y hy))] at e
        exact min_eq_right_iff.mp e
      set m := F.inf' ⟨b, hbF⟩ (I.donS hLR f)
      have hm : h ≤ m := le_inf' _ _ fun y hy ↦ hge y (mem_filter.mp hy).2
      have hmv : IsSelfVisible 2 m := by
        obtain ⟨y, hy, hym⟩ := exists_mem_eq_inf' ⟨b, hbF⟩ (I.donS hLR f)
        have hm' : m = I.donS hLR f y := hym
        rw [hm']
        exact (mem_filter.mp hy).2 ▸ hsR.orderly y
      refine ⟨fun z ↦ min (I.privS hLR a z) m,
        heL.min_const_of_isSelfVisible (K := 2) (fun d ↦ I.left.grade_le d) hmv,
        fun z ↦ ?_, fun _ y hy ↦
          (min_le_right _ _).trans
            (inf'_le (I.donS hLR f) (show y ∈ F from mem_filter.mpr ⟨mem_univ _, hy⟩))⟩
      simp only
      rw [min_assoc, min_eq_right hm]
    · exact ⟨I.privS hLR a, heL, fun _ ↦ rfl, fun hcl ↦ not_not.mp fun hc ↦ hlow ⟨hcl, hc⟩⟩
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glueS hd hI hL hsR
  refine ⟨g, hg.isLawfulBelow _, fun d hdm ↦ ?_,
    fun d _ ↦ min_eq_of_copiesS hd ha hgN (fun z ↦ by rw [hgL]; exact hLa z)
      (fun z ↦ by rw [hgR]; exact hagR z) d, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_belowS hdm
    exact congrFun hgR z
  · by_cases hcl : I.InClassS L
    · exact admS_orbitCode fun y hy ↦ by rw [hgL, hgR]; exact hLT hcl y hy
    · exact admS_orbitCode_of_not (by rw [hgL]; exact hcl)

/-! ### The admitted completion -/

omit hd in
private theorem erase_ne_univS (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

omit hd in
/-- The private copy of the cap lies at the private coatom pair. -/
theorem gradedIndex_left_cap (hb : I.left.toCellScheme.grade b = 2) :
    (I.doubledLower hLR).toCellScheme.gradedIndex
      (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left b)) =
        (univ.erase (Fin.last 2), 2) := by
  have hs : I.left.toCellScheme.scope b = univ :=
    congrArg Prod.fst (I.left.gradedIndex_eq_univ_of_grade_eq hb)
  refine (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (Prod.ext ?_ ?_)
  · exact (StageType.scope_faceCell I.restrictFace_left b).trans
      (by rw [hs]; exact Coatom.univ_map_left (m := 1))
  · exact (StageType.grade_faceCell I.restrictFace_left b).trans hb

omit hd in
/-- The donor copy of the cap lies at the donor coatom pair. -/
theorem gradedIndex_right_cap (hb : I.left.toCellScheme.grade b = 2) :
    (I.doubledLower hLR).toCellScheme.gradedIndex
      (Fin.castAdd (I.nFull 1) (StageType.faceCell (I.restrictFace_right_left hLR) b)) =
        (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  have hs : I.left.toCellScheme.scope b = univ :=
    congrArg Prod.fst (I.left.gradedIndex_eq_univ_of_grade_eq hb)
  refine (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans (Prod.ext ?_ ?_)
  · exact (StageType.scope_faceCell (I.restrictFace_right_left hLR) b).trans
      (by rw [hs]; exact Coatom.univ_map_right (m := 1))
  · exact (StageType.grade_faceCell (I.restrictFace_right_left hLR) b).trans hb

/-- **The lift from the private coatom into the admitted layer.** -/
theorem cappedLift_admittedLayerS_left (hI : I.left.IsLegal) (ht : I.left.HasTopFullCells)
    (hb : I.left.toCellScheme.grade b = 2) :
    (I.admittedLayerS hLR b).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_doubledLower hLR)
    (I.isConsistent_doubledLower hLR hI) (admS_bot hb) (erase_ne_univS _)
    ⟨_, gradedIndex_left_cap hb⟩ (cappedLift_lowerS_one hd _)
    (fun _ hf ↦ botProvisionS_left hd hI ht hb hf)
    (fun _ _ _ hbh _ ha hA _ hf hfa ↦ capProvisionS_left hd hI ht hb hbh ha hA hf hfa)

/-- **The lift from the donor coatom into the admitted layer.** -/
theorem cappedLift_admittedLayerS_right (hI : I.left.IsLegal)
    (hb : I.left.toCellScheme.grade b = 2) :
    (I.admittedLayerS hLR b).rows.CappedLift
      (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_doubledLower hLR)
    (I.isConsistent_doubledLower hLR hI) (admS_bot hb) (erase_ne_univS _)
    ⟨_, gradedIndex_right_cap hb⟩ (cappedLift_lowerS_one hd _)
    (fun _ hf ↦ botProvisionS_right hd hI hb hf)
    (fun _ _ _ _ _ ha hA _ hf hfa ↦ capProvisionS_right hd hI hb ha hA hf hfa)

/-- **The admitted completion at the arity one for a self-seed.**  For a seed whose two coatom
types equal a legal type `T` on two points whose cells of grade `1` are dead and whose cells of
grade `2` are labelled `⊤`, and a cap `b` of grade `2`, the admitted layer at the grade `2` over the
doubled lower layer (admission: capped reading with the marker at the cap) is legal below the full
grade. -/
theorem isLegalBelowFullGrade_admittedLayerS (hI : I.left.IsLegal) (ht : I.left.HasTopFullCells)
    (hb : I.left.toCellScheme.grade b = 2) :
    (I.admittedLayerS hLR b).IsLegalBelowFullGrade :=
  I.isLegalBelowFullGrade_admittedDoubledLower hLR hI (admS_bot hb)
    (I.isBountiful_admittedDoubledLower hLR (cappedLift_lowerS_one hd _)
      (cappedLift_lowerS_one hd _)
      (cappedLift_admittedLayerS_left hd hI ht hb) (cappedLift_admittedLayerS_right hd hI hb))

end Seed

/-! ### The private type `P` is an instance; the gap -/

namespace GatedExtensionCounterexample

/-- The cells of grade `1` of `P` are dead. -/
theorem hasDeadLowCells_P (α : Ordinal.{u}) : (P α).HasDeadLowCells := fun _ hz ↦
  row_self_eq_bot_P hz

/-- The cells of grade `2` of `P` are labelled `⊤`. -/
theorem hasTopFullCells_P (α : Ordinal.{u}) : (P α).HasTopFullCells := by
  have key : ∀ z : Fin 5, cellGrade z = 2 → labelling (⊤ : Label.{u}) ⊤ z = ⊤ := by
    intro z
    fin_cases z <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  exact fun z hz ↦ key z hz

/-- **The admitted completion for the seed of `P` with itself, at either cap**, from the general
theorem. -/
theorem isLegalBelowFullGrade_admittedLayerS_P (β : Ordinal.{u}) {b : Fin 5}
    (hb : cellGrade b = 2) :
    ((seedP β).admittedLayerS rfl b).IsLegalBelowFullGrade :=
  Seed.isLegalBelowFullGrade_admittedLayerS (hasDeadLowCells_P β) (isLegal_P β)
    (hasTopFullCells_P β) hb

end GatedExtensionCounterexample

namespace CoupledGatedExtensionCounterexample

/-- **The gap**: the legal type `P α` of the coupled gate counterexample (a cell of graded index
`(univ, 1)` labelled `1`) does not have dead cells of grade `1`. -/
theorem not_hasDeadLowCells_P (α : Ordinal.{u}) (hα : 1 < α) : ¬ (P α hα).HasDeadLowCells := by
  intro h
  have := h.eq_bot (P α hα).isLawful (z := (2 : Fin 5)) rfl
  exact absurd this (by
    change (1 : Label.{u}) ≠ ⊥
    exact WithBot.coe_ne_bot)

end CoupledGatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Extension.CapRequests
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.Basic

/-!
# Cap requests: correctness of a state capped at a cap

Roadmap, Layer 3 (3.3: the private cap, the marker and the references of (R3) and (R4)).

A *state* is a labelling `s : ι → Label` of a family of cells `ι` (in the application, the cells
of the amalgam of a context and a donor).  **Cap requests** (`CapRequests ι`) fix:

* a cell `cap` (the private cap) and a threshold `N` (its grade in the application);
* a marker offset `R < N` and a cell `marker` (the marker);
* three sets of cells `Z`, `F` and `T` (the cells of the donor labelled `⊥`, proper, and `⊤`);
* for every cell `f` a reference cell `ref f` and an offset `off f`.

Write `c = s cap` and `vR N i` for visibility replacement at threshold `N` with value `i`.  The
**reference value** of `f` is `min (vR N (off f) (s (ref f))) c` (`CapRequests.refValue`) and the
**marker value** is `min (vR N R (s marker)) c` (`CapRequests.markerValue`).  The state is
**correct** (`CapRequests.IsCorrect`) when, everything capped at `c`,

* `min (s z) c = ⊥` for `z ∈ Z`;
* `min (s f) c` is the reference value of `f`, for `f ∈ F`;
* the marker value is at most `min (s y) c`, for `y ∈ T`.

**The marker convention.**  The marker is a datum of the requests, and where it sits decides what
correctness asks on `T`, hence what a construction of correct states must deliver.

* **The marker a separate cell below the cap** (the intended convention).  In (R4) it is a cell
  labelled `λ + i` with `i < N` (`λ` zero or a limit), so the marker value is `λ + R` under a cap
  at least `λ + R`, and correctness asks `λ + R ≤ s y` on `T`, strictly less than the capped
  reading when `λ + R` is below the cap.  In (R3) it is a cell labelled `⊤` (the marker of the top
  cap, a cell below it at which the row of the cap is least among the cells labelled `⊤`).
* **The marker at the cap** (the degenerate convention).  If the value of the cap is self-visible
  at `N`, the marker value is the value of the cap (`CapRequests.markerValue_of_marker_eq_cap`),
  and correctness on `T` is the **capped reading** `s cap ≤ s y`
  (`CapRequests.isCorrect_iff_of_marker_eq_cap`).  It asks the most: a state correct with the
  marker at the cap is correct for every marker (`CapRequests.IsCorrect.of_marker_eq_cap`), and a
  state reading a cell of `T` below its own cap is not correct with the marker at the cap.

## The algebra of correctness

Each item below is compiled in this file (theorem named).

* **The bottom cases** (`CapRequests.isCorrect_of_cap_eq_bot`, `CapRequests.isCorrect_bot`): a
  state whose cap is `⊥` is correct, the constant `⊥` state in particular.
* **Capping** (`CapRequests.IsCorrect.cap`): for `h` self-visible at `N` and offsets at most `N`
  on `F`, capping a correct state at `h` keeps it correct.
* **Transformations** (`CapRequests.IsCorrect.map`, `CapRequests.IsCorrect.of_transformsTo`): for
  a witness `(g, σ)` (`Label.IsWitness`), the state `d ↦ min (σ (s d)) (g (grade d))` of a correct
  state `s` is correct, provided the requests are graded (`CapRequests.IsGraded`): `N` is at most
  the grade of the cap, the offsets on `F` are at most `N`, and the cells of `Z`, `F` and `T`, the
  references of `F` and the marker have grade at most that of the cap.  Where the shifter at a
  reference value does not commute with visibility replacement at `N`, it exceeds the suppressor
  at `N`, and both sides are the capped cap; elsewhere it commutes.  No bottom reflection and no
  orderliness of the state is needed.  For a witness bounded by a grade `K ≥ N`
  (`IsWitness (stepSuppressor K) σ`) the plain image `σ ∘ s` is correct, with no grades at all
  (`CapRequests.IsCorrect.comp`); this covers the orbit code at a grade at least `N`.
* **The actual state** (`CapRequests.isCorrect_of_forall`, `CapRequests.isCorrect_actual`): a
  state that is `⊥` on `Z`, at least the marker value on `T`, and reads every `f ∈ F` in the block
  of its reference, `s (ref f) = μ + k` with `k < N` and `s f = μ + off f` (`μ` zero or a limit),
  is correct; for a stage type, its own labels.  With cap and marker `⊤`, correctness is exactly
  `⊥` on `Z`, `⊤` on `T` and `s f = vR N (off f) (s (ref f))` on `F`
  (`CapRequests.isCorrect_iff_of_eq_top`), so two correct states with cap and marker `⊤` that agree
  at the references agree on `Z`, `F` and `T` (`CapRequests.IsCorrect.eq_of_eq_top`).

## The readings

* **(R3), cap and marker `⊤`** (`CapRequests.IsCorrect.eq_top_of_mem_T`): every cell of `T` is
  `⊤`; every cell of `Z` is `⊥` as soon as the cap is not `⊥`
  (`CapRequests.IsCorrect.eq_bot_of_mem_Z`).
* **(R4), a proper cap** (`CapRequests.IsCorrect.label_eq`, `CapRequests.IsCorrect.le_label`,
  `CapRequests.IsCorrect.lt_label`): if the reference of `f ∈ F` is `μ + k` with `k < N` and
  `μ + off f` is below the cap, then `s f = μ + off f`; if the marker is `λ + i` with `λ` zero or
  a limit, `i < N` and `λ + R` at most the cap, then every `y ∈ T` has `λ + R ≤ s y`, so
  `γ < s y` for every `γ < λ + R`.  At a cap at least `λ + N`, the first applies to every block
  `μ ≤ λ` and offset below `N` (`CapRequests.IsCorrect.label_eq_of_le`).

## The bottom class and admission

A state is **in the bottom class** `ZA` on a set of cells `B` (`InBottomClass B ZA s`) when its
`⊥` cells in `B` are exactly those of `ZA`.  A state is **admitted** by the requests
(`CapRequests.Admits`) when it is correct as soon as it is in the class.  Admission holds at the
constant `⊥` state (`CapRequests.admits_bot`), is kept by capping
(`CapRequests.Admits.cap`), and by the state of a transformation whose shifter reflects `⊥` and
whose suppressor is not `⊥` at the grades of `B` (`CapRequests.Admits.map`, through
`inBottomClass_map_iff`).  Without bottom reflection the class of the transformed state says
nothing about the class of the source, so admission is not kept by every transformation: a
transformation may send to `⊥` a positive value at a cell of `ZA`.

## References

Visibility replacement and witnesses are [Kni26, Definitions 2.2.3 and 2.3.9].  The correctness
relation is a capped variant of the correctness of [Kni26, Definition 8.3.1]: references are read
in their block, the marker at the offset `R`, and everything under the cap.
-/

universe u

namespace VaughtConjecture

open Label

/-- **Cap requests** on a family of cells `ι`: the cap and its threshold `N`, the marker offset
`R < N`, the cells `Z`, `F`, `T` to be read as `⊥`, exactly, and from below, the reference cell and
the offset of each cell, and the marker. -/
structure CapRequests (ι : Type*) where
  /-- The cap. -/
  cap : ι
  /-- The threshold of the cap. -/
  N : ℕ
  /-- The marker offset. -/
  R : ℕ
  /-- The marker offset is below the threshold. -/
  R_lt_N : R < N
  /-- The cells read as `⊥` under the cap. -/
  Z : Set ι
  /-- The cells read exactly under the cap, through their references. -/
  F : Set ι
  /-- The cells read from below under the cap, through the marker. -/
  T : Set ι
  /-- The reference cell of a cell. -/
  ref : ι → ι
  /-- The offset of a cell. -/
  off : ι → ℕ
  /-- The marker. -/
  marker : ι

namespace CapRequests

variable {ι : Type*} (r : CapRequests ι) {s s' : ι → Label.{u}}

/-- The **reference value** of a cell `f` in a state `s`: the visibility replacement at `N` with
the offset of `f` of the value at the reference cell, capped at the cap. -/
noncomputable def refValue (s : ι → Label.{u}) (f : ι) : Label.{u} :=
  min (visibilityReplace r.N (r.off f) (s (r.ref f))) (s r.cap)

/-- The **marker value** of a state `s`: the visibility replacement at `N` with value `R` of the
value at the marker, capped at the cap. -/
noncomputable def markerValue (s : ι → Label.{u}) : Label.{u} :=
  min (visibilityReplace r.N r.R (s r.marker)) (s r.cap)

/-- A state is **correct** for the requests: capped at the cap, it is `⊥` on `Z`, the reference
value on `F`, and at least the marker value on `T`. -/
structure IsCorrect (s : ι → Label.{u}) : Prop where
  /-- The cells of `Z` are `⊥` under the cap. -/
  eq_bot : ∀ z ∈ r.Z, min (s z) (s r.cap) = ⊥
  /-- The cells of `F` are their reference values under the cap. -/
  eq_refValue : ∀ f ∈ r.F, min (s f) (s r.cap) = r.refValue s f
  /-- The cells of `T` are at least the marker value under the cap. -/
  markerValue_le : ∀ y ∈ r.T, r.markerValue s ≤ min (s y) (s r.cap)

/-- The requests are **graded** by `grade`: the threshold is at most the grade of the cap, the
offsets of `F` are at most the threshold, and the requested cells, the references of `F` and the
marker have grade at most that of the cap. -/
structure IsGraded (grade : ι → ℕ) : Prop where
  /-- The threshold is at most the grade of the cap. -/
  le_grade_cap : r.N ≤ grade r.cap
  /-- The offsets of `F` are at most the threshold. -/
  off_le : ∀ f ∈ r.F, r.off f ≤ r.N
  /-- The cells of `Z` lie at most at the grade of the cap. -/
  grade_le_of_mem_Z : ∀ z ∈ r.Z, grade z ≤ grade r.cap
  /-- The cells of `F` lie at most at the grade of the cap. -/
  grade_le_of_mem_F : ∀ f ∈ r.F, grade f ≤ grade r.cap
  /-- The cells of `T` lie at most at the grade of the cap. -/
  grade_le_of_mem_T : ∀ y ∈ r.T, grade y ≤ grade r.cap
  /-- The references of `F` lie at most at the grade of the cap. -/
  grade_ref_le : ∀ f ∈ r.F, grade (r.ref f) ≤ grade r.cap
  /-- The marker lies at most at the grade of the cap. -/
  grade_marker_le : grade r.marker ≤ grade r.cap

variable {r}

/-! ### The bottom cases -/

/-- A state whose cap is `⊥` is correct. -/
theorem isCorrect_of_cap_eq_bot (h : s r.cap = ⊥) : r.IsCorrect s where
  eq_bot _ _ := by rw [h, min_bot_right]
  eq_refValue _ _ := by rw [refValue, h, min_bot_right, min_bot_right]
  markerValue_le _ _ := by rw [markerValue, h, min_bot_right]; exact bot_le

variable (r) in
/-- The constant `⊥` state is correct. -/
theorem isCorrect_bot : r.IsCorrect fun _ ↦ (⊥ : Label.{u}) :=
  isCorrect_of_cap_eq_bot rfl

/-! ### Capping -/

/-- Two labels capped at one cap: their minimum, capped. -/
private theorem min_min_cap (a b h : Label.{u}) : min (min a b) h = min (min a h) (min b h) :=
  inf_inf_distrib_right a b h

/-- **Capping keeps correctness**: for offsets of `F` at most `N` and a label `h` self-visible at
`N`, the state `s` capped at `h` is correct when `s` is. -/
theorem IsCorrect.cap (hs : r.IsCorrect s) (hoff : ∀ f ∈ r.F, r.off f ≤ r.N) {h : Label.{u}}
    (hh : IsSelfVisible r.N h) : r.IsCorrect fun d ↦ min (s d) h where
  eq_bot z hz := by
    rw [← min_min_cap, hs.eq_bot z hz, min_eq_left bot_le]
  eq_refValue f hf := by
    rw [← min_min_cap, hs.eq_refValue f hf]
    dsimp only [refValue]
    rw [visibilityReplace_min_of_isSelfVisible (hoff f hf) hh, min_min_cap]
  markerValue_le y hy := by
    dsimp only [markerValue]
    rw [← min_min_cap, visibilityReplace_min_of_isSelfVisible r.R_lt_N.le hh,
      ← min_min_cap]
    exact min_le_min_right _ (hs.markerValue_le y hy)

/-! ### Transformations -/

section Map

variable {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}

/-- Two caps, the second below the second argument of the first: the first argument and the
second cap. -/
private theorem min_min_min_of_le {a b c e : Label.{u}} (h : e ≤ b) :
    min (min a b) (min c e) = min a (min c e) := by
  rw [min_assoc, min_eq_right ((min_le_right c e).trans h)]

/-- **A shifter under a cap at the threshold**: for a witness `(g, σ)`, `N ≤ K`, `i ≤ N` and
`e ≥ g K`, replacing at `N` with value `i` the shifted value `σ x` capped at `e`, or shifting the
replaced value, gives the same label under the cap `min c (g K)`. -/
private theorem IsWitness.min_visibilityReplace (hw : IsWitness g σ) {N K i : ℕ} (hNK : N ≤ K)
    (hi : i ≤ N) (x c : Label.{u}) {e : Label.{u}} (he : g K ≤ e) :
    min (visibilityReplace N i (min (σ x) e)) (min c (g K)) =
      min (σ (visibilityReplace N i x)) (min c (g K)) := by
  have hgK : IsSelfVisible N (g K) := (hw.isSelfVisible K).mono hNK
  have hgN : IsSelfVisible N (g N) := hw.isSelfVisible N
  -- the replaced cap `e` stays above `g K`
  have hve : g K ≤ visibilityReplace N i e :=
    (hgK.visibilityReplace_eq i).symm.le.trans (monotone_visibilityReplace hi he)
  rw [visibilityReplace_min hi, min_min_min_of_le hve]
  rcases le_or_gt (σ x) (g N) with h₁ | h₁
  · rw [hw.visibilityReplace_comm x N h₁ i hi]
  · -- the shifter exceeds the suppressor at `N`, before and after replacement
    have hKN : g K ≤ g N := hw.antitone hNK
    have h₂ : g K ≤ σ (visibilityReplace N i x) :=
      hKN.trans (hw.lt_apply_visibilityReplace h₁ hi).le
    have h₃ : g K ≤ visibilityReplace N i (σ x) :=
      hKN.trans ((hgN.visibilityReplace_eq i).symm.le.trans
        (monotone_visibilityReplace hi h₁.le))
    rw [min_eq_right ((min_le_right _ _).trans h₂), min_eq_right ((min_le_right _ _).trans h₃)]

/-- **Transformations keep correctness**: for graded requests and a witness `(g, σ)`, the state
`d ↦ min (σ (s d)) (g (grade d))` is correct when `s` is. -/
theorem IsCorrect.map (hs : r.IsCorrect s) {grade : ι → ℕ} (hgr : r.IsGraded grade)
    (hw : IsWitness g σ) : r.IsCorrect fun d ↦ min (σ (s d)) (g (grade d)) := by
  set K := grade r.cap
  have hmono := hw.monotone
  -- a requested cell under the transformed cap
  have hcell {d : ι} (hd : grade d ≤ K) :
      min (min (σ (s d)) (g (grade d))) (min (σ (s r.cap)) (g K)) =
        min (σ (min (s d) (s r.cap))) (g K) := by
    rw [min_min_min_of_le (hw.antitone hd), hmono.map_min, min_assoc]
  refine ⟨fun z hz ↦ ?_, fun f hf ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hcell (hgr.grade_le_of_mem_Z z hz), hs.eq_bot z hz, hw.map_bot, min_eq_left bot_le]
  · rw [hcell (hgr.grade_le_of_mem_F f hf), hs.eq_refValue f hf]
    dsimp only [refValue]
    rw [hmono.map_min, min_assoc, IsWitness.min_visibilityReplace hw hgr.le_grade_cap
      (hgr.off_le f hf) _ _ (hw.antitone (hgr.grade_ref_le f hf))]
  · dsimp only [markerValue]
    rw [hcell (hgr.grade_le_of_mem_T y hy), IsWitness.min_visibilityReplace hw hgr.le_grade_cap
      r.R_lt_N.le _ _ (hw.antitone hgr.grade_marker_le), ← min_assoc,
      ← hmono.map_min]
    exact min_le_min_right _ (hmono (hs.markerValue_le y hy))

/-- **Transformations keep correctness**, in terms of `Label.TransformsTo`: if `s` transforms to
`s'` over the grades `grade` and the requests are graded by `grade`, then `s'` is correct when `s`
is. -/
theorem IsCorrect.of_transformsTo (hs : r.IsCorrect s) {grade : ι → ℕ} (hgr : r.IsGraded grade)
    (h : TransformsTo grade s s') : r.IsCorrect s' := by
  obtain ⟨g, σ, hw, heq⟩ := h
  obtain rfl : s' = fun d ↦ min (σ (s d)) (g (grade d)) := funext heq
  exact hs.map hgr hw

/-- **A witness bounded by a grade at least the threshold keeps correctness of the plain image**:
for a witness `(stepSuppressor K, σ)` with `N ≤ K` and offsets of `F` at most `N`, the state
`σ ∘ s` is correct when `s` is.  No grades are involved: the threshold `N` serves as the grade of
every cell. -/
theorem IsCorrect.comp (hs : r.IsCorrect s) {K : ℕ} (hw : IsWitness (stepSuppressor K) σ)
    (hNK : r.N ≤ K) (hoff : ∀ f ∈ r.F, r.off f ≤ r.N) : r.IsCorrect (σ ∘ s) := by
  have hgr : r.IsGraded fun _ ↦ r.N :=
    ⟨le_rfl, hoff, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, le_rfl⟩
  have e : (fun d ↦ min (σ (s d)) (stepSuppressor K r.N)) = σ ∘ s := funext fun d ↦ by
    rw [stepSuppressor_of_le hNK, min_top_right]
    rfl
  exact e ▸ hs.map hgr hw

end Map

/-! ### The actual state -/

/-- **A state reading its references is correct**: a state `⊥` on `Z`, at least the marker value
on `T`, and reading every `f ∈ F` in the block of its reference (`s (ref f) = μ + k` with `k < N`
and `s f = μ + off f`, `μ` zero or a limit) is correct. -/
theorem isCorrect_of_forall (hZ : ∀ z ∈ r.Z, s z = ⊥)
    (hF : ∀ f ∈ r.F, ∃ μ : Ordinal.{u}, Order.IsSuccPrelimit μ ∧ ∃ k < r.N,
      s (r.ref f) = ((μ + k : Ordinal.{u}) : Label.{u}) ∧
        s f = ((μ + r.off f : Ordinal.{u}) : Label.{u}))
    (hT : ∀ y ∈ r.T, r.markerValue s ≤ s y) : r.IsCorrect s where
  eq_bot z hz := by rw [hZ z hz, min_eq_left bot_le]
  eq_refValue f hf := by
    obtain ⟨μ, hμ, k, hk, hr, hf⟩ := hF f hf
    rw [refValue, hr, visibilityReplace_coe_add_natCast hμ hk, hf]
  markerValue_le y hy := le_min (hT y hy) (min_le_right _ _)

/-- **The actual state is correct**: the labels of a stage type `t`, when they are `⊥` on `Z`,
`⊤` on `T`, and read every `f ∈ F` in the block of its reference. -/
theorem isCorrect_actual {α : Ordinal.{u}} {n : ℕ} (t : StageType.{u} α n)
    {r : CapRequests (Fin t.card)} (hZ : ∀ z ∈ r.Z, t.label z = ⊥)
    (hF : ∀ f ∈ r.F, ∃ μ : Ordinal.{u}, Order.IsSuccPrelimit μ ∧ ∃ k < r.N,
      t.label (r.ref f) = ((μ + k : Ordinal.{u}) : Label.{u}) ∧
        t.label f = ((μ + r.off f : Ordinal.{u}) : Label.{u}))
    (hT : ∀ y ∈ r.T, t.label y = ⊤) : r.IsCorrect t.label :=
  isCorrect_of_forall hZ hF fun y hy ↦ by rw [hT y hy]; exact le_top

/-- **Correctness at a cap and marker `⊤`**: the state is `⊥` on `Z`, `⊤` on `T`, and the
replacement at `N` with the offset of the reference on `F`. -/
theorem isCorrect_iff_of_eq_top (hc : s r.cap = ⊤) (ha : s r.marker = ⊤) :
    r.IsCorrect s ↔ (∀ z ∈ r.Z, s z = ⊥) ∧
      (∀ f ∈ r.F, s f = visibilityReplace r.N (r.off f) (s (r.ref f))) ∧ ∀ y ∈ r.T, s y = ⊤ := by
  have hm : r.markerValue s = ⊤ := by rw [markerValue, ha, hc, visibilityReplace_top, min_self]
  constructor
  · intro h
    refine ⟨fun z hz ↦ ?_, fun f hf ↦ ?_, fun y hy ↦ ?_⟩
    · simpa [hc] using h.eq_bot z hz
    · simpa [refValue, hc] using h.eq_refValue f hf
    · simpa [hm, hc] using h.markerValue_le y hy
  · rintro ⟨hZ, hF, hT⟩
    refine ⟨fun z hz ↦ ?_, fun f hf ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hc, min_top_right, hZ z hz]
    · rw [refValue, hc, min_top_right, min_top_right, hF f hf]
    · rw [hm, hT y hy, hc, min_self]

/-- **Uniqueness at a cap and marker `⊤`**: two correct states with cap and marker `⊤` that agree
at the references of `F` agree on `Z`, `F` and `T`. -/
theorem IsCorrect.eq_of_eq_top (hs : r.IsCorrect s) (hs' : r.IsCorrect s')
    (hc : s r.cap = ⊤) (ha : s r.marker = ⊤) (hc' : s' r.cap = ⊤) (ha' : s' r.marker = ⊤)
    (href : ∀ f ∈ r.F, s (r.ref f) = s' (r.ref f)) {d : ι} (hd : d ∈ r.Z ∨ d ∈ r.F ∨ d ∈ r.T) :
    s d = s' d := by
  obtain ⟨hZ, hF, hT⟩ := (isCorrect_iff_of_eq_top hc ha).mp hs
  obtain ⟨hZ', hF', hT'⟩ := (isCorrect_iff_of_eq_top hc' ha').mp hs'
  rcases hd with hd | hd | hd
  · rw [hZ d hd, hZ' d hd]
  · rw [hF d hd, hF' d hd, href d hd]
  · rw [hT d hd, hT' d hd]

/-! ### The marker at the cap -/

/-- **The marker at the cap**: if the value of the cap is self-visible at `N`, the marker value is
the value of the cap. -/
theorem markerValue_of_marker_eq_cap (hm : r.marker = r.cap) (hc : IsSelfVisible r.N (s r.cap)) :
    r.markerValue s = s r.cap := by
  rw [markerValue, hm, hc.visibilityReplace_eq, min_self]

/-- **Correctness with the marker at the cap is the capped reading on `T`**: for a cap value
self-visible at `N`, a state is correct exactly when it is `⊥` on `Z` and the reference value on
`F` under the cap, and every cell of `T` is at least the cap. -/
theorem isCorrect_iff_of_marker_eq_cap (hm : r.marker = r.cap)
    (hc : IsSelfVisible r.N (s r.cap)) :
    r.IsCorrect s ↔ (∀ z ∈ r.Z, min (s z) (s r.cap) = ⊥) ∧
      (∀ f ∈ r.F, min (s f) (s r.cap) = r.refValue s f) ∧ ∀ y ∈ r.T, s r.cap ≤ s y := by
  have hT (y : ι) : r.markerValue s ≤ min (s y) (s r.cap) ↔ s r.cap ≤ s y := by
    rw [markerValue_of_marker_eq_cap hm hc]
    exact ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h le_rfl⟩
  exact ⟨fun h ↦ ⟨h.eq_bot, h.eq_refValue, fun y hy ↦ (hT y).mp (h.markerValue_le y hy)⟩,
    fun ⟨hZ, hF, h⟩ ↦ ⟨hZ, hF, fun y hy ↦ (hT y).mpr (h y hy)⟩⟩

/-- **The marker at the cap asks the most**: for a cap value self-visible at `N`, a state correct
for the requests with the marker moved to the cap is correct for every marker. -/
theorem IsCorrect.of_marker_eq_cap (hs : ({ r with marker := r.cap } : CapRequests ι).IsCorrect s)
    (hc : IsSelfVisible r.N (s r.cap)) : r.IsCorrect s := by
  obtain ⟨hZ, hF, hT⟩ :=
    (isCorrect_iff_of_marker_eq_cap (r := { r with marker := r.cap }) rfl hc).mp hs
  exact ⟨hZ, hF, fun y hy ↦ le_min ((min_le_right _ _).trans (hT y hy)) (min_le_right _ _)⟩

/-! ### The readings -/

/-- A label whose minimum with a cap `c` is a label `v` below `c` is `v`. -/
private theorem eq_of_min_eq_of_lt {a c v : Label.{u}} (h : min a c = v) (hv : v < c) : a = v := by
  rcases le_total a c with hac | hac
  · rwa [min_eq_left hac] at h
  · rw [min_eq_right hac] at h
    exact absurd h hv.ne'

/-- **The cells of `Z` are `⊥`** under a cap that is not `⊥`. -/
theorem IsCorrect.eq_bot_of_mem_Z (hs : r.IsCorrect s) {z : ι} (hz : z ∈ r.Z)
    (hc : s r.cap ≠ ⊥) : s z = ⊥ :=
  (min_eq_bot.mp (hs.eq_bot z hz)).resolve_right hc

/-- **(R3): the cells of `T` are `⊤`** at a cap and marker `⊤`. -/
theorem IsCorrect.eq_top_of_mem_T (hs : r.IsCorrect s) {y : ι} (hy : y ∈ r.T)
    (hc : s r.cap = ⊤) (ha : s r.marker = ⊤) : s y = ⊤ :=
  ((isCorrect_iff_of_eq_top hc ha).mp hs).2.2 y hy

/-- **(R4): a cell of `F` is read in the block of its reference**: if the reference of `f ∈ F` is
`μ + k` (`μ` zero or a limit, `k < N`) and `μ + off f` is below the cap, then
`s f = μ + off f`. -/
theorem IsCorrect.label_eq (hs : r.IsCorrect s) {f : ι} (hf : f ∈ r.F) {μ : Ordinal.{u}}
    (hμ : Order.IsSuccPrelimit μ) {k : ℕ} (hk : k < r.N)
    (href : s (r.ref f) = ((μ + k : Ordinal.{u}) : Label.{u}))
    (hlt : ((μ + r.off f : Ordinal.{u}) : Label.{u}) < s r.cap) :
    s f = ((μ + r.off f : Ordinal.{u}) : Label.{u}) := by
  have h := hs.eq_refValue f hf
  rw [refValue, href, visibilityReplace_coe_add_natCast hμ hk, min_eq_left hlt.le] at h
  exact eq_of_min_eq_of_lt h hlt

/-- `μ + o < c` for `μ ≤ λ`, `o < N` and `λ + N ≤ c`. -/
theorem coe_add_lt_of_le {μ lam : Ordinal.{u}} {o N : ℕ} {c : Label.{u}} (hμ : μ ≤ lam)
    (ho : o < N) (hc : ((lam + N : Ordinal.{u}) : Label.{u}) ≤ c) :
    ((μ + o : Ordinal.{u}) : Label.{u}) < c := by
  refine lt_of_lt_of_le ?_ hc
  have : μ + (o : Ordinal.{u}) < lam + N :=
    (add_lt_add_right (by exact_mod_cast ho) μ).trans_le (add_le_add_left hμ _)
  exact_mod_cast this

/-- **(R4) at a cap at least `λ + N`**: every `f ∈ F` whose reference is `μ + k` with `μ ≤ λ`
(`μ` zero or a limit), `k < N` and offset below `N` has `s f = μ + off f`. -/
theorem IsCorrect.label_eq_of_le (hs : r.IsCorrect s) {f : ι} (hf : f ∈ r.F)
    {μ lam : Ordinal.{u}} (hμ : Order.IsSuccPrelimit μ) (hμl : μ ≤ lam) {k : ℕ} (hk : k < r.N)
    (href : s (r.ref f) = ((μ + k : Ordinal.{u}) : Label.{u})) (hoff : r.off f < r.N)
    (hc : ((lam + r.N : Ordinal.{u}) : Label.{u}) ≤ s r.cap) :
    s f = ((μ + r.off f : Ordinal.{u}) : Label.{u}) :=
  hs.label_eq hf hμ hk href (coe_add_lt_of_le hμl hoff hc)

/-- **(R4): the cells of `T` are at least `λ + R`**: if the marker is `λ + i` (`λ` zero or a
limit, `i < N`) and `λ + R` is at most the cap, every `y ∈ T` has `λ + R ≤ s y`. -/
theorem IsCorrect.le_label (hs : r.IsCorrect s) {y : ι} (hy : y ∈ r.T) {lam : Ordinal.{u}}
    (hlam : Order.IsSuccPrelimit lam) {i : ℕ} (hi : i < r.N)
    (ha : s r.marker = ((lam + i : Ordinal.{u}) : Label.{u}))
    (hc : ((lam + r.R : Ordinal.{u}) : Label.{u}) ≤ s r.cap) :
    ((lam + r.R : Ordinal.{u}) : Label.{u}) ≤ s y := by
  have h := hs.markerValue_le y hy
  rw [markerValue, ha, visibilityReplace_coe_add_natCast hlam hi, min_eq_left hc] at h
  exact h.trans (min_le_left _ _)

/-- **(R4): the cells of `T` lie above every `γ < λ + R`**, under the hypotheses of
`CapRequests.IsCorrect.le_label`. -/
theorem IsCorrect.lt_label (hs : r.IsCorrect s) {y : ι} (hy : y ∈ r.T) {lam : Ordinal.{u}}
    (hlam : Order.IsSuccPrelimit lam) {i : ℕ} (hi : i < r.N)
    (ha : s r.marker = ((lam + i : Ordinal.{u}) : Label.{u}))
    (hc : ((lam + r.R : Ordinal.{u}) : Label.{u}) ≤ s r.cap) {γ : Label.{u}}
    (hγ : γ < ((lam + r.R : Ordinal.{u}) : Label.{u})) : γ < s y :=
  hγ.trans_le (hs.le_label hy hlam hi ha hc)

end CapRequests

/-! ### The bottom class and admission -/

section BottomClass

variable {ι : Type*} {s : ι → Label.{u}}

/-- A state is **in the bottom class** `ZA` on the cells `B`: its `⊥` cells in `B` are exactly the
cells of `ZA` in `B`. -/
def InBottomClass (B ZA : Set ι) (s : ι → Label.{u}) : Prop :=
  ∀ d ∈ B, s d = ⊥ ↔ d ∈ ZA

variable {B ZA : Set ι}

/-- Capping at a label other than `⊥` keeps the bottom class, in both directions. -/
theorem inBottomClass_min_iff {h : Label.{u}} (hh : h ≠ ⊥) :
    InBottomClass B ZA (fun d ↦ min (s d) h) ↔ InBottomClass B ZA s := by
  simp only [InBottomClass, min_eq_bot, hh, or_false]

/-- **The bottom class of a transformation**: for a witness whose shifter reflects `⊥` and whose
suppressor is not `⊥` at the grades of the cells of `B`, the state
`d ↦ min (σ (s d)) (g (grade d))` is in the class exactly when `s` is. -/
theorem inBottomClass_map_iff {grade : ι → ℕ} {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) (hσ : ∀ x, σ x = ⊥ → x = ⊥) (hg : ∀ d ∈ B, g (grade d) ≠ ⊥) :
    InBottomClass B ZA (fun d ↦ min (σ (s d)) (g (grade d))) ↔ InBottomClass B ZA s := by
  refine forall₂_congr fun d hd ↦ ?_
  have e : σ (s d) = ⊥ ↔ s d = ⊥ := ⟨hσ _, fun h ↦ h ▸ hw.map_bot⟩
  rw [min_eq_bot, or_iff_left (hg d hd), e]

/-- **The bottom class of a plain image**: for a map sending exactly `⊥` to `⊥`, the state `σ ∘ s`
is in the class exactly when `s` is. -/
theorem inBottomClass_comp_iff {σ : Label.{u} → Label.{u}} (hσ : ∀ x, σ x = ⊥ ↔ x = ⊥) :
    InBottomClass B ZA (σ ∘ s) ↔ InBottomClass B ZA s :=
  forall₂_congr fun d _ ↦ by rw [Function.comp_apply, hσ]

namespace CapRequests

variable (r : CapRequests ι)

/-- A state is **admitted** by the requests on the cells `B` with the bottom class `ZA`: it is
correct as soon as it is in the class. -/
def Admits (B ZA : Set ι) (s : ι → Label.{u}) : Prop :=
  InBottomClass B ZA s → r.IsCorrect s

variable {r}

/-- A correct state is admitted. -/
theorem IsCorrect.admits (hs : r.IsCorrect s) : r.Admits B ZA s := fun _ ↦ hs

variable (r B ZA) in
/-- The constant `⊥` state is admitted. -/
theorem admits_bot : r.Admits B ZA fun _ ↦ (⊥ : Label.{u}) :=
  (isCorrect_bot r).admits

/-- **Capping keeps admission**: for offsets of `F` at most `N` and `h` self-visible at `N`. -/
theorem Admits.cap (hs : r.Admits B ZA s) (hoff : ∀ f ∈ r.F, r.off f ≤ r.N) {h : Label.{u}}
    (hh : IsSelfVisible r.N h) : r.Admits B ZA fun d ↦ min (s d) h := by
  intro hcl
  by_cases hb : h = ⊥
  · subst hb
    exact isCorrect_of_cap_eq_bot (min_bot_right _)
  · exact (hs ((inBottomClass_min_iff hb).mp hcl)).cap hoff hh

/-- **Transformations keep admission** when the shifter reflects `⊥` and the suppressor is not `⊥`
at the grades of the cells of `B`, for graded requests. -/
theorem Admits.map (hs : r.Admits B ZA s) {grade : ι → ℕ} (hgr : r.IsGraded grade)
    {g : ℕ → Label.{u}} {σ : Label.{u} → Label.{u}} (hw : IsWitness g σ)
    (hσ : ∀ x, σ x = ⊥ → x = ⊥) (hg : ∀ d ∈ B, g (grade d) ≠ ⊥) :
    r.Admits B ZA fun d ↦ min (σ (s d)) (g (grade d)) := fun hcl ↦
  (hs ((inBottomClass_map_iff hw hσ hg).mp hcl)).map hgr hw

end CapRequests

end BottomClass

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryAdmittedLiveCell
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedSelfSeed
-- import VaughtConjecture.Extension.CapRequests

/-!
# A live cell of grade `1`: the admitted layer over the doubled lower layer fails

Roadmap, Layer 3, 3.1, (R6) and 3.3; the gap of
`VaughtConjecture.Continuation.StableRecoveryAdmittedSelfSeed` (types with a live cell of
grade `1`).

**The obstruction** (`Seed.not_cappedLift_fieldLayerOn_left`, for any field layer over the doubled
lower layer on a sub-catalogue of entries satisfying `A`;
`Seed.not_cappedLift_admittedDoubledLower_left` and `Seed.not_isBountiful_admittedDoubledLower` for
the admitted layer).  Let `I` be a seed whose two
coatom types equal a type `T` on two points with a cell of graded index `(univ, 1)`, let `A` be an
admission holding at `⊥`, and suppose that every admitted lawful state not `⊥` on the private copy
where a lawful labelling `s` of `T` is not `⊥` reads the donor copy of a cell `y` of grade `1` at
least as the private copy of a cap `b` of grade `2` (the capped reading, which is what admission in
the bottom class with the marker at the cap gives).  If `s y < s b`, the admitted layer over the
doubled lower layer does not lift capped from the private coatom to the full face at the grade `2`,
at the cap `⊥`, for the prescription `s` on the private copy:

* availability from the private cap reaches a cell of full scope and grade `2` labelled at least
  `s b`; its entry is admitted and not `⊥` where `s` is not (locality), so by recognition the lift
  reads the donor copy of `y` at least `s b`;
* the doubled lower layer forces every labelling lawful below `(univ, 1)` to agree at the two copies
  of a cell of grade `1` (`Scheme.IsDoubling.eq_of_isLawfulBelow`), so the lift reads the donor copy
  of `y` as `s y < s b`.

The raise of the donor copy at a cell of grade `1` is impossible in the doubled lower layer.

**At the coupled-gate type** (`CoupledGatedExtensionCounterexample.not_isBountiful_admittedLayerCP`,
`CoupledGatedExtensionCounterexample.not_isLegalBelowFullGrade_admittedLayerCP`).
The type `P α` of `VaughtConjecture.Extension.CoupledGatedExtensionCounterexample` (a cell `z₁` of
graded index `(univ, 1)` labelled `1`, `z₂` at `(univ, 1)` labelled `⊤`, the full cell `C` labelled
`⊤`).  The (R4) cap requests of its self-seed (`requestsCP`, copied engine
`VaughtConjecture.Extension.CapRequests`): the cap and the marker the private copy of `C`
(`N = 2`, `R = 0`); `Z` the donor copy of the dead cell on the new point; `F` the donor copy of `z₁`
(label `1`), with reference the private copy of `z₁` and offset `1`; `T` the donor copies of `z₂`
and `C`; the bottom class `⊥` exactly at the private copies of the dead cells.  The admission
(`CapRequests.Admits`) satisfies the hypothesis, and the prescription is the row of `C` read as a
labelling, `(⊥, ⊥, 1, ω + 1, ω + 2)`, with `s z₂ = ω + 1 < ω + 2 = s C`.  So **the provision fails
at the private coatom, at the cap `⊥`, for the prescription `(⊥, ⊥, 1, ω + 1, ω + 2)`**, and the
admitted layer over the doubled lower layer is not bountiful there: NO-GO for that design.

This refutes the admitted layer over the doubled lower layer with the marker at the cap; it says
nothing of a lower layer that does not identify the two copies at the grade `1` (the canonical
lower layer of the full catalogue does not), nor of a marker other than the cap (with the marker
the private copy of `z₂`, the reading asks `ω + R ≤ s z₂'` with `R < 2`, which the symmetric value
`ω + 1` meets; argued, not compiled).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right)

/-- **A field layer over the doubled lower layer, on a sub-catalogue of entries satisfying `A`,
cannot raise the donor copy of a cell of grade `1`.** -/
theorem not_cappedLift_fieldLayerOn_left
    {C : Finset (Fin (I.doubledLower hLR).card → Label.{u})}
    (hC : C ⊆ (I.doubledLower hLR).catalogue 2)
    {A : (Fin (I.doubledLower hLR).card → Label.{u}) → Prop}
    (hCA : ∀ e ∈ C, A e) (hCne : C.Nonempty)
    {s : Fin I.left.card → Label.{u}} (hs : I.left.rows.IsLawful s) {b y : Fin I.left.card}
    (hb : I.left.toCellScheme.grade b = 2) (hy : I.left.toCellScheme.grade y = 1)
    (hlt : s y < s b) (hc1 : ∃ c, I.left.toCellScheme.gradedIndex c = ((univ : Finset (Fin 2)), 1))
    (hA : ∀ e, (I.doubledLower hLR).rows.IsLawful e → A e →
      (∀ z, s z ≠ ⊥ → I.privS hLR e z ≠ ⊥) → I.privS hLR e b ≤ I.donS hLR e y) :
    ¬ ((I.doubledLower hLR).fieldLayerOn 2 C (I.not_univ_two_le_doubledLower hLR)).rows.CappedLift
        (X := (univ.erase (Fin.last 2), 2)) (Y := ((univ : Finset (Fin 3)), 2))
          ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  intro hlift
  have hD := I.isDoubling_doubledLower hLR
  have hw₀ : (I.doubledLower hLR).rows.IsLawful (s ∘ I.lowerCell hLR) := hD.isLawful_comp hs
  have hgr (d : Fin (I.doubledLower hLR).card) : (I.doubledLower hLR).toCellScheme.grade d ≤ 2 := by
    induction d using Fin.addCases with
    | left a =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact Nat.lt_succ_iff.mp (I.grade_lt a)
    | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  have hU : ¬ ((univ : Finset (Fin 3)), 2) ≤ (univ.erase (Fin.last 2), 2) :=
    fun h ↦ Finset.notMem_erase _ univ (h.1 (mem_univ (Fin.last 2)))
  have hp := (Scheme.isLawfulBelow_appendFullCells_iff (S := I.doubledLower hLR) (k := 2)
    (M := C.card) (r := fun i ↦ (I.doubledLower hLR).fieldRowOn 2 C (Scheme.entryOn C i))
    (h := I.not_univ_two_le_doubledLower hLR) hU
    (v := Fin.append (s ∘ I.lowerCell hLR) fun _ ↦ ⊥)).mpr (by
      convert hw₀.isLawfulBelow (univ.erase (Fin.last 2), 2) using 1
      funext d
      exact Fin.append_left _ _ _)
  obtain ⟨r, hr, -, hrp⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists _).mp hlift ⊥
    (isSelfVisible_bot _) _ (fun _ ↦ ⊥) hp (CellScheme.Rows.isLawfulBelow_const_bot _)
    (fun _ ↦ by simp)
  -- the lift as a labelling of all cells (every cell lies below `(univ, 2)`)
  have hmem (d : Fin ((I.doubledLower hLR).fieldLayerOn 2 C
      (I.not_univ_two_le_doubledLower hLR)).card) :
      d ∈ ((I.doubledLower hLR).fieldLayerOn 2 C
        (I.not_univ_two_le_doubledLower hLR)).toCellScheme.below
          ((univ : Finset (Fin 3)), 2) := by
    refine ⟨subset_univ _, ?_⟩
    induction d using Fin.addCases with
    | left e => exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_le (hgr e)
    | right i => exact (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le
  obtain ⟨R, hRdef⟩ : ∃ R : Fin ((I.doubledLower hLR).fieldLayerOn 2 C
      (I.not_univ_two_le_doubledLower hLR)).card → Label.{u}, ∀ d, R d = r ⟨d, hmem d⟩ :=
    ⟨fun d ↦ r ⟨d, hmem d⟩, fun _ ↦ rfl⟩
  have hR : ((I.doubledLower hLR).fieldLayerOn 2 C
      (I.not_univ_two_le_doubledLower hLR)).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun d ↦ R d) := by
    convert hr using 1
    funext d
    exact hRdef d.1
  -- the private copies read the prescription
  have hRL (z : Fin I.left.card) :
      R (Fin.castAdd _ (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left z))) =
        s z := by
    have hz := I.left_mem_belowS (hLR := hLR) z
    have hzF : Fin.castAdd C.card (Fin.castAdd (I.nFull 1)
        (StageType.faceCell I.restrictFace_left z)) ∈ ((I.doubledLower hLR).fieldLayerOn 2 C
          (I.not_univ_two_le_doubledLower hLR)).toCellScheme.below
            (univ.erase (Fin.last 2), 2) := by
      rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact hz
    rw [hRdef]
    refine (hrp ⟨_, hzF⟩).trans ?_
    change Fin.append (s ∘ I.lowerCell hLR) (fun _ ↦ ⊥) (Fin.castAdd C.card
      (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left z))) = s z
    rw [Fin.append_left, Function.comp_apply, lowerCell, Fin.append_left,
      doublingCell_faceCell_left]
  -- availability from the private cap reaches a cell of full scope; recognition there
  obtain ⟨e₀, he₀⟩ := hCne
  obtain ⟨i₀, -⟩ := Scheme.exists_entryOn_eq he₀
  have hgradeLb : ((I.doubledLower hLR).fieldLayerOn 2 C
      (I.not_univ_two_le_doubledLower hLR)).toCellScheme.grade
        (Fin.castAdd _ (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left b))) = 2 :=
    (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
        ((StageType.grade_faceCell _ b).trans hb))
  have hgy (z : Fin I.left.card) (hz : I.left.toCellScheme.grade z = 1) (x) (hx : x =
      Fin.castAdd C.card (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left z)) ∨
      x = Fin.castAdd C.card (Fin.castAdd (I.nFull 1)
        (StageType.faceCell (I.restrictFace_right_left hLR) z))) :
      ((I.doubledLower hLR).fieldLayerOn 2 C
        (I.not_univ_two_le_doubledLower hLR)).toCellScheme.grade x = 1 := by
    rcases hx with rfl | rfl
    · exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
        ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
          ((StageType.grade_faceCell _ z).trans hz))
    · exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
        ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
          ((StageType.grade_faceCell _ z).trans hz))
  have hle := CellScheme.Rows.le_of_capped_readers hR (G := Fin.natAdd _ i₀) (hmem _)
    (c := Fin.castAdd _ (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left b)))
    (y₃ := Fin.castAdd _ (Fin.castAdd (I.nFull 1)
      (StageType.faceCell (I.restrictFace_right_left hLR) y)))
    (y₄ := Fin.castAdd _ (Fin.castAdd (I.nFull 1)
      (StageType.faceCell (I.restrictFace_right_left hLR) y)))
    (by
      rw [show ((I.doubledLower hLR).fieldLayerOn 2 C
          (I.not_univ_two_le_doubledLower hLR)).toCellScheme.scope (Fin.natAdd _ i₀) = univ from
        Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i₀]
      exact subset_univ _)
    (hgradeLb.trans (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i₀).symm)
    fun u hu hbu ↦ by
      have hu' : ((I.doubledLower hLR).fieldLayerOn 2 C
          (I.not_univ_two_le_doubledLower hLR)).toCellScheme.gradedIndex u =
            ((univ : Finset (Fin 3)), 2) :=
        hu.trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀)
      obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq_fieldLayerOn hu'
      have hcm (d) : d ∈ ((I.doubledLower hLR).fieldLayerOn 2 C
          (I.not_univ_two_le_doubledLower hLR)).toCellScheme.below
            (((I.doubledLower hLR).fieldLayerOn 2 C
              (I.not_univ_two_le_doubledLower hLR)).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
        rw [CellScheme.mem_below, hu']
        exact hmem d
      have heC : Scheme.entryOn C i ∈ C := Scheme.entryOn_mem i
      have hrow (z : Fin (I.doubledLower hLR).card) (hz) :
          ((I.doubledLower hLR).fieldLayerOn 2 C (I.not_univ_two_le_doubledLower hLR)).rows.row
            (Fin.natAdd _ i) ⟨Fin.castAdd _ z, hz⟩ = Scheme.entryOn C i z :=
        Scheme.fieldLayerOn_row_castAdd i z hz
      have hloc := (CellScheme.Rows.isLawfulBelow_iff_forall.mp hR).2.1 (Fin.natAdd _ i)
        (hmem _)
      have hne (z : Fin I.left.card) (hz : s z ≠ ⊥) : I.privS hLR (Scheme.entryOn C i) z ≠ ⊥ := by
        intro he
        have h := hloc.eq_bot (d := ⟨_, hcm (Fin.castAdd _ (Fin.castAdd (I.nFull 1)
          (StageType.faceCell I.restrictFace_left z)))⟩) ((hrow _ _).trans he)
        simp only at h
        rcases min_eq_bot.mp h with h' | h'
        · exact hz ((hRL z).symm.trans h')
        · have h3 : s b ≤ ⊥ := (hRL b) ▸ (hbu.trans h'.le)
          exact (lt_of_le_of_lt bot_le hlt).ne' (le_bot_iff.mp h3)
      have hread := hA _ (Scheme.mem_catalogue.mp (hC heC)).1 (hCA _ heC) hne
      refine ⟨hcm _, hcm _, hcm _, ?_, ?_, ?_, ?_⟩
      · rw [hgy y hy _ (.inr rfl), hgradeLb]; omega
      · rw [hgy y hy _ (.inr rfl), hgradeLb]; omega
      · rw [hrow, hrow]; exact hread
      · rw [hrow, hrow]; exact hread
  -- the two copies of `y` agree below `(univ, 1)`
  have hsym : R (Fin.castAdd _ (Fin.castAdd (I.nFull 1)
      (StageType.faceCell (I.restrictFace_right_left hLR) y))) =
      R (Fin.castAdd _ (Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left y))) := by
    have h1 := hR.mono (X := ((univ : Finset (Fin 3)), 1)) ⟨subset_univ _, by omega⟩
    have h2 := (Scheme.isLawfulBelow_appendFullCells_iff (S := I.doubledLower hLR) (k := 2)
      (M := C.card) (r := fun i ↦ (I.doubledLower hLR).fieldRowOn 2 C (Scheme.entryOn C i))
      (h := I.not_univ_two_le_doubledLower hLR) (X := ((univ : Finset (Fin 3)), 1))
      (fun h ↦ absurd h.2 (by omega)) (v := R)).mp h1
    obtain ⟨c, hc⟩ := hc1
    obtain ⟨i₁, -⟩ := Scheme.exists_fullCell_eq hc
    have hfull : ∀ d ∈ (I.doubledLower hLR).toCellScheme.below ((univ : Finset (Fin 3)), 1),
        ∃ a, (I.doubledLower hLR).toCellScheme.gradedIndex a =
          (univ, (I.doubledLower hLR).toCellScheme.grade d) := by
      intro d hd
      have hpos : 0 < (I.doubledLower hLR).toCellScheme.grade d :=
        ((I.isWellFormed_doubledLower hLR).isWellFormed.gradedIndex_mem d).2.1
      have h1' : (I.doubledLower hLR).toCellScheme.grade d = 1 := le_antisymm hd.2 hpos
      exact ⟨Fin.natAdd _ i₁, (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₁).trans
        (by rw [h1'])⟩
    have hmemL : Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left y) ∈
        (I.doubledLower hLR).toCellScheme.below ((univ : Finset (Fin 3)), 1) := by
      rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact ⟨subset_univ _, (StageType.grade_faceCell _ y).trans_le hy.le⟩
    have hmemR : Fin.castAdd (I.nFull 1) (StageType.faceCell (I.restrictFace_right_left hLR) y) ∈
        (I.doubledLower hLR).toCellScheme.below ((univ : Finset (Fin 3)), 1) := by
      rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact ⟨subset_univ _, (StageType.grade_faceCell _ y).trans_le hy.le⟩
    have hπL : I.lowerCell hLR (Fin.castAdd (I.nFull 1)
        (StageType.faceCell I.restrictFace_left y)) = y := by
      rw [lowerCell, Fin.append_left, doublingCell_faceCell_left]
    have hπR : I.lowerCell hLR (Fin.castAdd (I.nFull 1)
        (StageType.faceCell (I.restrictFace_right_left hLR) y)) = y := by
      rw [lowerCell, Fin.append_left, doublingCell_faceCell_right]
    exact hD.eq_of_isLawfulBelow (w := fun d ↦ R (Fin.castAdd _ d)) h2 hfull hmemR hmemL
      (hπR.trans hπL.symm)
  have : s b ≤ s y := by
    rw [← hRL b, ← hRL y, ← hsym]
    exact hle.1
  exact absurd this (not_le.mpr hlt)

/-- **The admitted layer over the doubled lower layer cannot raise the donor copy of a cell of
grade `1`**: the field layer on the admitted catalogue. -/
theorem not_cappedLift_admittedDoubledLower_left
    {A : (Fin (I.doubledLower hLR).card → Label.{u}) → Prop} (hA0 : A fun _ ↦ ⊥)
    {s : Fin I.left.card → Label.{u}} (hs : I.left.rows.IsLawful s) {b y : Fin I.left.card}
    (hb : I.left.toCellScheme.grade b = 2) (hy : I.left.toCellScheme.grade y = 1)
    (hlt : s y < s b) (hc1 : ∃ c, I.left.toCellScheme.gradedIndex c = ((univ : Finset (Fin 2)), 1))
    (hA : ∀ e, (I.doubledLower hLR).rows.IsLawful e → A e →
      (∀ z, s z ≠ ⊥ → I.privS hLR e z ≠ ⊥) → I.privS hLR e b ≤ I.donS hLR e y) :
    ¬ ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.CappedLift
        (X := (univ.erase (Fin.last 2), 2)) (Y := ((univ : Finset (Fin 3)), 2))
          ⟨erase_subset _ _, le_rfl⟩ :=
  I.not_cappedLift_fieldLayerOn_left hLR Scheme.admittedCatalogue_subset
    (fun _ he ↦ (Scheme.mem_admittedCatalogue.mp he).2)
    ⟨_, Scheme.bot_mem_admittedCatalogue hA0⟩ hs hb hy hlt hc1 hA

/-- **Not bountiful**, hence not legal below the full grade. -/
theorem not_isBountiful_admittedDoubledLower
    {A : (Fin (I.doubledLower hLR).card → Label.{u}) → Prop} (hA0 : A fun _ ↦ ⊥)
    {s : Fin I.left.card → Label.{u}} (hs : I.left.rows.IsLawful s) {b y : Fin I.left.card}
    (hb : I.left.toCellScheme.grade b = 2) (hy : I.left.toCellScheme.grade y = 1)
    (hlt : s y < s b) (hc1 : ∃ c, I.left.toCellScheme.gradedIndex c = ((univ : Finset (Fin 2)), 1))
    (hA : ∀ e, (I.doubledLower hLR).rows.IsLawful e → A e →
      (∀ z, s z ≠ ⊥ → I.privS hLR e z ≠ ⊥) → I.privS hLR e b ≤ I.donS hLR e y) :
    ¬ ((I.doubledLower hLR).admittedFieldLayer 2 A
      (I.not_univ_two_le_doubledLower hLR)).rows.IsBountiful := by
  intro hB
  refine I.not_cappedLift_admittedDoubledLower_left hLR hA0 hs hb hy hlt hc1 hA (hB ?_ ?_ _)
  · refine ⟨I.erase_last_mem_faces, two_pos, ?_⟩
    rw [card_erase_of_mem (mem_univ _)]
    simp
  · exact ⟨I.amalgam.univ_mem_faces, two_pos, by simp⟩

/-- A cell of `T` reading itself at `⊥`: every lawful labelling of the doubled lower layer is `⊥`
at its private copy. -/
theorem eq_bot_privS_of_row_self {z : Fin I.left.card}
    (hz : I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    {e : Fin (I.doubledLower hLR).card → Label.{u}} (he : (I.doubledLower hLR).rows.IsLawful e) :
    I.privS hLR e z = ⊥ := by
  have hD := I.isDoubling_doubledLower hLR
  set x := Fin.castAdd (I.nFull 1) (StageType.faceCell I.restrictFace_left z)
  have hrow : (I.doubledLower hLR).rows.row x ⟨x, CellScheme.mem_below_gradedIndex _ x⟩ = ⊥ := by
    rw [← Scheme.rowAt_of_mem, hD.rowAt_eq x x (CellScheme.mem_below_gradedIndex _ x)]
    have hπ : I.lowerCell hLR x = z := by
      rw [lowerCell, Fin.append_left, doublingCell_faceCell_left]
    rw [hπ, Scheme.rowAt_of_mem (CellScheme.mem_below_gradedIndex _ z)]
    exact hz
  have h := (he.locality x).eq_bot (d := ⟨x, CellScheme.mem_below_gradedIndex _ x⟩) hrow
  change e x = ⊥
  simpa using h

end Seed

/-! ### The coupled-gate type -/

namespace CoupledGatedExtensionCounterexample

variable (α : Ordinal.{u}) (hα : 1 < α)

/-- The face `{0}` of the coupled-gate type. -/
theorem mem_faces_castSuccEmb :
    univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (P α hα).toCellScheme.faces := by
  change _ ∈ Geometry.intervalPlan univ
  decide

/-- The seed of the coupled-gate type with itself, along its face `{0}`. -/
noncomputable abbrev seedCP : Seed.{u} α 1 :=
  Seed.ofCoatoms (isLegal_P α hα) (isLegal_P α hα)
    (restrictFace_of_mem _ _ (mem_faces_castSuccEmb α hα))
    (restrictFace_of_mem _ _ (mem_faces_castSuccEmb α hα))

/-- The private copy of a cell, in the doubled lower layer. -/
noncomputable abbrev leftCP (z : Fin 5) : Fin ((seedCP α hα).doubledLower rfl).card :=
  Fin.castAdd _ (StageType.faceCell (seedCP α hα).restrictFace_left z)

/-- The donor copy of a cell, in the doubled lower layer. -/
noncomputable abbrev rightCP (z : Fin 5) : Fin ((seedCP α hα).doubledLower rfl).card :=
  Fin.castAdd _ (StageType.faceCell ((seedCP α hα).restrictFace_right_left rfl) z)

/-- **The (R4) cap requests of the self-seed of the coupled-gate type**: the cap and the marker the
private copy of the full cell `4` (`N = 2`, `R = 0`); `Z` the donor copy of the dead cell `1`; `F`
the donor copy of the live cell `z₁ = 2` (labelled `1`), with reference the private copy of `z₁`
and offset `1`; `T` the donor copies of `z₂ = 3` and of the full cell. -/
noncomputable def requestsCP : CapRequests (Fin ((seedCP α hα).doubledLower rfl).card) where
  cap := leftCP α hα 4
  N := 2
  R := 0
  R_lt_N := by omega
  Z := {rightCP α hα 1}
  F := {rightCP α hα 2}
  T := {rightCP α hα 3, rightCP α hα 4}
  ref _ := leftCP α hα 2
  off _ := 1
  marker := leftCP α hα 4

/-- The private copies: the cells of the bottom class. -/
noncomputable def classCellsCP : Set (Fin ((seedCP α hα).doubledLower rfl).card) :=
  Set.range (leftCP α hα)

/-- The bottom class: `⊥` exactly at the private copies of the dead cells. -/
noncomputable def classBotCP : Set (Fin ((seedCP α hα).doubledLower rfl).card) :=
  {leftCP α hα 0, leftCP α hα 1}

private theorem lowerCell_leftCP (z : Fin 5) :
    (seedCP α hα).lowerCell rfl (leftCP α hα z) = z := by
  change Fin.append ((seedCP α hα).doublingCell rfl) _ (Fin.castAdd _ _) = z
  rw [Fin.append_left]
  exact (seedCP α hα).doublingCell_faceCell_left rfl _

private theorem omegaAdd_one_lt_two : omegaAdd.{u} 1 < omegaAdd 2 := by
  unfold omegaAdd
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
    ((add_lt_add_iff_left _).mpr
      ((Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : (1 : ℕ) < 2))))

/-- **The provision fails at the coupled-gate type**: the admitted layer over the doubled lower
layer of its self-seed, for the (R4) cap requests with the marker at the cap, does not lift capped
from the private coatom at the cap `⊥` (prescription: the row of the full cell, `⊥, ⊥, 1, ω + 1,
ω + 2`, on the private copy), so it is not bountiful. -/
theorem not_isBountiful_admittedLayerCP :
    ¬ (((seedCP α hα).doubledLower rfl).admittedFieldLayer 2
      ((requestsCP α hα).Admits (classCellsCP α hα) (classBotCP α hα))
        ((seedCP α hα).not_univ_two_le_doubledLower rfl)).rows.IsBountiful := by
  have hg4 : (P α hα).toCellScheme.gradedIndex (4 : Fin 5) = ((univ : Finset (Fin 2)), 2) := rfl
  have hs := Scheme.isLawful_rowAt (isLegal_P α hα).isConsistent hg4
  have hrow (z : Fin 5) : (P α hα).rowAt (4 : Fin 5) z = code z := by
    rw [Scheme.rowAt_of_mem (show z ∈ (P α hα).toCellScheme.below
      ((P α hα).toCellScheme.gradedIndex (4 : Fin 5)) by
        rw [hg4]; exact ⟨subset_univ _, (P α hα).grade_le z⟩)]
    fin_cases z <;> rfl
  refine Seed.not_isBountiful_admittedDoubledLower (seedCP α hα) rfl
    (CapRequests.isCorrect_bot _).admits hs (b := (4 : Fin 5)) (y := (3 : Fin 5)) rfl rfl
    (by rw [hrow, hrow]; exact omegaAdd_one_lt_two) ⟨(2 : Fin 5), rfl⟩ ?_
  intro e he hadm hne
  -- the bottom class
  have hcl : InBottomClass (classCellsCP α hα) (classBotCP α hα) e := by
    rintro _ ⟨z, rfl⟩
    have hinj (z' : Fin 5) (h : leftCP α hα z = leftCP α hα z') : z = z' := by
      have := congrArg ((seedCP α hα).lowerCell rfl) h
      rwa [lowerCell_leftCP, lowerCell_leftCP] at this
    revert hinj
    fin_cases z
    · intro _
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (seedCP α hα).eq_bot_privS_of_row_self rfl rfl he⟩
    · intro _
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (seedCP α hα).eq_bot_privS_of_row_self rfl rfl he⟩
    all_goals
      intro hinj
      refine ⟨fun h ↦ absurd h (hne _ ?_), fun h ↦ ?_⟩
      · rw [hrow]
        exact WithBot.coe_ne_bot
      · rcases h with h | h <;> exact absurd (hinj _ h) (by decide)
  have hcorr := hadm hcl
  have hvis : IsSelfVisible 2 (e (leftCP α hα 4)) := by
    have h := he.orderly (leftCP α hα 4)
    have hgr : ((seedCP α hα).doubledLower rfl).toCellScheme.grade (leftCP α hα 4) = 2 :=
      (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
        (StageType.grade_faceCell (seedCP α hα).restrictFace_left
          ((4 : Fin 5) : Fin (seedCP α hα).left.card))
    exact hgr ▸ h
  have h3 := hcorr.markerValue_le (rightCP α hα 3) (Or.inl rfl)
  rw [CapRequests.markerValue_of_marker_eq_cap rfl hvis] at h3
  exact h3.trans (min_le_left _ _)

/-- **No admitted completion over the doubled lower layer at the coupled-gate type.** -/
theorem not_isLegalBelowFullGrade_admittedLayerCP :
    ¬ (((seedCP α hα).doubledLower rfl).admittedFieldLayer 2
      ((requestsCP α hα).Admits (classCellsCP α hα) (classBotCP α hα))
        ((seedCP α hα).not_univ_two_le_doubledLower rfl)).IsLegalBelowFullGrade :=
  fun h ↦ not_isBountiful_admittedLayerCP α hα h.isBountiful

end CoupledGatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryAdmittedMarker
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedLiveCell

/-!
# A separate marker: the admitted completion at the coupled-gate type

Roadmap, Layer 3, 3.1, (R6) and 3.3; the live cell of
`VaughtConjecture.Continuation.StableRecoveryAdmittedLiveCell`.

**Generic pieces for a seed whose two coatom types are equal** (`T` on two points).

* `Seed.cappedLift_doubledLower_left`, `Seed.cappedLift_doubledLower_right`: the lifts of the
  doubled lower layer from the coatoms at the grade `1`, by the symmetric fill of the doubling
  (`Scheme.IsDoubling.cappedLift_coatom`).
* `Seed.eq_of_isLawfulBelow_lower`: a labelling of the doubled lower layer lawful below `(univ, 1)`
  agrees at the two copies of a cell of grade `1`, and at the copy of full scope.
* `Seed.exists_glueSym`: two lawful labellings of `T` agreeing at the cells of grade `1` glue to a
  lawful labelling of the doubled lower layer (the new cells read as the cells under them).
* `StageType.exists_lift_one_two`: the capped lift of a legal `T` from `(univ, 1)` to `(univ, 2)`,
  as labellings of all cells.

**At the coupled-gate type** (`CoupledGatedExtensionCounterexample`).  The (R4) cap requests
`requestsM` of the self-seed of `P α` are those of `requestsCP` with the marker moved from the cap
(the private copy of the full cell `C`) to the private copy of `z₂`, at an offset `R < 2`.

* `isCorrect_requestsM`: a lawful state is correct as soon as the donor copy of `C` reads at least
  the replaced marker capped at the cap; the requests at the cells of grade `1` hold by the
  symmetry of the doubled lower layer there (`sym_CP`).
* `exists_admits_donS_lt_privS`: the hypothesis `hA` of the obstruction
  `Seed.not_isBountiful_admittedDoubledLower` fails for this marker: the pullback of the row of `C`
  is lawful, admitted, and reads the private copy of `C` strictly above the donor copy of `z₂`.
* `exists_donorFill`, `exists_privateFill`, `exists_capGlue`: the fills at a positive cap.
* `botProvisionM_left`, `capProvisionM_left`, `botProvisionM_right`, `capProvisionM_right`: the
  four lift provisions of `Scheme.cappedLift_admittedFieldLayer`.
* `isLegalBelowFullGrade_admittedLayerM`: **the admitted layer at the grade `2` over the doubled
  lower layer is legal below the full grade**, for every `R < 2`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace StageType

variable {α : Ordinal.{u}}

/-- **The capped lift of a legal type on two points from `(univ, 1)` to `(univ, 2)`**: a lawful `p`
and a lawful `q` agreeing capped at `h` at the cells of grade `1` have a lawful `r` equal to `p` at
the cells of grade `1` and agreeing with `q` capped at `h` everywhere. -/
theorem exists_lift_one_two {T : StageType.{u} α 2} (hT : T.IsLegal)
    {p q : Fin T.card → Label.{u}} (hp : T.rows.IsLawful p) (hq : T.rows.IsLawful q)
    {h : Label.{u}} (hh : IsSelfVisible 2 h)
    (hag : ∀ z, T.toCellScheme.grade z = 1 → min (p z) h = min (q z) h) :
    ∃ r : Fin T.card → Label.{u}, T.rows.IsLawful r ∧
      (∀ z, T.toCellScheme.grade z = 1 → r z = p z) ∧ ∀ z, min (r z) h = min (q z) h := by
  have hX : ((univ : Finset (Fin 2)), 1) ∈ T.toCellScheme.gradedFaces :=
    ⟨T.univ_mem_faces, one_pos, by simp⟩
  have hY : ((univ : Finset (Fin 2)), 2) ∈ T.toCellScheme.gradedFaces :=
    ⟨T.univ_mem_faces, two_pos, by simp⟩
  have hl := hT.isBountiful hX hY ⟨subset_univ _, by omega⟩
  have hmem (z : Fin T.card) : z ∈ T.toCellScheme.below ((univ : Finset (Fin 2)), 2) :=
    ⟨subset_univ _, T.grade_le z⟩
  obtain ⟨r', hr', hrq, hrp⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists _).mp hl h hh
    (fun d ↦ p d.1) (fun d ↦ q d.1) (hp.isLawfulBelow _) (hq.isLawfulBelow _) fun d ↦ by
      have hd1 : T.toCellScheme.grade d.1 = 1 :=
        le_antisymm d.2.2 ((T.isWellFormed.isWellFormed.gradedIndex_mem d.1).2.1)
      exact (hag d.1 hd1).symm
  refine ⟨fun z ↦ r' ⟨z, hmem z⟩, ?_, fun z hz ↦ ?_, fun z ↦ hrq ⟨z, hmem z⟩⟩
  · have : T.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 2) fun d ↦ r' ⟨d.1, hmem d.1⟩ := by
      convert hr' using 1
    exact this.isLawful hmem
  · exact hrp ⟨z, ⟨subset_univ _, hz.le⟩⟩

end StageType

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {hLR : I.left = I.right}

/-- The cell map of the doubled lower layer at a private copy. -/
theorem lowerCell_left (z : Fin I.left.card) :
    I.lowerCell hLR (Fin.castAdd _ (StageType.faceCell I.restrictFace_left z)) = z := by
  rw [lowerCell, Fin.append_left, doublingCell_faceCell_left]

/-- The cell map of the doubled lower layer at a donor copy. -/
theorem lowerCell_right (z : Fin I.left.card) :
    I.lowerCell hLR (Fin.castAdd _ (StageType.faceCell (I.restrictFace_right_left hLR) z)) = z := by
  rw [lowerCell, Fin.append_left, doublingCell_faceCell_right]

/-- The cell map of the doubled lower layer at a copy of full scope. -/
theorem lowerCell_natAdd (i : Fin (I.nFull 1)) :
    I.lowerCell hLR (Fin.natAdd _ i) = I.left.toScheme.fullCell 1 i := by
  rw [lowerCell, Fin.append_right]

/-- A cell of `T` at `(univ, 1)` gives a copy of full scope at every positive grade at most `1`. -/
theorem exists_full_lower (hI : I.left.IsLegal) {i : ℕ} (hi : 0 < i) (hi1 : i ≤ 1) :
    ∃ a, (I.doubledLower hLR).toCellScheme.gradedIndex a = ((univ : Finset (Fin 3)), i) := by
  obtain ⟨c, hc⟩ := hI.isComplete ((univ : Finset (Fin 2)), 1)
    ⟨I.left.univ_mem_faces, one_pos, by simp⟩
  obtain ⟨i₀, -⟩ := Scheme.exists_fullCell_eq hc
  obtain rfl : i = 1 := by omega
  exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-- Every cell of the doubled lower layer has positive grade. -/
theorem grade_pos_lower (d : Fin (I.doubledLower hLR).card) :
    0 < (I.doubledLower hLR).toCellScheme.grade d :=
  ((I.isWellFormed_doubledLower hLR).isWellFormed.gradedIndex_mem d).2.1

/-- **The lift of the doubled lower layer from the first coatom at the grade `1`**, by the
symmetric fill. -/
theorem cappedLift_doubledLower_left (hI : I.left.IsLegal) :
    (I.doubledLower hLR).rows.CappedLift (X := (univ.erase (Fin.last 2), 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  have hL := I.restrictFace_left
  have h := (I.isDoubling_doubledLower hLR).cappedLift_coatom (f := Coatom.left 1)
    collapseLast_left (cp := fun z ↦ Fin.castAdd _ (StageType.faceCell hL z))
    (fun z ↦ lowerCell_left z)
    (fun z ↦ by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact Prod.ext (StageType.scope_faceCell _ _) (StageType.grade_faceCell _ _))
    (fun d hd ↦ by
      induction d using Fin.addCases with
      | right i =>
        exfalso
        rw [Scheme.appendFullCellsScheme_scope_natAdd] at hd
        exact Coatom.univ_map_left_ne (subset_antisymm (subset_univ _) hd)
      | left a =>
        rw [Scheme.appendFullCellsScheme_scope_castAdd] at hd
        simp only
        rw [lowerCell, Fin.append_left, I.faceCell_left_of_subset hLR hd])
    (j := 1) (fun i hi hij ↦ exists_full_lower hI hi hij) grade_pos_lower
  rw [Coatom.univ_map_left] at h
  exact h

/-- **The lift of the doubled lower layer from the second coatom at the grade `1`.** -/
theorem cappedLift_doubledLower_right (hI : I.left.IsLegal) :
    (I.doubledLower hLR).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  have hR := I.restrictFace_right_left hLR
  have h := (I.isDoubling_doubledLower hLR).cappedLift_coatom (f := Coatom.right 1)
    collapseLast_right (cp := fun z ↦ Fin.castAdd _ (StageType.faceCell hR z))
    (fun z ↦ lowerCell_right z)
    (fun z ↦ by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact Prod.ext (StageType.scope_faceCell _ _) (StageType.grade_faceCell _ _))
    (fun d hd ↦ by
      induction d using Fin.addCases with
      | right i =>
        exfalso
        rw [Scheme.appendFullCellsScheme_scope_natAdd] at hd
        exact Coatom.univ_map_right_ne (subset_antisymm (subset_univ _) hd)
      | left a =>
        rw [Scheme.appendFullCellsScheme_scope_castAdd] at hd
        simp only
        rw [lowerCell, Fin.append_left, I.faceCell_right_of_subset hLR hd])
    (j := 1) (fun i hi hij ↦ exists_full_lower hI hi hij) grade_pos_lower
  rw [Coatom.univ_map_right] at h
  exact h

/-- **Symmetry below `(univ, 1)`**: a labelling of the doubled lower layer lawful below `(univ, 1)`
takes one value on the cells over one cell of `T`. -/
theorem eq_of_isLawfulBelow_lower (hI : I.left.IsLegal)
    {w : Fin (I.doubledLower hLR).card → Label.{u}}
    (hw : (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 1) fun d ↦ w d)
    {d d' : Fin (I.doubledLower hLR).card}
    (hd : (I.doubledLower hLR).toCellScheme.grade d = 1)
    (hd' : (I.doubledLower hLR).toCellScheme.grade d' = 1)
    (hπ : I.lowerCell hLR d = I.lowerCell hLR d') : w d = w d' :=
  (I.isDoubling_doubledLower hLR).eq_of_isLawfulBelow hw
    (fun e he ↦ exists_full_lower hI (grade_pos_lower e) he.2) ⟨subset_univ _, hd.le⟩
    ⟨subset_univ _, hd'.le⟩ hπ

/-- **Gluing two lawful labellings agreeing at the cells of grade `1`** on the doubled lower layer:
the new cells read as the cells of `T` under them. -/
theorem exists_glueSym (hI : I.left.IsLegal) {sL D : Fin I.left.card → Label.{u}}
    (hL : I.left.rows.IsLawful sL) (hD : I.left.rows.IsLawful D)
    (hag : ∀ z, I.left.toCellScheme.grade z = 1 → D z = sL z) :
    ∃ g : Fin (I.doubledLower hLR).card → Label.{u}, (I.doubledLower hLR).rows.IsLawful g ∧
      I.privS hLR g = sL ∧ I.donS hLR g = D ∧
        ∀ i, g (Fin.natAdd _ i) = sL (I.left.toScheme.fullCell 1 i) := by
  obtain ⟨w, hw, hwL, hwR⟩ := I.exists_isLawful_glue hLR hL hD fun z hz ↦
    (hag z (grade_eq_one_of_last_notMem hz)).symm
  have hDb := I.isDoubling_doubledLower hLR
  have hP := hDb.isLawful_comp hL
  set g : Fin (I.doubledLower hLR).card → Label.{u} :=
    Fin.append w fun i ↦ sL (I.left.toScheme.fullCell 1 i)
  -- `g` is the pullback of `sL` at the cells of grade `1`
  have hgP (t : Fin (I.doubledLower hLR).card)
      (ht : (I.doubledLower hLR).toCellScheme.grade t = 1) :
      g t = (sL ∘ I.lowerCell hLR) t := by
    induction t using Fin.addCases with
    | right i => simp only [g, Fin.append_right, Function.comp_apply, lowerCell_natAdd]
    | left a =>
      have ha : I.amalgam.toCellScheme.grade a = 1 := by
        rw [← Scheme.appendFullCellsScheme_grade_castAdd]; exact ht
      simp only [g, Fin.append_left, Function.comp_apply, lowerCell]
      rcases I.eq_faceCell_or hLR a with h | h
      · rw [← h, hwL, doublingCell_faceCell_left]
      · rw [← h, hwR, doublingCell_faceCell_right]
        rw [← h, StageType.grade_faceCell] at ha
        exact hag _ ha
  have hgrade1 (t : Fin (I.doubledLower hLR).card) (i : Fin (I.nFull 1))
      (ht : t ∈ (I.doubledLower hLR).toCellScheme.below
        ((I.doubledLower hLR).toCellScheme.gradedIndex (Fin.natAdd _ i))) :
      (I.doubledLower hLR).toCellScheme.grade t = 1 := by
    have h2 := ht.2
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h2
    exact le_antisymm h2 (grade_pos_lower t)
  refine ⟨g, Scheme.isLawful_appendFullCells (h := I.not_univ_le 1) ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    fun s hs ↦ ?_, ?_, ?_, fun i ↦ Fin.append_right _ _ i⟩
  · convert hw using 1
    funext d
    exact Fin.append_left _ _ d
  · rw [show g (Fin.natAdd _ i) = sL (I.left.toScheme.fullCell 1 i) from Fin.append_right _ _ i]
    have := hL.orderly (I.left.toScheme.fullCell 1 i)
    rwa [show I.left.toCellScheme.grade (I.left.toScheme.fullCell 1 i) = 1 from
      congrArg Prod.snd (Scheme.gradedIndex_fullCell 1 i)] at this
  · have hloc := hP.locality (Fin.natAdd _ i)
    convert hloc using 1
    · funext t
      exact (Scheme.appendFullCells_row_natAdd i t).symm
    · funext t
      rw [hgP t.1 (hgrade1 t.1 i t.2), hgP _ (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)]
  · obtain ⟨a₀, ha₀⟩ := exists_full_lower (hLR := hLR) hI one_pos le_rfl
    obtain ⟨u, hu, hle⟩ := hP.availability s a₀
      (by rw [show (I.doubledLower hLR).toCellScheme.scope a₀ = univ from
        congrArg Prod.fst ha₀]; exact subset_univ _)
      (hs.trans (congrArg Prod.snd ha₀).symm)
    have hu' : (I.doubledLower hLR).toCellScheme.gradedIndex u = ((univ : Finset (Fin 3)), 1) :=
      hu.trans ha₀
    induction u using Fin.addCases with
    | left a =>
      exfalso
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at hu'
      exact I.scope_ne_univ a (congrArg Prod.fst hu')
    | right i =>
      refine ⟨i, ?_⟩
      rw [hgP s hs, hgP _ (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)]
      exact hle
  · funext z
    exact (Fin.append_left _ _ _).trans (hwL z)
  · funext z
    exact (Fin.append_left _ _ _).trans (hwR z)

end Seed

/-! ### Visibility replacement at the threshold `2` of labels self-visible at `1` -/

namespace Label

private theorem mod_eq_one_of {o : Ordinal.{u}} (h1 : ((1 : ℕ) : Ordinal.{u}) ≤ o % ω)
    (h2 : o % ω < ((2 : ℕ) : Ordinal.{u})) : o % ω = ((1 : ℕ) : Ordinal.{u}) := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt o omega0_ne_zero)
  rw [hn] at h1 h2 ⊢
  have a := Nat.cast_le.mp h1
  have b := Nat.cast_lt.mp h2
  rw [show n = 1 by omega]

/-- Visibility replacement at the threshold `2` with value `1` fixes a label self-visible at `1`. -/
theorem visibilityReplace_two_one {x : Label.{u}} (hx : IsSelfVisible 1 x) :
    visibilityReplace 2 1 x = x := by
  induction x using recBotCoeTop with
  | bot => rfl
  | top => rfl
  | coe o =>
    rw [visibilityReplace_coe]
    have h1 := isSelfVisible_coe.mp hx
    by_cases hlt : o % ω < ((2 : ℕ) : Ordinal.{u})
    · rw [Ordinal.visibilityReplace_of_lt hlt, ← mod_eq_one_of h1 hlt, Ordinal.div_add_mod]
    · rw [Ordinal.visibilityReplace_of_le (not_lt.mp hlt) 1]

/-- Visibility replacement at the threshold `2` with a value at most `1` lowers a label
self-visible at `1`. -/
theorem visibilityReplace_two_le {x : Label.{u}} (hx : IsSelfVisible 1 x) {R : ℕ} (hR : R ≤ 1) :
    visibilityReplace 2 R x ≤ x := by
  induction x using recBotCoeTop with
  | bot => exact le_rfl
  | top => exact le_rfl
  | coe o =>
    rw [visibilityReplace_coe]
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    have h1 := isSelfVisible_coe.mp hx
    by_cases hlt : o % ω < ((2 : ℕ) : Ordinal.{u})
    · rw [Ordinal.visibilityReplace_of_lt hlt]
      conv_rhs => rw [← Ordinal.div_add_mod o ω]
      exact (add_le_add_iff_left _).mpr ((Nat.cast_le.mpr hR).trans h1)
    · exact (Ordinal.visibilityReplace_of_le (not_lt.mp hlt) R).le

/-- Visibility replacement at the threshold `2` keeps an agreement capped at a label self-visible
at `2`. -/
theorem min_visibilityReplace_two_eq {h x y : Label.{u}} (hh : IsSelfVisible 2 h) {R : ℕ}
    (hR : R ≤ 2) (hxy : min x h = min y h) :
    min (visibilityReplace 2 R x) h = min (visibilityReplace 2 R y) h := by
  have hmono := monotone_visibilityReplace (k := 2) (i := R) hR
  have key (z : Label.{u}) :
      min (visibilityReplace 2 R z) h = min (visibilityReplace 2 R (min z h)) h := by
    rcases le_total z h with hz | hz
    · rw [min_eq_left hz]
    · rw [min_eq_right hz, hh.visibilityReplace_eq R, min_self,
        min_eq_right ((hh.visibilityReplace_eq R).symm.le.trans (hmono hz))]
  rw [key x, key y, hxy]

end Label

/-! ### The coupled-gate type with the marker at the private copy of `z₂` -/

namespace CoupledGatedExtensionCounterexample

variable (α : Ordinal.{u}) (hα : 1 < α)

/-- **The (R4) cap requests with a separate marker**: as `requestsCP`, with the marker the private
copy of `z₂ = 3` and the marker offset `R < 2`. -/
noncomputable def requestsM (R : ℕ) (hR : R < 2) :
    CapRequests (Fin ((seedCP α hα).doubledLower rfl).card) where
  cap := leftCP α hα 4
  N := 2
  R := R
  R_lt_N := hR
  Z := {rightCP α hα 1}
  F := {rightCP α hα 2}
  T := {rightCP α hα 3, rightCP α hα 4}
  ref _ := leftCP α hα 2
  off _ := 1
  marker := leftCP α hα 3

/-- The bottom class on the cells of the coupled-gate type: `⊥` exactly at the dead cells. -/
def ClassCP (s : Fin 5 → Label.{u}) : Prop := ∀ z, s z = ⊥ ↔ (z = 0 ∨ z = 1)

variable {α hα}

/-- The bottom class of a state is that of its private copy. -/
theorem inBottomClass_iff {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}} :
    InBottomClass (classCellsCP α hα) (classBotCP α hα) e ↔
      ClassCP (fun z ↦ (seedCP α hα).privS rfl e z) := by
  have hl (z : Fin 5) : (seedCP α hα).lowerCell rfl (leftCP α hα z) = z :=
    Seed.lowerCell_left (I := seedCP α hα) (hLR := rfl) z
  have hinj (z z' : Fin 5) (h : leftCP α hα z = leftCP α hα z') : z = z' := by
    have := congrArg ((seedCP α hα).lowerCell rfl) h
    rwa [hl, hl] at this
  constructor
  · intro hcl z
    refine (hcl _ ⟨z, rfl⟩).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h
      · exact Or.inl (hinj _ _ h)
      · exact Or.inr (hinj _ _ h)
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro hcl _ ⟨z, rfl⟩
    refine (hcl z).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases h with h | h
      · exact Or.inl (hinj _ _ h)
      · exact Or.inr (hinj _ _ h)

/-- The bottom class passes along an agreement capped at a positive cap. -/
theorem classCP_of_min_eq {s t : Fin 5 → Label.{u}} {h : Label.{u}} (hh : ⊥ < h)
    (hst : ∀ z, min (s z) h = min (t z) h) (hs : ClassCP s) : ClassCP t := by
  intro z
  rw [← hs z]
  have e := hst z
  constructor
  · intro ht
    rw [ht, min_bot_left] at e
    rcases min_eq_bot.mp e with h' | h'
    · exact h'
    · exact absurd h' hh.ne'
  · intro hs'
    rw [hs', min_bot_left] at e
    rcases min_eq_bot.mp e.symm with h' | h'
    · exact h'
    · exact absurd h' hh.ne'

/-! ### Correctness with the separate marker -/

variable {R : ℕ} {hR : R < 2}

private theorem cases_grade (z : Fin 5) : cellGrade z = 1 ∨ z = 4 := by
  fin_cases z <;> simp [cellGrade]

private theorem grade_leftCP (z : Fin 5) :
    ((seedCP α hα).doubledLower rfl).toCellScheme.grade (leftCP α hα z) = cellGrade z :=
  (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
    (StageType.grade_faceCell (seedCP α hα).restrictFace_left (z : Fin (seedCP α hα).left.card))

private theorem grade_rightCP (z : Fin 5) :
    ((seedCP α hα).doubledLower rfl).toCellScheme.grade (rightCP α hα z) = cellGrade z :=
  (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
    (StageType.grade_faceCell ((seedCP α hα).restrictFace_right_left rfl)
      (z : Fin (seedCP α hα).left.card))

/-- **Symmetry at the grade `1`**: a lawful state reads the two copies of a cell of grade `1`
alike. -/
theorem sym_CP {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (he : ((seedCP α hα).doubledLower rfl).rows.IsLawful e) {z : Fin 5} (hz : cellGrade z = 1) :
    e (rightCP α hα z) = e (leftCP α hα z) :=
  Seed.eq_of_isLawfulBelow_lower (isLegal_P α hα) (he.isLawfulBelow _)
    ((grade_rightCP z).trans hz) ((grade_leftCP z).trans hz)
    ((Seed.lowerCell_right (I := seedCP α hα) (hLR := rfl) z).trans
      (Seed.lowerCell_left (I := seedCP α hα) (hLR := rfl) z).symm)

/-- A lawful state is self-visible at `1` at the copies of the cells of grade `1`. -/
private theorem isSelfVisible_leftCP {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (he : ((seedCP α hα).doubledLower rfl).rows.IsLawful e) {z : Fin 5} (hz : cellGrade z = 1) :
    IsSelfVisible 1 (e (leftCP α hα z)) :=
  ((grade_leftCP z).trans hz) ▸ he.orderly (leftCP α hα z)

/-- **Correctness from the reading of the full cell**: a lawful state reading the donor copy of the
full cell at least as the replaced marker capped at the cap is correct (the requests at the cells
of grade `1` hold by symmetry). -/
theorem isCorrect_requestsM {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (he : ((seedCP α hα).doubledLower rfl).rows.IsLawful e)
    (h4 : min (visibilityReplace 2 R (e (leftCP α hα 3))) (e (leftCP α hα 4)) ≤
      e (rightCP α hα 4)) : (requestsM α hα R hR).IsCorrect e where
  eq_bot z hz := by
    have hz' : z = rightCP α hα 1 := hz
    subst hz'
    change min (e (rightCP α hα 1)) (e (leftCP α hα 4)) = ⊥
    have h1 : e (leftCP α hα 1) = ⊥ :=
      (seedCP α hα).eq_bot_privS_of_row_self rfl (z := (1 : Fin 5)) rfl he
    rw [sym_CP he (z := 1) rfl, h1, min_bot_left]
  eq_refValue f hf := by
    have hf' : f = rightCP α hα 2 := hf
    subst hf'
    change min (e (rightCP α hα 2)) (e (leftCP α hα 4)) =
      min (visibilityReplace 2 1 (e (leftCP α hα 2))) (e (leftCP α hα 4))
    rw [sym_CP he (z := 2) rfl, Label.visibilityReplace_two_one (isSelfVisible_leftCP he rfl)]
  markerValue_le y hy := by
    change min (visibilityReplace 2 R (e (leftCP α hα 3))) (e (leftCP α hα 4)) ≤
      min (e y) (e (leftCP α hα 4))
    rcases hy with rfl | hy
    · rw [sym_CP he (z := 3) rfl]
      exact min_le_min (Label.visibilityReplace_two_le (isSelfVisible_leftCP he rfl) (by omega))
        le_rfl
    · have hy' : y = rightCP α hα 4 := hy
      subst hy'
      exact le_min h4 (min_le_right _ _)

/-- Correctness gives the reading of the full cell. -/
theorem le_of_isCorrect_requestsM {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hc : (requestsM α hα R hR).IsCorrect e) :
    min (visibilityReplace 2 R (e (leftCP α hα 3))) (e (leftCP α hα 4)) ≤ e (rightCP α hα 4) :=
  (hc.markerValue_le _ (Or.inr rfl)).trans (min_le_left _ _)

private theorem grade_le_two_CP (d : Fin ((seedCP α hα).doubledLower rfl).card) :
    ((seedCP α hα).doubledLower rfl).toCellScheme.grade d ≤ 2 := by
  induction d using Fin.addCases with
  | left a =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact Nat.lt_succ_iff.mp ((seedCP α hα).grade_lt a)
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega

/-- **The orbit code of an admitted state is admitted.** -/
theorem admits_orbitCode {W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hadm : (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) W) :
    (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
      (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsp : ((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W = W :=
    funext fun d ↦ CellScheme.splice_of_le (grade_le_two_CP d)
  rw [hsp]
  have hcode : orbitCode 2 W = orbitMap 2 W ∘ W := funext fun d ↦ orbitCode_apply d
  intro hcl
  have hcl' : InBottomClass (classCellsCP α hα) (classBotCP α hα) W := by
    intro d hd
    rw [← hcl d hd, hcode, Function.comp_apply, orbitMap_eq_bot_iff]
  rw [hcode]
  exact (hadm hcl').comp (isWitness_orbitMap 2 W) le_rfl fun _ _ ↦ by
    change 1 ≤ 2
    omega

/-- A state outside the bottom class is admitted. -/
theorem admits_of_not {W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hn : ¬ ClassCP (fun z ↦ (seedCP α hα).privS rfl W z)) :
    (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) W :=
  fun hcl ↦ absurd (inBottomClass_iff.mp hcl) hn

/-- A lawful state agrees with its private copy at the copies of full scope. -/
private theorem natAdd_eq_left {e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (he : ((seedCP α hα).doubledLower rfl).rows.IsLawful e) (i : Fin ((seedCP α hα).nFull 1)) :
    e (Fin.natAdd _ i) =
      e (Fin.castAdd _ (StageType.faceCell (seedCP α hα).restrictFace_left
        ((seedCP α hα).left.toScheme.fullCell 1 i))) := by
  have hg1 : (seedCP α hα).left.toCellScheme.grade ((seedCP α hα).left.toScheme.fullCell 1 i) =
      1 := congrArg Prod.snd (Scheme.gradedIndex_fullCell 1 i)
  refine Seed.eq_of_isLawfulBelow_lower (isLegal_P α hα) (he.isLawfulBelow _)
    (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
    ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      ((StageType.grade_faceCell _ _).trans hg1))
    ((Seed.lowerCell_natAdd (I := seedCP α hα) (hLR := rfl) i).trans
      (Seed.lowerCell_left (I := seedCP α hα) (hLR := rfl) _).symm)

/-! ### The lift provisions with the separate marker -/

private theorem min_eq_of_min_eq_lt {m ma h : Label.{u}} (hm : min m h = min ma h)
    (hlt : h < m) : h ≤ ma := by
  rw [min_eq_right hlt.le] at hm
  exact min_eq_right_iff.mp hm.symm

/-- **The lift provision at the cap `⊥` from the private coatom**: the symmetric fill. -/
theorem botProvisionM_left {f : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hf : ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun d ↦ W d) ∧
      (∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below (univ.erase (Fin.last 2), 2),
        W d = f d) ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
        (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL := Seed.isLawful_privS hf
  obtain ⟨g, hg, hgL, hgR, -⟩ := Seed.exists_glueSym (isLegal_P α hα) hsL hsL fun _ _ ↦ rfl
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Seed.exists_left_of_mem_belowS hd
    exact congrFun hgL z
  · refine admits_orbitCode (isCorrect_requestsM hg ?_).admits
    have e1 : g (rightCP α hα 4) = g (leftCP α hα 4) :=
      (congrFun hgR (4 : Fin 5)).trans (congrFun hgL (4 : Fin 5)).symm
    rw [e1]
    exact min_le_right _ _

theorem leftCP_mem_below (z : Fin 5) :
    leftCP α hα z ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
      (univ.erase (Fin.last 2), 2) :=
  Seed.left_mem_belowS (I := seedCP α hα) (hLR := rfl) z

theorem rightCP_mem_below (z : Fin 5) :
    rightCP α hα z ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) :=
  Seed.right_mem_belowS (I := seedCP α hα) (hLR := rfl) z

/-- **The donor copy of the fill at a positive cap.**  It is the prescription `sL` when `sL` is in
the bottom class and reads the replaced marker above `h`; otherwise the lift of `T` from
`(univ, 1)` to `(univ, 2)` of `sL` at the cells of grade `1` against the donor copy `eR` of the
entry. -/
theorem exists_donorFill (hR2 : R ≤ 2) {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {sL eL eR : Fin 5 → Label.{u}} (hsL : (P α hα).rows.IsLawful sL)
    (heR : (P α hα).rows.IsLawful eR) (hagL : ∀ z, min (sL z) h = min (eL z) h)
    (hsym : ∀ z, cellGrade z = 1 → eR z = eL z)
    (hA : ClassCP eL → min (visibilityReplace 2 R (eL 3)) (eL 4) ≤ eR 4) :
    ∃ D : Fin 5 → Label.{u}, (P α hα).rows.IsLawful D ∧
      (∀ z, cellGrade z = 1 → D z = sL z) ∧ (∀ z, min (D z) h = min (eR z) h) ∧
      (ClassCP sL → min (visibilityReplace 2 R (sL 3)) (sL 4) ≤ D 4) := by
  have hm : min (min (visibilityReplace 2 R (sL 3)) (sL 4)) h =
      min (min (visibilityReplace 2 R (eL 3)) (eL 4)) h := by
    rw [inf_inf_distrib_right, inf_inf_distrib_right (visibilityReplace 2 R (eL 3)),
      Label.min_visibilityReplace_two_eq hh hR2 (hagL 3), hagL 4]
  obtain ⟨r, hr, hrsL, hreR⟩ : ∃ r : Fin 5 → Label.{u}, (P α hα).rows.IsLawful r ∧
      (∀ z, cellGrade z = 1 → r z = sL z) ∧ ∀ z, min (r z) h = min (eR z) h :=
    StageType.exists_lift_one_two (isLegal_P α hα) hsL heR hh
      fun z hz ↦ (hagL z).trans (by rw [hsym z hz])
  by_cases hc : ClassCP sL ∧ h < min (visibilityReplace 2 R (sL 3)) (sL 4)
  · have hcorr := hA (classCP_of_min_eq hbh hagL hc.1)
    have hma := min_eq_of_min_eq_lt hm hc.2
    refine ⟨sL, hsL, fun _ _ ↦ rfl, fun z ↦ ?_, fun _ ↦ min_le_right _ _⟩
    rcases cases_grade z with hz | rfl
    · rw [hagL z, hsym z hz]
    · rw [min_eq_right (hc.2.le.trans (min_le_right _ _)), min_eq_right (hma.trans hcorr)]
  · refine ⟨r, hr, hrsL, hreR, fun hcl ↦ ?_⟩
    have hle : min (visibilityReplace 2 R (sL 3)) (sL 4) ≤ h :=
      not_lt.mp fun hlt ↦ hc ⟨hcl, hlt⟩
    calc min (visibilityReplace 2 R (sL 3)) (sL 4)
        = min (min (visibilityReplace 2 R (sL 3)) (sL 4)) h := (min_eq_left hle).symm
      _ = min (min (visibilityReplace 2 R (eL 3)) (eL 4)) h := hm
      _ ≤ min (eR 4) h := min_le_min_right _ (hA (classCP_of_min_eq hbh hagL hcl))
      _ = min (r 4) h := (hreR 4).symm
      _ ≤ r 4 := min_le_left _ _

/-- **The private copy of the fill at a positive cap.**  It is the prescription `fR` when the
entry's private copy `eL` is in the bottom class and the replaced marker of the lift of `T` lies
above `h`; otherwise that lift, of `fR` at the cells of grade `1` against `eL`. -/
theorem exists_privateFill (hR2 : R ≤ 2) {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {fR eL eR : Fin 5 → Label.{u}} (hfR : (P α hα).rows.IsLawful fR)
    (heL : (P α hα).rows.IsLawful eL) (hagR : ∀ z, min (fR z) h = min (eR z) h)
    (hsym : ∀ z, cellGrade z = 1 → eR z = eL z)
    (hA : ClassCP eL → min (visibilityReplace 2 R (eL 3)) (eL 4) ≤ eR 4) :
    ∃ L : Fin 5 → Label.{u}, (P α hα).rows.IsLawful L ∧
      (∀ z, cellGrade z = 1 → fR z = L z) ∧ (∀ z, min (L z) h = min (eL z) h) ∧
      (ClassCP L → min (visibilityReplace 2 R (L 3)) (L 4) ≤ fR 4) := by
  obtain ⟨r, hr, hrfR, hreL⟩ : ∃ r : Fin 5 → Label.{u}, (P α hα).rows.IsLawful r ∧
      (∀ z, cellGrade z = 1 → r z = fR z) ∧ ∀ z, min (r z) h = min (eL z) h :=
    StageType.exists_lift_one_two (isLegal_P α hα) hfR heL hh
      fun z hz ↦ (hagR z).trans (by rw [hsym z hz])
  have hm : min (min (visibilityReplace 2 R (r 3)) (r 4)) h =
      min (min (visibilityReplace 2 R (eL 3)) (eL 4)) h := by
    rw [inf_inf_distrib_right, inf_inf_distrib_right (visibilityReplace 2 R (eL 3)),
      Label.min_visibilityReplace_two_eq hh hR2 (hreL 3), hreL 4]
  by_cases hc : ClassCP eL ∧ h < min (visibilityReplace 2 R (r 3)) (r 4)
  · have hcorr := hA hc.1
    have hma := min_eq_of_min_eq_lt hm hc.2
    refine ⟨fR, hfR, fun _ _ ↦ rfl, fun z ↦ ?_, fun _ ↦ min_le_right _ _⟩
    rcases cases_grade z with hz | rfl
    · rw [hagR z, hsym z hz]
    · rw [hagR 4, min_eq_right (hma.trans hcorr), ← hreL 4,
        min_eq_right (hc.2.le.trans (min_le_right _ _))]
  · refine ⟨r, hr, fun z hz ↦ (hrfR z hz).symm, hreL, fun hcl ↦ ?_⟩
    have hclE := classCP_of_min_eq hbh hreL hcl
    have hle : min (visibilityReplace 2 R (r 3)) (r 4) ≤ h :=
      not_lt.mp fun hlt ↦ hc ⟨hclE, hlt⟩
    calc min (visibilityReplace 2 R (r 3)) (r 4)
        = min (min (visibilityReplace 2 R (r 3)) (r 4)) h := (min_eq_left hle).symm
      _ = min (min (visibilityReplace 2 R (eL 3)) (eL 4)) h := hm
      _ ≤ min (eR 4) h := min_le_min_right _ (hA hclE)
      _ = min (fR 4) h := (hagR 4).symm
      _ ≤ fR 4 := min_le_left _ _

/-- **The glued fill at a positive cap**: gluing a private copy `sL` and a donor copy `D` that
agree at the cells of grade `1`, each agreeing with the entry below `h`, and with the donor copy
reading the replaced marker of `sL` when `sL` is in the bottom class. -/
theorem exists_capGlue {h : Label.{u}} {a : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (ha : ((seedCP α hα).doubledLower rfl).rows.IsLawful a) {sL D : Fin 5 → Label.{u}}
    (hsL : (P α hα).rows.IsLawful sL) (hD : (P α hα).rows.IsLawful D)
    (hDag : ∀ z, cellGrade z = 1 → D z = sL z)
    (hLa : ∀ z, min (sL z) h = min (a (leftCP α hα z)) h)
    (hDa : ∀ z, min (D z) h = min (a (rightCP α hα z)) h)
    (hT : ClassCP sL → min (visibilityReplace 2 R (sL 3)) (sL 4) ≤ D 4) :
    ∃ g : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawful g ∧
      (seedCP α hα).privS rfl g = sL ∧ (seedCP α hα).donS rfl g = D ∧
      (∀ d, min (g d) h = min (a d) h) ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
        (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  obtain ⟨g, hg, hgL, hgR, hgN⟩ :=
    Seed.exists_glueSym (I := seedCP α hα) (hLR := rfl) (isLegal_P α hα) hsL hD hDag
  refine ⟨g, hg, hgL, hgR, fun d ↦ ?_, ?_⟩
  · induction d using Fin.addCases with
    | right i =>
      rw [hgN, natAdd_eq_left ha i]
      exact hLa _
    | left e =>
      rcases (seedCP α hα).eq_faceCell_or rfl e with he | he
      · rw [← he]
        exact (congrArg (min · h) (congrFun hgL _)).trans (hLa _)
      · rw [← he]
        exact (congrArg (min · h) (congrFun hgR _)).trans (hDa _)
  · by_cases hcl : ClassCP sL
    · refine admits_orbitCode (isCorrect_requestsM hg ?_).admits
      have e3 : g (leftCP α hα 3) = sL 3 := congrFun hgL (3 : Fin 5)
      have e4 : g (leftCP α hα 4) = sL 4 := congrFun hgL (4 : Fin 5)
      have e4' : g (rightCP α hα 4) = D 4 := congrFun hgR (4 : Fin 5)
      rw [e3, e4, e4']
      exact hT hcl
    · exact admits_orbitCode (admits_of_not (by rw [hgL]; exact hcl))

/-- The (R4) request at the full cell, for an admitted entry in the bottom class. -/
theorem le_of_admits {a : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hA : (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) a)
    (hc : ClassCP fun z ↦ a (leftCP α hα z)) :
    min (visibilityReplace 2 R (a (leftCP α hα 3))) (a (leftCP α hα 4)) ≤
      a (rightCP α hα 4) :=
  le_of_isCorrect_requestsM (hA (inBottomClass_iff.mpr hc))

/-- **The lift provision at a positive cap from the private coatom**: the private copy of the
prescription glued to `exists_donorFill`. -/
theorem capProvisionM_left {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (ha : ((seedCP α hα).doubledLower rfl).rows.IsLawful a)
    (hA : (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) a)
    {f : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hf : ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
      (univ.erase (Fin.last 2), 2), min (f d) h = min (a d) h) :
    ∃ W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun d ↦ W d) ∧
      (∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below (univ.erase (Fin.last 2), 2),
        W d = f d) ∧
      (∀ d, ((seedCP α hα).doubledLower rfl).toCellScheme.grade d ≤ 2 →
        min (W d) h = min (a d) h) ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
        (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL : (P α hα).rows.IsLawful fun z ↦ f (leftCP α hα z) := Seed.isLawful_privS hf
  have heR : (P α hα).rows.IsLawful fun z ↦ a (rightCP α hα z) :=
    Seed.isLawful_donS (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  obtain ⟨D, hD, hDag, hDa, hDT⟩ := exists_donorFill (R := R) (by omega) hh hbh
    (sL := fun z ↦ f (leftCP α hα z)) (eL := fun z ↦ a (leftCP α hα z))
    (eR := fun z ↦ a (rightCP α hα z)) hsL heR (fun z ↦ hfa _ (leftCP_mem_below z))
    (fun z hz ↦ sym_CP ha hz) (le_of_admits hA)
  obtain ⟨g, hg, hgL, -, hga, hgA⟩ := exists_capGlue (R := R) (hR := hR) ha hsL hD hDag
    (fun z ↦ hfa _ (leftCP_mem_below z)) hDa hDT
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hga d, hgA⟩
  obtain ⟨z, rfl⟩ := Seed.exists_left_of_mem_belowS hd
  exact congrFun hgL z

/-- **The lift provision at the cap `⊥` from the donor coatom**: the symmetric fill. -/
theorem botProvisionM_right {f : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hf : ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) (fun d ↦ f d)) :
    ∃ W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun d ↦ W d) ∧
      (∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
        (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsR := Seed.isLawful_donS hf
  obtain ⟨g, hg, hgL, hgR, -⟩ := Seed.exists_glueSym (isLegal_P α hα) hsR hsR fun _ _ ↦ rfl
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Seed.exists_right_of_mem_belowS hd
    exact congrFun hgR z
  · refine admits_orbitCode (isCorrect_requestsM hg ?_).admits
    have e1 : g (rightCP α hα 4) = g (leftCP α hα 4) :=
      (congrFun hgR (4 : Fin 5)).trans (congrFun hgL (4 : Fin 5)).symm
    rw [e1]
    exact min_le_right _ _

/-- **The lift provision at a positive cap from the donor coatom**: `exists_privateFill` glued to
the donor copy of the prescription. -/
theorem capProvisionM_right {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (ha : ((seedCP α hα).doubledLower rfl).rows.IsLawful a)
    (hA : (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) a)
    {f : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u}}
    (hf : ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2), min (f d) h = min (a d) h) :
    ∃ W : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
        (fun d ↦ W d) ∧
      (∀ d ∈ ((seedCP α hα).doubledLower rfl).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      (∀ d, ((seedCP α hα).doubledLower rfl).toCellScheme.grade d ≤ 2 →
        min (W d) h = min (a d) h) ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα)
        (orbitCode 2 (((seedCP α hα).doubledLower rfl).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hfR : (P α hα).rows.IsLawful fun z ↦ f (rightCP α hα z) := Seed.isLawful_donS hf
  have heL : (P α hα).rows.IsLawful fun z ↦ a (leftCP α hα z) :=
    Seed.isLawful_privS (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  obtain ⟨L, hL, hLag, hLa, hLT⟩ := exists_privateFill (R := R) (by omega) hh hbh
    (fR := fun z ↦ f (rightCP α hα z)) (eL := fun z ↦ a (leftCP α hα z))
    (eR := fun z ↦ a (rightCP α hα z)) hfR heL (fun z ↦ hfa _ (rightCP_mem_below z))
    (fun z hz ↦ sym_CP ha hz) (le_of_admits hA)
  obtain ⟨g, hg, -, hgR, hga, hgA⟩ := exists_capGlue (R := R) (hR := hR) ha hL hfR hLag
    hLa (fun z ↦ hfa _ (rightCP_mem_below z)) hLT
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hga d, hgA⟩
  obtain ⟨z, rfl⟩ := Seed.exists_right_of_mem_belowS hd
  exact congrFun hgR z

/-! ### Legality of the admitted layer with the separate marker -/

private theorem erase_ne_univM (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

/-- **The lift from the private coatom into the admitted layer** with the separate marker. -/
theorem cappedLift_admittedLayerM_left :
    (((seedCP α hα).doubledLower rfl).admittedFieldLayer 2
      ((requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα))
        ((seedCP α hα).not_univ_two_le_doubledLower rfl)).rows.CappedLift
      (X := (univ.erase (Fin.last 2), 2)) (Y := ((univ : Finset (Fin 3)), 2))
        ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := (seedCP α hα).not_univ_two_le_doubledLower rfl)
    ((seedCP α hα).isConsistent_doubledLower rfl (isLegal_P α hα))
    (CapRequests.admits_bot _ _ _) (erase_ne_univM _)
    ⟨_, Seed.gradedIndex_left_cap (I := seedCP α hα) (hLR := rfl) (b := (4 : Fin 5)) rfl⟩
    (Seed.cappedLift_doubledLower_left (isLegal_P α hα))
    (fun _ hf ↦ botProvisionM_left hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionM_left hh hbh ha hA hf hfa)

/-- **The lift from the donor coatom into the admitted layer** with the separate marker. -/
theorem cappedLift_admittedLayerM_right :
    (((seedCP α hα).doubledLower rfl).admittedFieldLayer 2
      ((requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα))
        ((seedCP α hα).not_univ_two_le_doubledLower rfl)).rows.CappedLift
      (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2)) (Y := ((univ : Finset (Fin 3)), 2))
        ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := (seedCP α hα).not_univ_two_le_doubledLower rfl)
    ((seedCP α hα).isConsistent_doubledLower rfl (isLegal_P α hα))
    (CapRequests.admits_bot _ _ _) (erase_ne_univM _)
    ⟨_, Seed.gradedIndex_right_cap (I := seedCP α hα) (hLR := rfl) (b := (4 : Fin 5)) rfl⟩
    (Seed.cappedLift_doubledLower_right (isLegal_P α hα))
    (fun _ hf ↦ botProvisionM_right hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionM_right hh hbh ha hA hf hfa)

variable (α hα R hR) in
/-- **The admitted completion at the coupled-gate type with the separate marker.**  For the (R4)
cap requests of the self-seed of `P α` with the cap the private copy of the full cell `C` and the
marker the private copy of `z₂`, at any offset `R < 2`, the admitted layer at the grade `2` over
the doubled lower layer is legal below the full grade. -/
theorem isLegalBelowFullGrade_admittedLayerM :
    (((seedCP α hα).doubledLower rfl).admittedFieldLayer 2
      ((requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα))
        ((seedCP α hα).not_univ_two_le_doubledLower rfl)).IsLegalBelowFullGrade :=
  (seedCP α hα).isLegalBelowFullGrade_admittedDoubledLower rfl (isLegal_P α hα)
    (CapRequests.admits_bot _ _ _)
    ((seedCP α hα).isBountiful_admittedDoubledLower rfl
      (Seed.cappedLift_doubledLower_left (isLegal_P α hα))
      (Seed.cappedLift_doubledLower_right (isLegal_P α hα))
      cappedLift_admittedLayerM_left cappedLift_admittedLayerM_right)

/-! ### The marker survives the obstruction -/

private theorem omegaAdd_one_lt_two' : omegaAdd.{u} 1 < omegaAdd 2 := by
  unfold omegaAdd
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
    ((add_lt_add_iff_left _).mpr
      ((Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : (1 : ℕ) < 2))))

variable (α hα R hR) in
/-- **The hypothesis of the obstruction fails for the separate marker**
(`Seed.not_isBountiful_admittedDoubledLower`, at the cap `b = C` and `y = z₂`, prescription the
row of `C`).  The pullback of the row of the full cell, `(⊥, ⊥, 1, ω + 1, ω + 2)`, to the doubled
lower layer is lawful and admitted, is nonzero at the private copy wherever the row is, and reads
the private copy of `C` strictly above the donor copy of `z₂`. -/
theorem exists_admits_donS_lt_privS :
    ∃ e : Fin ((seedCP α hα).doubledLower rfl).card → Label.{u},
      ((seedCP α hα).doubledLower rfl).rows.IsLawful e ∧
      (requestsM α hα R hR).Admits (classCellsCP α hα) (classBotCP α hα) e ∧
      (∀ z, (P α hα).rowAt (4 : Fin 5) z ≠ ⊥ → e (leftCP α hα z) ≠ ⊥) ∧
      e (rightCP α hα 3) < e (leftCP α hα 4) := by
  have hg4 : (P α hα).toCellScheme.gradedIndex (4 : Fin 5) = ((univ : Finset (Fin 2)), 2) := rfl
  have hs := Scheme.isLawful_rowAt (isLegal_P α hα).isConsistent hg4
  have hrow (z : Fin 5) : (P α hα).rowAt (4 : Fin 5) z = code z := by
    rw [Scheme.rowAt_of_mem (show z ∈ (P α hα).toCellScheme.below
      ((P α hα).toCellScheme.gradedIndex (4 : Fin 5)) by
        rw [hg4]; exact ⟨subset_univ _, (P α hα).grade_le z⟩)]
    fin_cases z <;> rfl
  have he := ((seedCP α hα).isDoubling_doubledLower rfl).isLawful_comp hs
  have hL (z : Fin 5) : ((P α hα).rowAt (4 : Fin 5) ∘ (seedCP α hα).lowerCell rfl)
      (leftCP α hα z) = (P α hα).rowAt (4 : Fin 5) z :=
    congrArg ((P α hα).rowAt (4 : Fin 5)) (Seed.lowerCell_left (I := seedCP α hα) (hLR := rfl) z)
  have hR (z : Fin 5) : ((P α hα).rowAt (4 : Fin 5) ∘ (seedCP α hα).lowerCell rfl)
      (rightCP α hα z) = (P α hα).rowAt (4 : Fin 5) z :=
    congrArg ((P α hα).rowAt (4 : Fin 5)) (Seed.lowerCell_right (I := seedCP α hα) (hLR := rfl) z)
  refine ⟨_, he, (isCorrect_requestsM he ?_).admits, fun z hz ↦ (hL z).trans_ne hz, ?_⟩
  · exact (min_le_right _ _).trans_eq ((hL 4).trans (hR 4).symm)
  · calc _ = (P α hα).rowAt (4 : Fin 5) (3 : Fin 5) := hR 3
      _ = omegaAdd 1 := hrow 3
      _ < omegaAdd 2 := omegaAdd_one_lt_two'
      _ = (P α hα).rowAt (4 : Fin 5) (4 : Fin 5) := (hrow 4).symm
      _ = _ := (hL 4).symm

end CoupledGatedExtensionCounterexample



end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoverySeparateMarker
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryAdmittedMarker

/-!
# The admitted completion for self-seeds at the arity one with a separate marker

Roadmap, Layer 3, 3.1, (R6) and 3.3 (the (R4) cap); the generalization of
`VaughtConjecture.Continuation.StableRecoveryAdmittedMarker` from the coupled-gate type to every
legal self-seed at the arity one.

## The requests

Let `I` be a seed on three points whose two coatom types are equal to a legal stage type `T` on two
points.  **Marked-cap data** on `T` (`StageType.MarkedCap`) are a cap `b`, a marker `m`, an offset
`R < 2`, and three sets of cells of `T` to be read as `⊥`, exactly, and from below, and a set of
cells of `T` forming the bottom class.  The (R4) cap requests on the doubled lower layer
(`Seed.requestsOf`): the cap and the marker are the private copies of `b` and `m` (`N = 2`); the
requested cells are the donor copies; the reference of a cell is the private copy of the cell of
`T` under it, at the offset `1`.  The admission (`Seed.admOf`) is capped correctness in the bottom
class of the private copies.  The marker at the cap (`m = b`) is the degenerate case.

## The hypotheses

* `hI : T.IsLegal`;
* `hb`: the cap has grade `2`;
* `hZ`: the cells read as `⊥` have grade `1` and read themselves at `⊥`;
* `hF`: the cells read exactly have grade `1`;
* `hfull`: every cell of grade `2` is read from below;
* `hlow`: a cell of grade `1` read from below is the marker;
* `hraise : T.HasFullRaise b`: every lawful labelling `s` of `T` has a lawful labelling equal to it
  at the cells of grade `1` and at least `s b` at every cell of grade `2`.

`hraise` holds when the cap is the only cell of grade `2` (`StageType.hasFullRaise_of_unique`) and
when the cells of grade `1` are dead and those of grade `2` labelled `⊤`
(`StageType.hasFullRaise_of_dead_top`).

## Results

* `Seed.isLegalBelowFullGrade_markedLayer`: under the hypotheses, **the admitted layer at the grade
  `2` over the doubled lower layer is legal below the full grade**.  The fills: at the cap `⊥`, the
  raise of the prescription (private coatom) and the prescription with the cells of grade `2` capped
  at `⊥` (donor coatom); at a positive cap `h`, the raise when the prescription is in the bottom
  class with its marker value above `h`, else the lift of `T` from `(univ, 1)` to `(univ, 2)`
  (private coatom), and that lift with the cells of grade `2` capped at `h` (donor coatom).
* `Seed.not_forall_privS_le_donS`: the hypothesis `hA` of the obstruction
  `Seed.not_isBountiful_admittedDoubledLower` fails for every lawful `s` and cell `y` of grade `1`
  with `s y < s b`.
* `Seed.not_isBountiful_markedLayer_of_marker_eq_cap`: `hlow` cannot be dropped: with the marker at
  the cap and a cell `y` of grade `1` read from below with `s y < s b` for a lawful `s` whose `⊥`
  cells are the bottom class and dead, the layer is not bountiful (the coupled-gate type is an
  instance, `CoupledGatedExtensionCounterexample.not_isBountiful_markedLayer_capCP`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace StageType

variable {α : Ordinal.{u}}

/-- **Marked-cap data** on a stage type on two points: the cap, the marker, the marker offset, the
cells read as `⊥`, exactly, and from below, and the bottom class. -/
structure MarkedCap (T : StageType.{u} α 2) where
  /-- The cap. -/
  cap : Fin T.card
  /-- The marker. -/
  marker : Fin T.card
  /-- The marker offset. -/
  R : ℕ
  /-- The marker offset is below `2`. -/
  R_lt_two : R < 2
  /-- The cells read as `⊥`. -/
  zeroCells : Set (Fin T.card)
  /-- The cells read exactly, through themselves at the offset `1`. -/
  exactCells : Set (Fin T.card)
  /-- The cells read from below, through the marker. -/
  readCells : Set (Fin T.card)
  /-- The bottom class: the cells that are `⊥`. -/
  botCells : Set (Fin T.card)

variable {T : StageType.{u} α 2}

namespace MarkedCap

variable (c : T.MarkedCap)

/-- The **marker value** of a labelling of `T`: the replaced marker capped at the cap. -/
noncomputable def value (s : Fin T.card → Label.{u}) : Label.{u} :=
  min (visibilityReplace 2 c.R (s c.marker)) (s c.cap)

/-- A labelling of `T` is **in the bottom class** when it is `⊥` exactly at the bottom cells. -/
def InClass (s : Fin T.card → Label.{u}) : Prop := ∀ z, s z = ⊥ ↔ z ∈ c.botCells

variable {c}

/-- The marker value is at most the cap. -/
theorem value_le_cap (s : Fin T.card → Label.{u}) : c.value s ≤ s c.cap := min_le_right _ _

/-- The marker values of two labellings agreeing under `h` self-visible at `2` agree under `h`. -/
theorem min_value_eq {h : Label.{u}} (hh : IsSelfVisible 2 h) {s t : Fin T.card → Label.{u}}
    (hst : ∀ z, min (s z) h = min (t z) h) : min (c.value s) h = min (c.value t) h := by
  unfold value
  rw [inf_inf_distrib_right, inf_inf_distrib_right (visibilityReplace 2 c.R (t c.marker)),
    Label.min_visibilityReplace_two_eq hh (by have := c.R_lt_two; omega) (hst c.marker),
    hst c.cap]

/-- The bottom class passes along an agreement capped at a positive cap. -/
theorem InClass.of_min_eq {s t : Fin T.card → Label.{u}} {h : Label.{u}} (hh : ⊥ < h)
    (hst : ∀ z, min (s z) h = min (t z) h) (hs : c.InClass s) : c.InClass t := by
  intro z
  rw [← hs z]
  have e := hst z
  constructor
  · intro ht
    rw [ht, min_bot_left] at e
    rcases min_eq_bot.mp e with h' | h'
    · exact h'
    · exact absurd h' hh.ne'
  · intro hs'
    rw [hs', min_bot_left] at e
    rcases min_eq_bot.mp e.symm with h' | h'
    · exact h'
    · exact absurd h' hh.ne'

end MarkedCap

/-- The cells of a stage type on two points have grade `1` or `2`. -/
theorem grade_one_or_two' (z : Fin T.card) :
    T.toCellScheme.grade z = 1 ∨ T.toCellScheme.grade z = 2 := by
  have h0 : 0 < T.toCellScheme.grade z := (T.isWellFormed.isWellFormed.gradedIndex_mem z).2.1
  have h2 := T.grade_le z
  omega

/-- **The raise at a cap `b`**: every lawful labelling `s` has a lawful labelling equal to it at
the cells of grade `1` and at least `s b` at every cell of grade `2`. -/
def HasFullRaise (T : StageType.{u} α 2) (b : Fin T.card) : Prop :=
  ∀ s : Fin T.card → Label.{u}, T.rows.IsLawful s → ∃ D : Fin T.card → Label.{u},
    T.rows.IsLawful D ∧ (∀ z, T.toCellScheme.grade z = 1 → D z = s z) ∧
      ∀ z, T.toCellScheme.grade z = 2 → s b ≤ D z

/-- The raise holds when the cap is the only cell of grade `2`: the labelling itself. -/
theorem hasFullRaise_of_unique {b : Fin T.card} (hu : ∀ z, T.toCellScheme.grade z = 2 → z = b) :
    T.HasFullRaise b :=
  fun s hs ↦ ⟨s, hs, fun _ _ ↦ rfl, fun z hz ↦ (hu z hz) ▸ le_rfl⟩

/-- The raise holds when the cells of grade `1` are dead and those of grade `2` are labelled `⊤`:
the labels capped at `s b`. -/
theorem hasFullRaise_of_dead_top (hd : T.HasDeadLowCells) (ht : T.HasTopFullCells)
    {b : Fin T.card} (hb : T.toCellScheme.grade b = 2) : T.HasFullRaise b := by
  intro s hs
  have hvs : IsSelfVisible 2 (s b) := hb ▸ hs.orderly b
  refine ⟨fun z ↦ min (T.label z) (s b),
    T.isLawful.min_const_of_isSelfVisible (K := 2) (fun d ↦ T.grade_le d) hvs, fun z hz ↦ ?_,
    fun z hz ↦ by simp only [ht z hz, min_top_left, le_refl]⟩
  simp only
  rw [hd.eq_bot T.isLawful hz, min_bot_left, hd.eq_bot hs hz]

/-- Capping the cells of grade `2` of a lawful labelling at `h` self-visible at `2`. -/
theorem isLawful_capTwo {s : Fin T.card → Label.{u}} (hs : T.rows.IsLawful s) {h : Label.{u}}
    (hh : IsSelfVisible 2 h) :
    T.rows.IsLawful fun z ↦ if T.toCellScheme.grade z = 2 then min (s z) h else s z :=
  hs.capTopGrade (fun d ↦ T.grade_le d) hh

end StageType

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {hLR : I.left = I.right}

variable (I hLR) in
/-- The private copy of a cell of `T` in the doubled lower layer. -/
noncomputable abbrev leftCell (z : Fin I.left.card) : Fin (I.doubledLower hLR).card :=
  Fin.castAdd _ (StageType.faceCell I.restrictFace_left z)

variable (I hLR) in
/-- The donor copy of a cell of `T` in the doubled lower layer. -/
noncomputable abbrev rightCell (z : Fin I.left.card) : Fin (I.doubledLower hLR).card :=
  Fin.castAdd _ (StageType.faceCell (I.restrictFace_right_left hLR) z)

theorem grade_leftCell (z : Fin I.left.card) :
    (I.doubledLower hLR).toCellScheme.grade (I.leftCell hLR z) = I.left.toCellScheme.grade z :=
  (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
    (StageType.grade_faceCell I.restrictFace_left z)

theorem grade_rightCell (z : Fin I.left.card) :
    (I.doubledLower hLR).toCellScheme.grade (I.rightCell hLR z) = I.left.toCellScheme.grade z :=
  (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
    (StageType.grade_faceCell (I.restrictFace_right_left hLR) z)

/-- **Symmetry at the grade `1`**: a lawful labelling of the doubled lower layer agrees at the two
copies of a cell of grade `1`. -/
theorem eq_of_grade_one (hI : I.left.IsLegal) {e : Fin (I.doubledLower hLR).card → Label.{u}}
    (he : (I.doubledLower hLR).rows.IsLawful e) {z : Fin I.left.card}
    (hz : I.left.toCellScheme.grade z = 1) : I.donS hLR e z = I.privS hLR e z :=
  eq_of_isLawfulBelow_lower hI (he.isLawfulBelow _) ((grade_rightCell z).trans hz)
    ((grade_leftCell z).trans hz) ((lowerCell_right z).trans (lowerCell_left z).symm)

/-- A lawful labelling of the doubled lower layer is self-visible at `1` at the private copy of a
cell of grade `1`. -/
theorem isSelfVisible_privS {e : Fin (I.doubledLower hLR).card → Label.{u}}
    (he : (I.doubledLower hLR).rows.IsLawful e) {z : Fin I.left.card}
    (hz : I.left.toCellScheme.grade z = 1) : IsSelfVisible 1 (I.privS hLR e z) :=
  ((grade_leftCell z).trans hz) ▸ he.orderly (I.leftCell hLR z)

/-- A lawful labelling of the doubled lower layer is self-visible at `2` at the private copy of a
cell of grade `2`. -/
theorem isSelfVisible_privS_two {e : Fin (I.doubledLower hLR).card → Label.{u}}
    (he : (I.doubledLower hLR).rows.IsLawful e) {z : Fin I.left.card}
    (hz : I.left.toCellScheme.grade z = 2) : IsSelfVisible 2 (I.privS hLR e z) :=
  ((grade_leftCell z).trans hz) ▸ he.orderly (I.leftCell hLR z)

/-! ### The requests -/

variable (I hLR) in
/-- **The (R4) cap requests of marked-cap data** on the doubled lower layer. -/
noncomputable def requestsOf (c : I.left.MarkedCap) :
    CapRequests (Fin (I.doubledLower hLR).card) where
  cap := I.leftCell hLR c.cap
  N := 2
  R := c.R
  R_lt_N := c.R_lt_two
  Z := I.rightCell hLR '' c.zeroCells
  F := I.rightCell hLR '' c.exactCells
  T := I.rightCell hLR '' c.readCells
  ref d := I.leftCell hLR (I.lowerCell hLR d)
  off _ := 1
  marker := I.leftCell hLR c.marker

variable (I hLR) in
/-- **The admission of marked-cap data**: capped correctness in the bottom class of the private
copies. -/
def admOf (c : I.left.MarkedCap) (e : Fin (I.doubledLower hLR).card → Label.{u}) : Prop :=
  (I.requestsOf hLR c).Admits (Set.range (I.leftCell hLR)) (I.leftCell hLR '' c.botCells) e

variable (I hLR) in
/-- **The admitted layer of marked-cap data** at the grade `2` over the doubled lower layer. -/
noncomputable abbrev markedLayer (c : I.left.MarkedCap) : Scheme.{u} 3 :=
  (I.doubledLower hLR).admittedFieldLayer 2 (I.admOf hLR c) (I.not_univ_two_le_doubledLower hLR)

variable {c : I.left.MarkedCap}

/-- The bottom class of a state is that of its private copy. -/
theorem inBottomClass_iff {e : Fin (I.doubledLower hLR).card → Label.{u}} :
    InBottomClass (Set.range (I.leftCell hLR)) (I.leftCell hLR '' c.botCells) e ↔
      c.InClass (I.privS hLR e) := by
  have hinj (z z' : Fin I.left.card) (h : I.leftCell hLR z = I.leftCell hLR z') : z = z' := by
    have := congrArg (I.lowerCell hLR) h
    rwa [lowerCell_left, lowerCell_left] at this
  have key (z : Fin I.left.card) : I.leftCell hLR z ∈ I.leftCell hLR '' c.botCells ↔
      z ∈ c.botCells :=
    ⟨fun ⟨z', hz', he⟩ ↦ hinj _ _ he ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  constructor
  · intro hcl z
    exact (hcl _ ⟨z, rfl⟩).trans (key z)
  · rintro hcl _ ⟨z, rfl⟩
    exact (hcl z).trans (key z).symm

/-- **Correctness**: a lawful state whose donor copy reads every cell of grade `2` at least as the
marker value of its private copy is correct. -/
theorem isCorrect_requestsOf (hI : I.left.IsLegal)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {e : Fin (I.doubledLower hLR).card → Label.{u}} (he : (I.doubledLower hLR).rows.IsLawful e)
    (h4 : ∀ y, I.left.toCellScheme.grade y = 2 → c.value (I.privS hLR e) ≤ I.donS hLR e y) :
    (I.requestsOf hLR c).IsCorrect e where
  eq_bot := by
    rintro _ ⟨z, hz, rfl⟩
    change min (I.donS hLR e z) (I.privS hLR e c.cap) = ⊥
    rw [eq_of_grade_one hI he (hZ z hz).1, I.eq_bot_privS_of_row_self hLR (hZ z hz).2 he,
      min_bot_left]
  eq_refValue := by
    rintro _ ⟨f, hf, rfl⟩
    change min (I.donS hLR e f) (I.privS hLR e c.cap) =
      min (visibilityReplace 2 1 (e (I.leftCell hLR (I.lowerCell hLR (I.rightCell hLR f)))))
        (I.privS hLR e c.cap)
    rw [lowerCell_right]
    change min (I.donS hLR e f) _ = min (visibilityReplace 2 1 (I.privS hLR e f)) _
    rw [eq_of_grade_one hI he (hF f hf),
      Label.visibilityReplace_two_one (isSelfVisible_privS he (hF f hf))]
  markerValue_le := by
    rintro _ ⟨y, hy, rfl⟩
    change c.value (I.privS hLR e) ≤ min (I.donS hLR e y) (I.privS hLR e c.cap)
    rcases grade_one_or_two' y with h1 | h2
    · have hym := hlow y hy h1
      subst hym
      rw [eq_of_grade_one hI he h1]
      exact min_le_min (Label.visibilityReplace_two_le (isSelfVisible_privS he h1)
        (by have := c.R_lt_two; omega)) le_rfl
    · exact le_min (h4 y h2) (MarkedCap.value_le_cap _)

/-- Correctness gives the reading of every cell read from below. -/
theorem le_of_isCorrect_requestsOf {e : Fin (I.doubledLower hLR).card → Label.{u}}
    (hc : (I.requestsOf hLR c).IsCorrect e) {y : Fin I.left.card} (hy : y ∈ c.readCells) :
    c.value (I.privS hLR e) ≤ I.donS hLR e y :=
  (hc.markerValue_le _ ⟨y, hy, rfl⟩).trans (min_le_left _ _)

/-- The reading of the cells of grade `2` by an admitted state in the bottom class. -/
theorem le_of_admOf (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    {e : Fin (I.doubledLower hLR).card → Label.{u}} (hA : I.admOf hLR c e)
    (hc : c.InClass (I.privS hLR e)) (y : Fin I.left.card)
    (hy : I.left.toCellScheme.grade y = 2) : c.value (I.privS hLR e) ≤ I.donS hLR e y :=
  le_of_isCorrect_requestsOf (hA (inBottomClass_iff.mpr hc)) (hfull y hy)

private theorem grade_le_two_doubled (d : Fin (I.doubledLower hLR).card) :
    (I.doubledLower hLR).toCellScheme.grade d ≤ 2 := by
  induction d using Fin.addCases with
  | left a =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact Nat.lt_succ_iff.mp (I.grade_lt a)
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega

/-- **The orbit code of an admitted state is admitted.** -/
theorem admOf_orbitCode {W : Fin (I.doubledLower hLR).card → Label.{u}} (hadm : I.admOf hLR c W) :
    I.admOf hLR c
      (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsp : (I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W = W :=
    funext fun d ↦ CellScheme.splice_of_le (grade_le_two_doubled d)
  rw [hsp]
  have hcode : orbitCode 2 W = orbitMap 2 W ∘ W := funext fun d ↦ orbitCode_apply d
  intro hcl
  have hcl' : InBottomClass (Set.range (I.leftCell hLR)) (I.leftCell hLR '' c.botCells) W := by
    intro d hd
    rw [← hcl d hd, hcode, Function.comp_apply, orbitMap_eq_bot_iff]
  rw [hcode]
  exact (hadm hcl').comp (isWitness_orbitMap 2 W) le_rfl fun _ _ ↦ by
    change 1 ≤ 2
    omega

/-- A state outside the bottom class is admitted. -/
theorem admOf_of_not {W : Fin (I.doubledLower hLR).card → Label.{u}}
    (hn : ¬ c.InClass (I.privS hLR W)) : I.admOf hLR c W :=
  fun hcl ↦ absurd (inBottomClass_iff.mp hcl) hn

/-- A lawful state agrees with its private copy at the copies of full scope. -/
theorem natAdd_eq_privS (hI : I.left.IsLegal) {e : Fin (I.doubledLower hLR).card → Label.{u}}
    (he : (I.doubledLower hLR).rows.IsLawful e) (i : Fin (I.nFull 1)) :
    e (Fin.natAdd _ i) = I.privS hLR e (I.left.toScheme.fullCell 1 i) := by
  have hg1 : I.left.toCellScheme.grade (I.left.toScheme.fullCell 1 i) = 1 :=
    congrArg Prod.snd (Scheme.gradedIndex_fullCell 1 i)
  exact eq_of_isLawfulBelow_lower hI (he.isLawfulBelow _)
    (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
    ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      ((StageType.grade_faceCell _ _).trans hg1))
    ((lowerCell_natAdd i).trans (lowerCell_left _).symm)

/-- **The capped agreement of a glued state**: a state with private copy `sL` and donor copy `D`,
reading its copies of full scope through `sL`, agrees under `h` with a lawful `a` whose copies
agree with `sL` and `D` under `h`. -/
theorem min_eq_of_copies (hI : I.left.IsLegal) {h : Label.{u}}
    {a g : Fin (I.doubledLower hLR).card → Label.{u}} (ha : (I.doubledLower hLR).rows.IsLawful a)
    (hgN : ∀ i, g (Fin.natAdd _ i) = I.privS hLR g (I.left.toScheme.fullCell 1 i))
    (hL : ∀ z, min (I.privS hLR g z) h = min (I.privS hLR a z) h)
    (hR : ∀ z, min (I.donS hLR g z) h = min (I.donS hLR a z) h) (d) :
    min (g d) h = min (a d) h := by
  induction d using Fin.addCases with
  | right i =>
    rw [hgN, natAdd_eq_privS hI ha i]
    exact hL _
  | left e =>
    rcases I.eq_faceCell_or hLR e with he | he
    · rw [← he]
      exact hL _
    · rw [← he]
      exact hR _

/-- **Admission of a glued state** from the reading of the cells of grade `2` by its donor copy. -/
theorem admOf_orbitCode_of_le (hI : I.left.IsLegal)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {g : Fin (I.doubledLower hLR).card → Label.{u}} (hg : (I.doubledLower hLR).rows.IsLawful g)
    (h4 : c.InClass (I.privS hLR g) →
      ∀ y, I.left.toCellScheme.grade y = 2 → c.value (I.privS hLR g) ≤ I.donS hLR g y) :
    I.admOf hLR c (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  by_cases hcl : c.InClass (I.privS hLR g)
  · exact admOf_orbitCode (isCorrect_requestsOf hI hZ hF hlow hg (h4 hcl)).admits
  · exact admOf_orbitCode (admOf_of_not hcl)

/-! ### The fills -/

/-- **The donor copy of the fill at a positive cap.** -/
theorem exists_donorFill (hI : I.left.IsLegal) (hraise : I.left.HasFullRaise c.cap)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {sL eL eR : Fin I.left.card → Label.{u}} (hsL : I.left.rows.IsLawful sL)
    (heR : I.left.rows.IsLawful eR) (hagL : ∀ z, min (sL z) h = min (eL z) h)
    (hsym : ∀ z, I.left.toCellScheme.grade z = 1 → eR z = eL z)
    (hA : c.InClass eL → ∀ y, I.left.toCellScheme.grade y = 2 → c.value eL ≤ eR y) :
    ∃ D : Fin I.left.card → Label.{u}, I.left.rows.IsLawful D ∧
      (∀ z, I.left.toCellScheme.grade z = 1 → D z = sL z) ∧ (∀ z, min (D z) h = min (eR z) h) ∧
      (c.InClass sL → ∀ y, I.left.toCellScheme.grade y = 2 → c.value sL ≤ D y) := by
  have hm := MarkedCap.min_value_eq (c := c) hh hagL
  obtain ⟨r, hr, hrsL, hreR⟩ := StageType.exists_lift_one_two hI hsL heR hh
    fun z hz ↦ (hagL z).trans (by rw [hsym z hz])
  by_cases hc : c.InClass sL ∧ h < c.value sL
  · have hma : h ≤ c.value eL := by
      have e1 := hm
      rw [min_eq_right hc.2.le] at e1
      exact min_eq_right_iff.mp e1.symm
    have hcl := hc.1.of_min_eq hbh hagL
    obtain ⟨D, hD, hD1, hD2⟩ := hraise sL hsL
    refine ⟨D, hD, hD1, fun z ↦ ?_,
      fun _ y hy ↦ (MarkedCap.value_le_cap _).trans (hD2 y hy)⟩
    rcases grade_one_or_two' z with hz | hz
    · rw [hD1 z hz, hagL z, hsym z hz]
    · rw [min_eq_right (hc.2.le.trans ((MarkedCap.value_le_cap _).trans (hD2 z hz))),
        min_eq_right (hma.trans (hA hcl z hz))]
  · refine ⟨r, hr, hrsL, hreR, fun hcl y hy ↦ ?_⟩
    have hle : c.value sL ≤ h := not_lt.mp fun hlt ↦ hc ⟨hcl, hlt⟩
    calc c.value sL = min (c.value sL) h := (min_eq_left hle).symm
      _ = min (c.value eL) h := hm
      _ ≤ min (eR y) h := min_le_min_right _ (hA (hcl.of_min_eq hbh hagL) y hy)
      _ = min (r y) h := (hreR y).symm
      _ ≤ r y := min_le_left _ _

/-- **The private copy of the fill at a positive cap**: the lift of `T` from `(univ, 1)` to
`(univ, 2)` of the prescription against the private copy of the entry, capped at `h` at the cells
of grade `2`. -/
theorem exists_privateFill (hI : I.left.IsLegal) (hb : I.left.toCellScheme.grade c.cap = 2)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {fR eL eR : Fin I.left.card → Label.{u}} (hfR : I.left.rows.IsLawful fR)
    (heL : I.left.rows.IsLawful eL) (hagR : ∀ z, min (fR z) h = min (eR z) h)
    (hsym : ∀ z, I.left.toCellScheme.grade z = 1 → eR z = eL z)
    (hA : c.InClass eL → ∀ y, I.left.toCellScheme.grade y = 2 → c.value eL ≤ eR y) :
    ∃ L : Fin I.left.card → Label.{u}, I.left.rows.IsLawful L ∧
      (∀ z, I.left.toCellScheme.grade z = 1 → fR z = L z) ∧ (∀ z, min (L z) h = min (eL z) h) ∧
      (c.InClass L → ∀ y, I.left.toCellScheme.grade y = 2 → c.value L ≤ fR y) := by
  obtain ⟨r, hr, hrfR, hreL⟩ := StageType.exists_lift_one_two hI hfR heL hh
    fun z hz ↦ (hagR z).trans (by rw [hsym z hz])
  have hLa (z : Fin I.left.card) :
      min (if I.left.toCellScheme.grade z = 2 then min (r z) h else r z) h = min (eL z) h := by
    split_ifs
    · rw [min_assoc, min_self, hreL]
    · exact hreL z
  refine ⟨_, StageType.isLawful_capTwo hr hh, fun z hz ↦ ?_, hLa, fun hcl y hy ↦ ?_⟩
  · simp only [show I.left.toCellScheme.grade z ≠ 2 by omega, ↓reduceIte]
    exact (hrfR z hz).symm
  · have hle : c.value (fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h else r z) ≤
        h := by
      refine (MarkedCap.value_le_cap _).trans ?_
      simp only [hb, ↓reduceIte]
      exact min_le_right _ _
    calc _ = min (c.value (fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h
            else r z)) h := (min_eq_left hle).symm
      _ = min (c.value eL) h := MarkedCap.min_value_eq hh hLa
      _ ≤ min (eR y) h := min_le_min_right _ (hA (hcl.of_min_eq hbh hLa) y hy)
      _ = min (fR y) h := (hagR y).symm
      _ ≤ fR y := min_le_left _ _

/-! ### The provisions -/

/-- **The lift provision at the cap `⊥` from the private coatom**: the private copy of the
prescription glued to its raise. -/
theorem botProvision_left (hI : I.left.IsLegal) (hraise : I.left.HasFullRaise c.cap)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      I.admOf hLR c (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL := isLawful_privS hf
  obtain ⟨D, hD, hD1, hD2⟩ := hraise _ hsL
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glueSym hI hsL hD hD1
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    admOf_orbitCode_of_le hI hZ hF hlow hg fun _ y hy ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_belowS hd
    exact congrFun hgL z
  · rw [hgL, hgR]
    exact (MarkedCap.value_le_cap _).trans (hD2 y hy)

/-- **The lift provision at the cap `⊥` from the donor coatom**: the donor copy of the
prescription, glued to it with the cells of grade `2` capped at `⊥`. -/
theorem botProvision_right (hI : I.left.IsLegal) (hb : I.left.toCellScheme.grade c.cap = 2)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      I.admOf hLR c (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hfR := isLawful_donS hf
  have hL := StageType.isLawful_capTwo hfR (isSelfVisible_bot 2)
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glueSym hI hL hfR fun z hz ↦ by
    simp only [show I.left.toCellScheme.grade z ≠ 2 by omega, ↓reduceIte]
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    admOf_orbitCode_of_le hI hZ hF hlow hg fun _ y _ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_belowS hd
    exact congrFun hgR z
  · rw [hgL, hgR]
    refine (MarkedCap.value_le_cap _).trans ?_
    simp only [hb, ↓reduceIte, min_bot_right, bot_le]

/-- **The lift provision at a positive cap from the private coatom**: the private copy of the
prescription glued to `exists_donorFill`. -/
theorem capProvision_left (hI : I.left.IsLegal) (hraise : I.left.HasFullRaise c.cap)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin (I.doubledLower hLR).card → Label.{u}} (ha : (I.doubledLower hLR).rows.IsLawful a)
    (hA : I.admOf hLR c a) {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, (I.doubledLower hLR).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admOf hLR c (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsL := isLawful_privS hf
  have heR := isLawful_donS (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hagL (z : Fin I.left.card) : min (I.privS hLR f z) h = min (I.privS hLR a z) h :=
    hfa _ (left_mem_belowS z)
  obtain ⟨D, hD, hD1, hDa, hDT⟩ := exists_donorFill hI hraise hh hbh hsL heR hagL
    (fun z hz ↦ eq_of_grade_one hI ha hz) (le_of_admOf hfull hA)
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glueSym hI hsL hD hD1
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    fun d _ ↦ min_eq_of_copies hI ha (fun i ↦ (hgN i).trans (congrFun hgL _).symm)
      (fun z ↦ by rw [hgL]; exact hagL z)
      (fun z ↦ by rw [hgR]; exact hDa z) d,
    admOf_orbitCode_of_le hI hZ hF hlow hg fun hcl ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_belowS hd
    exact congrFun hgL z
  · rw [hgL, hgR] at *
    exact hDT hcl

/-- **The lift provision at a positive cap from the donor coatom**: `exists_privateFill` glued to
the donor copy of the prescription. -/
theorem capProvision_right (hI : I.left.IsLegal) (hb : I.left.toCellScheme.grade c.cap = 2)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin (I.doubledLower hLR).card → Label.{u}} (ha : (I.doubledLower hLR).rows.IsLawful a)
    (hA : I.admOf hLR c a) {f : Fin (I.doubledLower hLR).card → Label.{u}}
    (hf : (I.doubledLower hLR).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ (I.doubledLower hLR).toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2), min (f d) h = min (a d) h) :
    ∃ W : Fin (I.doubledLower hLR).card → Label.{u},
      (I.doubledLower hLR).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (I.doubledLower hLR).toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2), W d = f d) ∧
      (∀ d, (I.doubledLower hLR).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admOf hLR c (orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hfR := isLawful_donS hf
  have heL := isLawful_privS (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hagR (z : Fin I.left.card) : min (I.donS hLR f z) h = min (I.donS hLR a z) h :=
    hfa _ (right_mem_belowS z)
  obtain ⟨L, hL, hL1, hLa, hLT⟩ := exists_privateFill hI hb hh hbh hfR heL hagR
    (fun z hz ↦ eq_of_grade_one hI ha hz) (le_of_admOf hfull hA)
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glueSym hI hL hfR hL1
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_,
    fun d _ ↦ min_eq_of_copies hI ha (fun i ↦ (hgN i).trans (congrFun hgL _).symm)
      (fun z ↦ by rw [hgL]; exact hLa z)
      (fun z ↦ by rw [hgR]; exact hagR z) d,
    admOf_orbitCode_of_le hI hZ hF hlow hg fun hcl ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_belowS hd
    exact congrFun hgR z
  · rw [hgL, hgR] at *
    exact hLT hcl

/-! ### Legality -/

private theorem erase_ne_univ' (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

/-- **The lift from the private coatom into the admitted layer.** -/
theorem cappedLift_markedLayer_left (hI : I.left.IsLegal) (hraise : I.left.HasFullRaise c.cap)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker) :
    (I.markedLayer hLR c).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_doubledLower hLR)
    (I.isConsistent_doubledLower hLR hI) (CapRequests.admits_bot _ _ _) (erase_ne_univ' _)
    ⟨_, gradedIndex_left_cap hb⟩ (cappedLift_doubledLower_left hI)
    (fun _ hf ↦ botProvision_left hI hraise hZ hF hlow hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦
      capProvision_left hI hraise hZ hF hfull hlow hh hbh ha hA hf hfa)

/-- **The lift from the donor coatom into the admitted layer.** -/
theorem cappedLift_markedLayer_right (hI : I.left.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker) :
    (I.markedLayer hLR c).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_doubledLower hLR)
    (I.isConsistent_doubledLower hLR hI) (CapRequests.admits_bot _ _ _) (erase_ne_univ' _)
    ⟨_, gradedIndex_right_cap hb⟩ (cappedLift_doubledLower_right hI)
    (fun _ hf ↦ botProvision_right hI hb hZ hF hlow hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦
      capProvision_right hI hb hZ hF hfull hlow hh hbh ha hA hf hfa)

/-- **The admitted completion for self-seeds at the arity one with marked-cap data.**  For a seed
whose two coatom types equal a legal stage type `T` on two points, and marked-cap data on `T` with
the cap of grade `2`, the cells read as `⊥` dead of grade `1`, the cells read exactly of grade `1`,
every cell of grade `2` read from below, the marker the only cell of grade `1` read from below, and
the raise of `T` at the cap, the admitted layer at the grade `2` over the doubled lower layer is
legal below the full grade. -/
theorem isLegalBelowFullGrade_markedLayer (hI : I.left.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hfull : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    (hraise : I.left.HasFullRaise c.cap) :
    (I.markedLayer hLR c).IsLegalBelowFullGrade :=
  I.isLegalBelowFullGrade_admittedDoubledLower hLR hI (CapRequests.admits_bot _ _ _)
    (I.isBountiful_admittedDoubledLower hLR (cappedLift_doubledLower_left hI)
      (cappedLift_doubledLower_right hI)
      (cappedLift_markedLayer_left hI hraise hb hZ hF hfull hlow)
      (cappedLift_markedLayer_right hI hb hZ hF hfull hlow))

/-! ### The obstruction -/

/-- **The hypothesis of the obstruction fails** (`Seed.not_isBountiful_admittedDoubledLower`, its
`hA`): for a lawful `s` and a cell `y` of grade `1` with `s y < s b`, the private copy `s` glued to
its raise is admitted, has private copy `s`, and reads the donor copy of `y` below the private
cap. -/
theorem not_forall_privS_le_donS (hI : I.left.IsLegal) (hraise : I.left.HasFullRaise c.cap)
    (hZ : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
      I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hF : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1)
    (hlow : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker)
    {s : Fin I.left.card → Label.{u}} (hs : I.left.rows.IsLawful s) {y : Fin I.left.card}
    (hy : I.left.toCellScheme.grade y = 1) (hlt : s y < s c.cap) :
    ¬ ∀ e, (I.doubledLower hLR).rows.IsLawful e → I.admOf hLR c e →
      (∀ z, s z ≠ ⊥ → I.privS hLR e z ≠ ⊥) → I.privS hLR e c.cap ≤ I.donS hLR e y := by
  intro hA
  obtain ⟨D, hD, hD1, hD2⟩ := hraise s hs
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glueSym hI hs hD hD1
  have hadm : I.admOf hLR c g := (isCorrect_requestsOf hI hZ hF hlow hg fun y' hy' ↦ by
    rw [hgL, hgR]; exact (MarkedCap.value_le_cap _).trans (hD2 y' hy')).admits
  have key := hA g hg hadm fun z hz ↦ by rw [hgL]; exact hz
  rw [hgL, hgR, hD1 y hy] at key
  exact absurd key (not_le.mpr hlt)

/-- **The marker at the cap with a cell of grade `1` read from below** (`hlow` dropped): for a
lawful `s` whose `⊥` cells are the bottom class, all dead, and a cell `y` of grade `1` read from
below with `s y < s b`, the admitted layer is not bountiful. -/
theorem not_isBountiful_markedLayer_of_marker_eq_cap
    (hb : I.left.toCellScheme.grade c.cap = 2) (hm : c.marker = c.cap)
    {y : Fin I.left.card} (hyT : y ∈ c.readCells) (hy : I.left.toCellScheme.grade y = 1)
    {s : Fin I.left.card → Label.{u}} (hs : I.left.rows.IsLawful s) (hlt : s y < s c.cap)
    (hc1 : ∃ x, I.left.toCellScheme.gradedIndex x = ((univ : Finset (Fin 2)), 1))
    (hdead : ∀ z ∈ c.botCells, I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    (hbot : ∀ z ∉ c.botCells, s z ≠ ⊥) :
    ¬ (I.markedLayer hLR c).rows.IsBountiful :=
  I.not_isBountiful_admittedDoubledLower hLR (CapRequests.admits_bot _ _ _) hs hb hy hlt hc1
    fun e he hadm hne ↦ by
      have hcl : c.InClass (I.privS hLR e) := fun z ↦ by
        by_cases hz : z ∈ c.botCells
        · exact ⟨fun _ ↦ hz, fun _ ↦ I.eq_bot_privS_of_row_self hLR (hdead z hz) he⟩
        · exact ⟨fun h ↦ absurd h (hne z (hbot z hz)), fun h ↦ absurd h hz⟩
      have h3 := le_of_isCorrect_requestsOf (hadm (inBottomClass_iff.mpr hcl)) hyT
      unfold MarkedCap.value at h3
      rwa [hm, (isSelfVisible_privS_two he hb).visibilityReplace_eq, min_self] at h3

end Seed

/-! ### Instances -/

namespace CoupledGatedExtensionCounterexample

variable (α : Ordinal.{u}) (hα : 1 < α)

/-- **The separate marker at the coupled-gate type**: cap `C = 4`, marker `z₂ = 3`, offset `R`;
`⊥` at `1`, exactly at `z₁ = 2`, from below at `3` and `4`; bottom class `{0, 1}`. -/
def capSepCP (R : ℕ) (hR : R < 2) : (seedCP α hα).left.MarkedCap where
  cap := ((4 : Fin 5) : Fin (P α hα).card)
  marker := ((3 : Fin 5) : Fin (P α hα).card)
  R := R
  R_lt_two := hR
  zeroCells := ({1} : Set (Fin 5))
  exactCells := ({2} : Set (Fin 5))
  readCells := ({3, 4} : Set (Fin 5))
  botCells := ({0, 1} : Set (Fin 5))

/-- **The marker at the cap at the coupled-gate type** (the requests of `requestsCP`): cap and
marker `C = 4`; the rest as `capSepCP`. -/
def capCP : (seedCP α hα).left.MarkedCap where
  cap := ((4 : Fin 5) : Fin (P α hα).card)
  marker := ((4 : Fin 5) : Fin (P α hα).card)
  R := 0
  R_lt_two := two_pos
  zeroCells := ({1} : Set (Fin 5))
  exactCells := ({2} : Set (Fin 5))
  readCells := ({3, 4} : Set (Fin 5))
  botCells := ({0, 1} : Set (Fin 5))

/-- **The separate marker at the coupled-gate type is an instance**: legal below the full grade. -/
theorem isLegalBelowFullGrade_markedLayer_capSepCP (R : ℕ) (hR : R < 2) :
    ((seedCP α hα).markedLayer rfl (capSepCP α hα R hR)).IsLegalBelowFullGrade :=
  Seed.isLegalBelowFullGrade_markedLayer (isLegal_P α hα) rfl
    (by rintro z rfl; exact ⟨rfl, rfl⟩) (by rintro z rfl; rfl)
    (by
      change ∀ z : Fin 5, cellGrade z = 2 → z = 3 ∨ z = 4
      decide)
    (by
      change ∀ y : Fin 5, y = 3 ∨ y = 4 → cellGrade y = 1 → y = 3
      decide)
    (StageType.hasFullRaise_of_unique (by
      change ∀ z : Fin 5, cellGrade z = 2 → z = 4
      decide))

private theorem omegaAdd_one_lt_two'' : omegaAdd.{u} 1 < omegaAdd 2 := by
  unfold omegaAdd
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr
    ((add_lt_add_iff_left _).mpr
      ((Nat.cast_lt (α := Ordinal.{u})).mpr (by decide : (1 : ℕ) < 2))))

/-- **`hlow` cannot be dropped**: with the marker at the cap and the cell `z₂` of grade `1` read
from below, the admitted layer at the coupled-gate type is not bountiful (prescription: the row of
the full cell, `⊥, ⊥, 1, ω + 1, ω + 2`). -/
theorem not_isBountiful_markedLayer_capCP :
    ¬ ((seedCP α hα).markedLayer rfl (capCP α hα)).rows.IsBountiful := by
  have hg4 : (P α hα).toCellScheme.gradedIndex (4 : Fin 5) = ((univ : Finset (Fin 2)), 2) := rfl
  have hs := Scheme.isLawful_rowAt (isLegal_P α hα).isConsistent hg4
  have hrow (z : Fin 5) : (P α hα).rowAt (4 : Fin 5) z = code z := by
    rw [Scheme.rowAt_of_mem (show z ∈ (P α hα).toCellScheme.below
      ((P α hα).toCellScheme.gradedIndex (4 : Fin 5)) by
        rw [hg4]; exact ⟨subset_univ _, (P α hα).grade_le z⟩)]
    fin_cases z <;> rfl
  refine Seed.not_isBountiful_markedLayer_of_marker_eq_cap rfl rfl
    (y := ((3 : Fin 5) : Fin (P α hα).card)) (Or.inl rfl) rfl hs ?_ ⟨(2 : Fin 5), rfl⟩
    (by rintro z (rfl | rfl) <;> rfl) ?_
  · change (P α hα).rowAt (4 : Fin 5) (3 : Fin 5) < (P α hα).rowAt (4 : Fin 5) (4 : Fin 5)
    rw [hrow, hrow]
    exact omegaAdd_one_lt_two''
  · change ∀ z : Fin 5, ¬ (z = 0 ∨ z = 1) → (P α hα).rowAt (4 : Fin 5) z ≠ ⊥
    intro z hz
    rw [hrow]
    fin_cases z
    · exact absurd (Or.inl rfl) hz
    · exact absurd (Or.inr rfl) hz
    all_goals exact WithBot.coe_ne_bot

end CoupledGatedExtensionCounterexample

namespace GatedExtensionCounterexample

variable (α : Ordinal.{u})

/-- **The marker at the cap at the private type `P`** (the degenerate case): cap and marker the
full cell `4`, offset `R`; nothing read as `⊥` or exactly; both full cells read from below; bottom
class the dead cells `{0, 1, 2}`. -/
def capP (R : ℕ) (hR : R < 2) : (seedP α).left.MarkedCap where
  cap := ((4 : Fin 5) : Fin (P α).card)
  marker := ((4 : Fin 5) : Fin (P α).card)
  R := R
  R_lt_two := hR
  zeroCells := ∅
  exactCells := ∅
  readCells := ({3, 4} : Set (Fin 5))
  botCells := ({0, 1, 2} : Set (Fin 5))

/-- **The marker at the cap at `P` is an instance**: legal below the full grade (the raise from the
dead cells of grade `1` and the full cells labelled `⊤`). -/
theorem isLegalBelowFullGrade_markedLayer_capP (R : ℕ) (hR : R < 2) :
    ((seedP α).markedLayer rfl (capP α R hR)).IsLegalBelowFullGrade :=
  Seed.isLegalBelowFullGrade_markedLayer (isLegal_P α) rfl (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (by
      change ∀ z : Fin 5, cellGrade z = 2 → z = 3 ∨ z = 4
      decide)
    (by
      change ∀ y : Fin 5, y = 3 ∨ y = 4 → cellGrade y = 1 → y = 4
      decide)
    (StageType.hasFullRaise_of_dead_top (hasDeadLowCells_P α) (hasTopFullCells_P α) rfl)

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryMarkedApex
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoverySeparateMarker
-- import VaughtConjecture.Continuation.StableRecoveryDoubledGate

/-!
# The marked completion with the apex, and stable recovery

Roadmap, Layer 3, 3.3 (the (R4) cap) and Layer 4 (stable recovery schemes); the admitted layer of
marked-cap data of `VaughtConjecture.Continuation.StableRecoverySeparateMarker`.

Let `I` be a seed on three points whose two coatom types are equal to a legal stage type `T` on two
points, with marked-cap data `c` satisfying the hypotheses of
`Seed.isLegalBelowFullGrade_markedLayer` (bundled as `Seed.MarkedHyp`), and with the cells of
grade `2` of `T` labelled `⊤` (`StageType.HasTopFullCells`).

* `Seed.markedCompletion`: the admitted layer is a completion below the full grade
  (`CompletionBelowFullGrade`), with a lawful labelling extending the glued one: the labels of `T`
  through the cell map on the doubled lower layer (admitted: its donor copy is `⊤` at the cells of
  grade `2`), extended through the admitted field layer.
* `Seed.markedApex`: at a block stage `λ_{ξ+1}`, its completion (truncation and apex): a legal
  coface of `T` with face `T` along both coatoms.
* `Seed.isCorrect_of_isLawful_markedLayer` (**the reading back**): every lawful labelling `q` of
  the admitted layer that labels the private copy of the cap `⊤` and whose private copy is in the
  bottom class (the bottom cells dead) is correct on the doubled lower layer: availability from the
  private cap reaches a cell of full scope labelled `⊤`, its row is an admitted entry in the bottom
  class, and locality there makes `q` a transformation of that entry, so correctness passes to `q`
  (`CapRequests.IsCorrect.map`).
* `Seed.isStableRecoveryScheme_markedApex`: **stable recovery** for `T`, `f = Fin.castSuccEmb`, the
  self-donor `D = T` and every `γ` below the replaced marker label: every stage type on the scheme
  of the marked coface with face `T` along the first coatom has face along the second coatom equal
  to `T` at the cells of grade `1` (symmetry of the doubled lower layer) and above `γ` at the cells
  of grade `2` (the reading back of the requests from below).
* Instances: the coupled-gate type with the separate marker
  (`CoupledGatedExtensionCounterexample.isStableRecoveryScheme_markedApex_capSepCP`) and the private
  type `P` with the marker at the cap
  (`GatedExtensionCounterexample.isStableRecoveryScheme_markedApex_capP`), at every `γ`.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}

/-- A labelling lawful below a pair lying above every cell is lawful. -/
theorem isLawful_of_isLawfulBelow_of_forall {X : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow X fun d ↦ w d) (hall : ∀ d, d ∈ D.below X) : R.IsLawful w := by
  obtain ⟨ho, hl, ha⟩ := isLawfulBelow_iff_forall.mp hw
  exact ⟨fun d ↦ ho d (hall d), fun s ↦ hl s (hall s), fun s t hst hg ↦ ha s t (hall t) hst hg⟩

end CellScheme.Rows

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {hLR : I.left = I.right} {c : I.left.MarkedCap}

variable (I c) in
/-- **The hypotheses of the marked completion**: those of `Seed.isLegalBelowFullGrade_markedLayer`
and the cells of grade `2` of `T` labelled `⊤`. -/
structure MarkedHyp : Prop where
  /-- `T` is legal. -/
  legal : I.left.IsLegal
  /-- The cap has grade `2`. -/
  cap_grade : I.left.toCellScheme.grade c.cap = 2
  /-- The cells read as `⊥` are dead of grade `1`. -/
  zero : ∀ z ∈ c.zeroCells, I.left.toCellScheme.grade z = 1 ∧
    I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥
  /-- The cells read exactly have grade `1`. -/
  exact : ∀ f ∈ c.exactCells, I.left.toCellScheme.grade f = 1
  /-- Every cell of grade `2` is read from below. -/
  full : ∀ z, I.left.toCellScheme.grade z = 2 → z ∈ c.readCells
  /-- The marker is the only cell of grade `1` read from below. -/
  low : ∀ y ∈ c.readCells, I.left.toCellScheme.grade y = 1 → y = c.marker
  /-- The raise at the cap. -/
  raise : I.left.HasFullRaise c.cap
  /-- The cells of grade `2` are labelled `⊤`. -/
  top : I.left.HasTopFullCells

/-! ### The old cells of the admitted layer -/

/-- Every cell of the doubled lower layer has grade at most `2`. -/
theorem grade_doubledLower_le_two (d : Fin (I.doubledLower hLR).card) :
    (I.doubledLower hLR).toCellScheme.grade d ≤ 2 := by
  induction d using Fin.addCases with
  | left a =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact Nat.lt_succ_iff.mp (I.grade_lt a)
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega

/-- Every cell of the admitted layer lies below `(univ, 2)`. -/
theorem mem_below_markedLayer (d : Fin (I.markedLayer hLR c).card) :
    d ∈ (I.markedLayer hLR c).toCellScheme.below ((univ : Finset (Fin 3)), 2) := by
  refine ⟨subset_univ _, ?_⟩
  induction d using Fin.addCases with
  | left e =>
    refine (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_le ?_
    induction e using Fin.addCases with
    | left a =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd]
      exact Nat.lt_succ_iff.mp (I.grade_lt a)
    | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  | right i => exact (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

theorem gradedIndex_markedOld (d : Fin I.amalgam.card) :
    (I.markedLayer hLR c).toCellScheme.gradedIndex (Fin.castAdd _ (Fin.castAdd _ d)) =
      I.amalgam.toCellScheme.gradedIndex d :=
  (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
    (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _)

/-- A cell of the admitted layer of scope other than the ground set is old. -/
theorem exists_markedOld_eq {d : Fin (I.markedLayer hLR c).card}
    (hd : (I.markedLayer hLR c).toCellScheme.scope d ≠ univ) :
    ∃ a, Fin.castAdd _ (Fin.castAdd _ a) = d := by
  induction d using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hd
  | left d =>
    induction d using Fin.addCases with
    | right i =>
      exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hd
    | left a => exact ⟨a, rfl⟩

/-! ### The labelling -/

/-- The labels of `T` through the cell map of the doubled lower layer are admitted. -/
theorem admOf_pullback (hc : I.MarkedHyp c) :
    I.admOf hLR c (I.left.label ∘ I.lowerCell hLR) :=
  (isCorrect_requestsOf hc.legal hc.zero hc.exact hc.low
    ((I.isDoubling_doubledLower hLR).isLawful_comp I.left.isLawful) fun y hy ↦ by
      change _ ≤ I.left.label (I.lowerCell hLR (I.rightCell hLR y))
      rw [lowerCell_right, hc.top y hy]
      exact le_top).admits

/-- **A lawful labelling of the admitted layer** extending the labels of `T` through the cell map
of the doubled lower layer. -/
theorem exists_isLawful_markedLayer (hc : I.MarkedHyp c) :
    ∃ q : Fin (I.markedLayer hLR c).card → Label.{u}, (I.markedLayer hLR c).rows.IsLawful q ∧
      ∀ d, q (Fin.castAdd _ d) = I.left.label (I.lowerCell hLR d) := by
  have hw := (I.isDoubling_doubledLower hLR).isLawful_comp I.left.isLawful
  have hb : orbitCode 2 ((I.doubledLower hLR).toCellScheme.splice 2 (fun _ ↦ ⊥)
      (I.left.label ∘ I.lowerCell hLR)) ∈
        (I.doubledLower hLR).admittedCatalogue 2 (I.admOf hLR c) :=
    Scheme.mem_admittedCatalogue.mpr ⟨Scheme.orbitCode_splice_bot_mem_catalogue
      (hw.isLawfulBelow _), admOf_orbitCode (admOf_pullback hc)⟩
  obtain ⟨r, hr, hrp⟩ := Scheme.exists_isLawfulBelow_fieldLayerOn
    (hS := I.not_univ_two_le_doubledLower hLR) Scheme.admittedCatalogue_subset hb
  refine ⟨fun d ↦ r ⟨d, mem_below_markedLayer d⟩,
    CellScheme.Rows.isLawful_of_isLawfulBelow_of_forall (X := ((univ : Finset (Fin 3)), 2))
      hr mem_below_markedLayer, fun d ↦ ?_⟩
  exact hrp d (grade_doubledLower_le_two d)

variable (I hLR c) in
/-- **The marked completion below the full grade**: the admitted layer, with a lawful labelling
extending the glued one. -/
noncomputable def markedCompletion (hc : I.MarkedHyp c) : CompletionBelowFullGrade I where
  scheme := I.markedLayer hLR c
  embed := (Fin.castAddOrderEmb _).trans (Fin.castAddOrderEmb _)
  isLowerEmbedding := (Scheme.isLowerEmbedding_castAdd (S := I.doubledLower hLR) 2 _
      (fun i ↦ (I.doubledLower hLR).fieldRowOn 2 _ (Scheme.entryOn _ i))
      (I.not_univ_two_le_doubledLower hLR)).comp
    (Scheme.isLowerEmbedding_castAdd (S := I.amalgam.toScheme) 1 (I.nFull 1) (I.lowerRow hLR)
      (I.not_univ_le 1))
  scope_embed d := congrArg Prod.fst (gradedIndex_markedOld d)
  comap_rows := by
    have hle2 := Scheme.isLowerEmbedding_castAdd (S := I.doubledLower hLR) 2 _
      (fun i ↦ (I.doubledLower hLR).fieldRowOn 2
        ((I.doubledLower hLR).admittedCatalogue 2 (I.admOf hLR c)) (Scheme.entryOn _ i))
      (I.not_univ_two_le_doubledLower hLR)
    have hle1 := Scheme.isLowerEmbedding_castAdd (S := I.amalgam.toScheme) 1 (I.nFull 1)
      (I.lowerRow hLR) (I.not_univ_le 1)
    have e1 : (I.markedLayer hLR c).rows.comap hle2 = (I.doubledLower hLR).rows :=
      Scheme.comap_rows_castAdd (S := I.doubledLower hLR) (k := 2)
        (M := ((I.doubledLower hLR).admittedCatalogue 2 (I.admOf hLR c)).card)
        (r := fun i ↦ (I.doubledLower hLR).fieldRowOn 2
          ((I.doubledLower hLR).admittedCatalogue 2 (I.admOf hLR c)) (Scheme.entryOn _ i))
        (h := I.not_univ_two_le_doubledLower hLR)
    have e2 : (I.doubledLower hLR).rows.comap hle1 = I.amalgam.rows :=
      Scheme.comap_rows_castAdd (S := I.amalgam.toScheme) (k := 1) (M := I.nFull 1)
        (r := I.lowerRow hLR) (h := I.not_univ_le 1)
    change ((I.markedLayer hLR c).rows.comap hle2).comap hle1 = _
    rw [e1, e2]
  mem_range_embed z hz := by
    obtain ⟨a, rfl⟩ := exists_markedOld_eq hz
    exact ⟨a, rfl⟩
  faces_eq := rfl
  isLegalBelowFullGrade := isLegalBelowFullGrade_markedLayer hc.legal hc.cap_grade hc.zero
    hc.exact hc.full hc.low hc.raise
  label := Classical.choose (exists_isLawful_markedLayer (hLR := hLR) hc)
  isLawful := (Classical.choose_spec (exists_isLawful_markedLayer (hLR := hLR) hc)).1
  label_embed d := by
    change Classical.choose (exists_isLawful_markedLayer (hLR := hLR) hc)
      (Fin.castAdd _ (Fin.castAdd _ d)) = _
    rw [(Classical.choose_spec (exists_isLawful_markedLayer (hLR := hLR) hc)).2, lowerCell,
      Fin.append_left, I.label_amalgam hLR]

/-! ### Reading back -/

/-- **Reading back the requests**: a lawful labelling of the admitted layer labelling the private
copy of the cap `⊤`, whose private copy is in the bottom class with dead bottom cells, is correct on
the doubled lower layer. -/
theorem isCorrect_of_isLawful_markedLayer (hb : I.left.toCellScheme.grade c.cap = 2)
    (hdead : ∀ z ∈ c.botCells, I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    {q : Fin (I.markedLayer hLR c).card → Label.{u}} (hq : (I.markedLayer hLR c).rows.IsLawful q)
    (htop : q (Fin.castAdd _ (I.leftCell hLR c.cap)) = ⊤)
    (hcl : c.InClass fun z ↦ q (Fin.castAdd _ (I.leftCell hLR z))) :
    (I.requestsOf hLR c).IsCorrect fun d ↦ q (Fin.castAdd _ d) := by
  obtain ⟨i₀, -⟩ := Scheme.exists_entryOn_eq
    (Scheme.bot_mem_admittedCatalogue (k := 2) (S := I.doubledLower hLR) (A := I.admOf hLR c)
      (CapRequests.admits_bot _ _ _))
  obtain ⟨u, hu, hle⟩ := hq.availability (Fin.castAdd _ (I.leftCell hLR c.cap)) (Fin.natAdd _ i₀)
    (by rw [Scheme.appendFullCellsScheme_scope_natAdd]; exact subset_univ _)
    ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      (((grade_leftCell c.cap).trans hb).trans
        (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i₀).symm))
  obtain ⟨i, rfl⟩ :=
    Scheme.exists_natAdd_eq_fieldLayerOn (hS := I.not_univ_two_le_doubledLower hLR)
    (hu.trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀))
  have hqu : q (Fin.natAdd _ i) = ⊤ := top_le_iff.mp (htop ▸ hle)
  obtain ⟨g, σ, hw, hgs⟩ := hq.locality (Fin.natAdd _ i)
  have heC := Scheme.mem_admittedCatalogue.mp (Scheme.entryOn_mem (C :=
    (I.doubledLower hLR).admittedCatalogue 2 (I.admOf hLR c)) i)
  have he := (Scheme.mem_catalogue.mp heC.1).1
  have hcm (d : Fin (I.doubledLower hLR).card) : Fin.castAdd _ d ∈
      (I.markedLayer hLR c).toCellScheme.below
        ((I.markedLayer hLR c).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact mem_below_markedLayer _
  have hstate (d : Fin (I.doubledLower hLR).card) : q (Fin.castAdd _ d) =
      min (σ (Scheme.entryOn _ i d)) (g ((I.doubledLower hLR).toCellScheme.grade d)) := by
    have h : min (q (Fin.castAdd _ d)) (q (Fin.natAdd _ i)) =
        min (σ ((I.markedLayer hLR c).rows.row (Fin.natAdd _ i) ⟨_, hcm d⟩))
          (g ((I.markedLayer hLR c).toCellScheme.grade (Fin.castAdd _ d))) := hgs ⟨_, hcm d⟩
    rw [hqu, min_top_right] at h
    rw [h, Scheme.fieldLayerOn_row_castAdd (hS := I.not_univ_two_le_doubledLower hLR) i d (hcm d),
      Scheme.appendFullCellsScheme_grade_castAdd]
  have hcle : c.InClass (I.privS hLR (Scheme.entryOn _ i)) := fun z ↦ by
    by_cases hz : z ∈ c.botCells
    · exact ⟨fun _ ↦ hz, fun _ ↦ I.eq_bot_privS_of_row_self hLR (hdead z hz) he⟩
    · refine ⟨fun h ↦ absurd ((hcl z).mp ?_) hz, fun h ↦ absurd h hz⟩
      change q (Fin.castAdd _ (I.leftCell hLR z)) = ⊥
      rw [hstate]
      change min (σ (I.privS hLR (Scheme.entryOn _ i) z)) _ = ⊥
      rw [h, hw.map_bot, min_bot_left]
  have hcorr := heC.2 (inBottomClass_iff.mpr hcle)
  have hgr : (I.requestsOf hLR c).IsGraded (I.doubledLower hLR).toCellScheme.grade := by
    have hcap : (I.doubledLower hLR).toCellScheme.grade (I.requestsOf hLR c).cap = 2 :=
      (grade_leftCell c.cap).trans hb
    have h2 (d : Fin (I.doubledLower hLR).card) :
        (I.doubledLower hLR).toCellScheme.grade d ≤
          (I.doubledLower hLR).toCellScheme.grade (I.requestsOf hLR c).cap := by
      rw [hcap]
      exact grade_doubledLower_le_two d
    exact ⟨hcap.ge, fun _ _ ↦ by change 1 ≤ 2; omega, fun z _ ↦ h2 z, fun f _ ↦ h2 f,
      fun y _ ↦ h2 y, fun f _ ↦ h2 _, h2 _⟩
  have e : (fun d ↦ q (Fin.castAdd _ d)) = fun d ↦
      min (σ (Scheme.entryOn _ i d)) (g ((I.doubledLower hLR).toCellScheme.grade d)) :=
    funext hstate
  rw [e]
  exact hcorr.map hgr hw

end Seed

/-! ### The marked coface at a block stage -/

namespace Seed

variable {ξ : Ordinal.{u}} {J : Seed.{u} (blockStage (ξ + 1)) 1} {hJ : J.left = J.right}
  {c : J.left.MarkedCap}

variable (J hJ c) in
/-- **The marked coface**: the completion (truncation and apex) of the marked completion at the
block stage `λ_{ξ+1}`. -/
noncomputable def markedApex (hc : J.MarkedHyp c) : StageType.{u} (blockStage (ξ + 1)) (1 + 2) :=
  (J.markedCompletion hJ c hc).completion (isSuccPrelimit_blockStage (ξ + 1))

theorem gradedIndex_markedApex_last (hc : J.MarkedHyp c) :
    (J.markedApex hJ c hc).toCellScheme.gradedIndex (Fin.last _) =
      ((univ : Finset (Fin 3)), 3) :=
  Scheme.appendFullCellScheme_gradedIndex_last _ _

theorem gradedIndex_markedApex_castSucc (hc : J.MarkedHyp c)
    (z : Fin (J.markedCompletion hJ c hc).scheme.card) :
    (J.markedApex hJ c hc).toCellScheme.gradedIndex z.castSucc =
      (J.markedCompletion hJ c hc).scheme.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ _

/-- The cells of the marked coface visible through a coatom are old cells. -/
private theorem mem_range_old_markedApex (hc : J.MarkedHyp c) {f : Fin 2 ↪ Fin 3}
    (hf : univ.map f ≠ univ) (z : Fin (J.markedApex hJ c hc).card)
    (hz : ((J.markedApex hJ c hc).toCellScheme.scope z : Set (Fin 3)) ⊆ Set.range f) :
    z ∈ Set.range fun d ↦ ((J.markedCompletion hJ c hc).embed d).castSucc := by
  have huniv {C : Finset (Fin 3)} (hC : C = univ) (hCf : (C : Set (Fin 3)) ⊆ Set.range f) :
      False := by
    subst hC
    refine hf (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, hy⟩ := hCf (mem_coe.mpr (mem_univ x))
    exact mem_map.mpr ⟨y, mem_univ _, hy⟩
  induction z using Fin.lastCases with
  | last =>
    exact (huniv (congrArg Prod.fst (gradedIndex_markedApex_last hc)) hz).elim
  | cast z =>
    have hs : (J.markedApex hJ c hc).toCellScheme.scope z.castSucc =
        (J.markedCompletion hJ c hc).scheme.toCellScheme.scope z :=
      congrArg Prod.fst (gradedIndex_markedApex_castSucc hc z)
    obtain ⟨a, rfl⟩ :=
      (J.markedCompletion hJ c hc).mem_range_embed z fun he ↦ huniv (hs.trans he) hz
    exact ⟨a, rfl⟩

/-- The enumeration of the cells visible through a coatom, through the old cells. -/
private theorem cellMap_markedApex_eq (hc : J.MarkedHyp c) {f : Fin 2 ↪ Fin 3}
    (hf : univ.map f ≠ univ) {k : Fin ((J.markedApex hJ c hc).toScheme.comap f).card}
    {i : Fin (J.amalgam.toScheme.comap f).card} (hik : (i : ℕ) = k) :
    (J.markedApex hJ c hc).toScheme.cellMap f k =
      ((J.markedCompletion hJ c hc).embed (J.amalgam.toScheme.cellMap f i)).castSucc := by
  refine Scheme.cellMap_eq_of_strictMono_of_mem_range (S := J.amalgam.toScheme)
    (T := (J.markedApex hJ c hc).toScheme)
    (φ := fun d ↦ ((J.markedCompletion hJ c hc).embed d).castSucc) f ?_ ?_
    (mem_range_old_markedApex hc hf) hik
  · exact Fin.strictMono_castSucc.comp (J.markedCompletion hJ c hc).embed.strictMono
  · intro d
    exact (congrArg Prod.fst (gradedIndex_markedApex_castSucc hc _)).trans
      ((J.markedCompletion hJ c hc).scope_embed d)

/-- **The copies along the first coatom.** -/
theorem cellMap_markedApex_left (hc : J.MarkedHyp c)
    {k : Fin ((J.markedApex hJ c hc).toScheme.comap Fin.castSuccEmb).card} {z : Fin J.left.card}
    (hkz : (k : ℕ) = z) :
    (J.markedApex hJ c hc).toScheme.cellMap Fin.castSuccEmb k =
      (Fin.castAdd _ (J.leftCell hJ z)).castSucc :=
  cellMap_markedApex_eq hc Coatom.univ_map_left_ne (i := Fin.cast
    (congrArg Scheme.card (StageType.comap_toScheme_of_restrictFace J.restrictFace_left)).symm z)
    hkz.symm

/-- **The copies along the second coatom.** -/
theorem cellMap_markedApex_right (hc : J.MarkedHyp c)
    {k : Fin ((J.markedApex hJ c hc).toScheme.comap (extendByLast Fin.castSuccEmb)).card}
    {z : Fin J.left.card} (hkz : (k : ℕ) = z) :
    (J.markedApex hJ c hc).toScheme.cellMap (extendByLast Fin.castSuccEmb) k =
      (Fin.castAdd _ (J.rightCell hJ z)).castSucc :=
  cellMap_markedApex_eq hc Coatom.univ_map_right_ne (i := Fin.cast
    (congrArg Scheme.card
      (StageType.comap_toScheme_of_restrictFace (J.restrictFace_right_left hJ))).symm z)
    hkz.symm

/-- **Stable recovery at the marked coface.**  For a seed whose two coatom types equal a legal stage
type `T` at `λ_{ξ+1}` on two points, marked-cap data with the cap of grade `2`, the cells read as
`⊥` dead of grade `1`, the cells read exactly of grade `1`, every cell of grade `2` read from
below, the marker the only cell of grade `1` read from below, the raise at the cap, the cells of
grade `2` labelled `⊤`, the labels of `T` in the bottom class with dead bottom cells, and `γ` below
the replaced marker label, the marked coface is a stable recovery scheme for `T`,
`Fin.castSuccEmb`, the self-donor `T`, and `γ`. -/
theorem isStableRecoveryScheme_markedApex (hc : J.MarkedHyp c)
    (hcl : c.InClass J.left.label)
    (hdead : ∀ z ∈ c.botCells, J.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    {γ : Ordinal.{u}} (hγ : (γ : Label.{u}) < visibilityReplace 2 c.R (J.left.label c.marker)) :
    J.left.IsStableRecoveryScheme Fin.castSuccEmb J.left γ (J.markedApex hJ c hc).toScheme := by
  have hα := isSuccPrelimit_blockStage (ξ + 1)
  have hfL : restrictFace Fin.castSuccEmb (J.markedApex hJ c hc) = some J.left :=
    (J.markedCompletion hJ c hc).restrictFace_left_completion hα
  have hfR : restrictFace (extendByLast Fin.castSuccEmb) (J.markedApex hJ c hc) = some J.left :=
    ((J.markedCompletion hJ c hc).restrictFace_right_completion hα).trans (by rw [hJ])
  refine ⟨⟨(J.markedApex hJ c hc).reduce (isSuccPrelimit_blockStage ξ),
    reduce_mem_cofaces _ ⟨(J.markedCompletion hJ c hc).isLegal_completion hα, hfL⟩, rfl⟩,
    fun Q' hQ' hQ'f ↦ ?_⟩
  obtain ⟨Qs, Ql, Qwf, Qc, Qlaw, Qat⟩ := Q'
  change Qs = _ at hQ'
  subst hQ'
  have hmem : univ.map (extendByLast Fin.castSuccEmb) ∈
      (J.markedApex hJ c hc).toCellScheme.faces := ((restrictFace_eq_some_iff _ _).mp hfR).1
  refine ⟨StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem,
    restrictFace_of_mem (t := ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩) _ hmem,
    (comap_toScheme_of_restrictFace hfR : (J.markedApex hJ c hc).toScheme.comap _ = _),
    fun i j hij ↦ ?_⟩
  -- the labels on the admitted layer are lawful
  have hq : (J.markedLayer hJ c).rows.IsLawful fun e ↦ Ql e.castSucc := by
    have hlow := Scheme.isLowerEmbedding_castSucc (S := J.markedLayer hJ c) 3
      (apexRow (t := (J.markedCompletion hJ c hc).truncate hα)
        (J.markedCompletion hJ c hc).isLegalBelowFullGrade)
      (J.markedCompletion hJ c hc).isLegalBelowFullGrade.not_le
    have hcr : CellScheme.Rows.comap (J.markedApex hJ c hc).rows hlow = (J.markedLayer hJ c).rows :=
      Scheme.comap_rows_castSucc (h := (J.markedCompletion hJ c hc).isLegalBelowFullGrade.not_le)
    have h := Qlaw.comap hlow
    rw [hcr] at h
    exact h
  have hq0 : (J.doubledLower hJ).rows.IsLawful fun d ↦ Ql (Fin.castAdd _ d).castSucc := by
    have hle2 := Scheme.isLowerEmbedding_castAdd (S := J.doubledLower hJ) 2 _
      (fun i ↦ (J.doubledLower hJ).fieldRowOn 2
        ((J.doubledLower hJ).admittedCatalogue 2 (J.admOf hJ c)) (Scheme.entryOn _ i))
      (J.not_univ_two_le_doubledLower hJ)
    have e1 : (J.markedLayer hJ c).rows.comap hle2 = (J.doubledLower hJ).rows :=
      Scheme.comap_rows_castAdd (S := J.doubledLower hJ) (k := 2)
        (M := ((J.doubledLower hJ).admittedCatalogue 2 (J.admOf hJ c)).card)
        (r := fun i ↦ (J.doubledLower hJ).fieldRowOn 2
          ((J.doubledLower hJ).admittedCatalogue 2 (J.admOf hJ c)) (Scheme.entryOn _ i))
        (h := J.not_univ_two_le_doubledLower hJ)
    have h := hq.comap hle2
    rw [e1] at h
    exact h
  -- the private copies are labelled as in `T`
  have hpriv (z : Fin J.left.card) : Ql (Fin.castAdd _ (J.leftCell hJ z)).castSucc =
      J.left.label z := by
    obtain ⟨k, hkz, hlab, -⟩ := exists_cellMap_of_restrictFace_eq hQ'f z
    rw [← hlab]
    change _ = Ql ((J.markedApex hJ c hc).toScheme.cellMap Fin.castSuccEmb k)
    rw [cellMap_markedApex_left hc hkz]
  -- the donor face reads the donor copies
  have hlab : (StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem).label i =
      Ql (Fin.castAdd _ (J.rightCell hJ j)).castSucc := by
    change Ql ((J.markedApex hJ c hc).toScheme.cellMap (extendByLast Fin.castSuccEmb) i) = _
    rw [cellMap_markedApex_right hc hij]
  rw [hlab]
  rcases grade_one_or_two' j with h1 | h2
  · have heq : Ql (Fin.castAdd _ (J.rightCell hJ j)).castSucc = J.left.label j :=
      (eq_of_grade_one hc.legal hq0 h1).trans (hpriv j)
    rw [heq]
    refine ⟨fun _ ↦ rfl, fun htop ↦ ?_⟩
    rw [htop]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  · refine ⟨fun hne ↦ absurd (hc.top j h2) hne, fun _ ↦ ?_⟩
    have hcorr := isCorrect_of_isLawful_markedLayer hc.cap_grade hdead hq
      ((hpriv c.cap).trans (hc.top _ hc.cap_grade))
      fun z ↦ (iff_of_eq (congrArg (· = ⊥) (hpriv z))).trans (hcl z)
    have hle := le_of_isCorrect_requestsOf hcorr (hc.full j h2)
    unfold MarkedCap.value at hle
    change min (visibilityReplace 2 c.R (Ql (Fin.castAdd _ (J.leftCell hJ c.marker)).castSucc))
      (Ql (Fin.castAdd _ (J.leftCell hJ c.cap)).castSucc) ≤
        Ql (Fin.castAdd _ (J.rightCell hJ j)).castSucc at hle
    rw [hpriv, hpriv, hc.top _ hc.cap_grade, min_top_right] at hle
    exact hγ.trans_le hle

end Seed

/-! ### Instances -/

private theorem one_lt_blockStage (ξ : Ordinal.{u}) : 1 < blockStage ξ :=
  Ordinal.one_lt_omega0.trans_le (omega0_le_blockStage ξ)

private theorem coe_lt_top' (γ : Ordinal.{u}) : (γ : Label.{u}) < ⊤ :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

namespace CoupledGatedExtensionCounterexample

variable (ξ : Ordinal.{u})

/-- The separate marker at the coupled-gate type satisfies the hypotheses of the marked
completion. -/
theorem markedHyp_capSepCP (R : ℕ) (hR : R < 2) :
    (seedCP (blockStage (ξ + 1)) (one_lt_blockStage _)).MarkedHyp
      (capSepCP (blockStage (ξ + 1)) (one_lt_blockStage _) R hR) where
  legal := isLegal_P _ (one_lt_blockStage _)
  cap_grade := rfl
  zero := by rintro z rfl; exact ⟨rfl, rfl⟩
  exact := by rintro z rfl; rfl
  full := by
    change ∀ z : Fin 5, cellGrade z = 2 → z = 3 ∨ z = 4
    decide
  low := by
    change ∀ y : Fin 5, y = 3 ∨ y = 4 → cellGrade y = 1 → y = 3
    decide
  raise := StageType.hasFullRaise_of_unique (by
    change ∀ z : Fin 5, cellGrade z = 2 → z = 4
    decide)
  top := by
    change ∀ z : Fin 5, cellGrade z = 2 → lab 1 ⊤ ⊤ z = ⊤
    intro z hz
    fin_cases z
    all_goals first | rfl | exact absurd hz (by decide)

/-- **Stable recovery at the coupled-gate type with the separate marker**, at every `γ`. -/
theorem isStableRecoveryScheme_markedApex_capSepCP (R : ℕ) (hR : R < 2) (γ : Ordinal.{u}) :
    (seedCP (blockStage (ξ + 1)) (one_lt_blockStage _)).left.IsStableRecoveryScheme
      Fin.castSuccEmb (seedCP (blockStage (ξ + 1)) (one_lt_blockStage _)).left γ
      (Seed.markedApex (seedCP (blockStage (ξ + 1)) (one_lt_blockStage _)) rfl
        (capSepCP (blockStage (ξ + 1)) (one_lt_blockStage _) R hR)
        (markedHyp_capSepCP ξ R hR)).toScheme :=
  Seed.isStableRecoveryScheme_markedApex _
    (by
      change ∀ z : Fin 5, lab 1 ⊤ ⊤ z = ⊥ ↔ z = 0 ∨ z = 1
      intro z
      fin_cases z <;> simp [lab])
    (by rintro z (rfl | rfl) <;> rfl)
    (by
      change (γ : Label.{u}) < visibilityReplace 2 R ⊤
      rw [visibilityReplace_top]
      exact coe_lt_top' γ)

end CoupledGatedExtensionCounterexample

namespace GatedExtensionCounterexample

variable (ξ : Ordinal.{u})

/-- The marker at the cap at `P` satisfies the hypotheses of the marked completion. -/
theorem markedHyp_capP (R : ℕ) (hR : R < 2) :
    (seedP (blockStage (ξ + 1))).MarkedHyp (capP (blockStage (ξ + 1)) R hR) where
  legal := isLegal_P _
  cap_grade := rfl
  zero := fun _ h ↦ h.elim
  exact := fun _ h ↦ h.elim
  full := by
    change ∀ z : Fin 5, cellGrade z = 2 → z = 3 ∨ z = 4
    decide
  low := by
    change ∀ y : Fin 5, y = 3 ∨ y = 4 → cellGrade y = 1 → y = 4
    decide
  raise := StageType.hasFullRaise_of_dead_top (hasDeadLowCells_P _) (hasTopFullCells_P _) rfl
  top := hasTopFullCells_P _

/-- **Stable recovery at `P` with the marker at the cap**, at every `γ`. -/
theorem isStableRecoveryScheme_markedApex_capP (R : ℕ) (hR : R < 2) (γ : Ordinal.{u}) :
    (seedP (blockStage (ξ + 1))).left.IsStableRecoveryScheme Fin.castSuccEmb
      (seedP (blockStage (ξ + 1))).left γ
      (Seed.markedApex (seedP (blockStage (ξ + 1))) rfl (capP (blockStage (ξ + 1)) R hR)
        (markedHyp_capP ξ R hR)).toScheme :=
  Seed.isStableRecoveryScheme_markedApex _
    (by
      change ∀ z : Fin 5, labelling ⊤ ⊤ z = ⊥ ↔ z = 0 ∨ z = 1 ∨ z = 2
      intro z
      fin_cases z <;> simp [labelling])
    (by rintro z (rfl | rfl | rfl) <;> exact hasDeadLowCells_P _ _ rfl)
    (by
      change (γ : Label.{u}) < visibilityReplace 2 R ⊤
      rw [visibilityReplace_top]
      exact coe_lt_top' γ)

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDonorMarked
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryMarkedApex
-- import VaughtConjecture.Extension.SmallArityOne
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells

/-!
# Marked caps with a donor other than the input, at the arity one

Roadmap, Layer 3, 3.1, (R6) and 3.3 (the (R4) cap); the marked layers of
`VaughtConjecture.Continuation.StableRecoverySeparateMarker` with a donor `D` that need not be the
input `T`.

Let `I` be a seed on three points with coatom types `T` (along the first coatom) and `D` (along the
second), over the common face `{0}`.  The lower layer is the canonical field layer at grade `1` of
the amalgam (`Seed.lowerFieldLayer`), with its lifts at grade `1`
(`Seed.cappedLift_lowerFieldLayer`).

**Data** (`Seed.DonorCap`): a cap and a marker on `T`, an offset `R < 2`, references on `T` for the
cells of `D`, and a bottom class on `T`.  **The requests** (`Seed.requestsD`), on the lower layer:
the cap and the marker are the copies of the cap and marker of `T`; `Z` the copies of the cells of
`D` labelled `⊥`, `F` the copies of the cells of `D` labelled in a block (neither `⊥` nor `⊤`), read
through the copies of their references at the offset `1`, and `T` the copies of the cells of `D`
labelled `⊤`.  The admission (`Seed.admD`) is capped correctness in the bottom class of the copies
of the cells of `T`, and `Seed.donorLayer` the admitted field layer at grade `2`.

**The raise from `T` into `D`** (`StageType.HasFullRaiseFrom T D b ref`): every lawful labelling
`sT` of `T` has a lawful labelling of `D` that is `⊥` at the cells of `D` labelled `⊥`, at least
`sT b` at the cells labelled `⊤`, and reads every cell labelled in a block as its reference under
`sT` (capped at `sT b`).  It holds when no cell of `D` is labelled in a block
(`StageType.hasFullRaiseFrom_of_bot_top`: the labels of `D` capped at `sT b`).

## Results

* `Seed.isLegalBelowFullGrade_donorLayer`: for `T` and `D` legal, the cap of grade `2`, `D` with
  dead cells of grade `1` (`StageType.HasDeadLowCells`), no cell of `D` labelled in a block, and
  `HasFullRaiseFrom T D b ref`, **the admitted layer with a donor is legal below the full grade**.
  The marker is any cell of `T`.  The fills: from the coatom of `T`, the lift at grade `1`
  (`Seed.exists_gradeOne`) and on `D` the raise (prescription in the bottom class with its marker
  value above the cap) or the lift of `D` from its cells of grade `1`; from the coatom of `D`, the
  lift at grade `1` and on `T` the lift of `T` from its cells of grade `1`, capped at the cap at the
  cells of grade `2`; the pieces glued by `Seed.exists_assemble`.  The agreement at grade `1`
  between the copy on `D` and the lift at grade `1` is the deadness of the cells of grade `1` of
  `D` (the common face included).
* `Seed.isLegalBelowFullGrade_donorLayer_of_bot_top`: the raise is not needed as a hypothesis
  without block labels.
* Instance: `GatedExtensionCounterexample.isLegalBelowFullGrade_donorLayer_P` (`D = T = P`, over
  the canonical lower layer).
* `CoupledGatedExtensionCounterexample.not_botTop_P`: the coupled-gate type, as a donor, has a cell
  of grade `1` labelled `1`: it is neither dead nor labelled `⊥` or `⊤`, so both hypotheses on
  `D` fail there.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace CellScheme.Rows

variable {ι α : Type*} {D : CellScheme ι α} {R : D.Rows.{u}}

/-- A cell reading itself at `⊥` is `⊥` in every labelling lawful below a pair above it. -/
theorem IsLawfulBelow.eq_bot_of_row_self {X : Finset α × ℕ} {w : ι → Label.{u}}
    (hw : R.IsLawfulBelow X fun d ↦ w d) {z : ι} (hz : z ∈ D.below X)
    (hrow : R.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥) : w z = ⊥ := by
  obtain ⟨-, hl, -⟩ := isLawfulBelow_iff_forall.mp hw
  obtain ⟨g, σ, hwit, hd⟩ := hl z hz
  have h := hd ⟨z, CellScheme.mem_below_gradedIndex _ z⟩
  simp only [min_self] at h
  rw [h, hrow, hwit.map_bot, min_bot_left]

end CellScheme.Rows

namespace StageType

variable {α : Ordinal.{u}}

/-- **The capped lift of a legal type on two points from `(univ, 1)`**: a labelling lawful below
`(univ, 1)` agreeing capped at `h` with a lawful `q` extends to a lawful labelling agreeing with `q`
capped at `h` everywhere. -/
theorem exists_lift_from_one {T : StageType.{u} α 2} (hT : T.IsLegal)
    {p : T.toCellScheme.below ((univ : Finset (Fin 2)), 1) → Label.{u}}
    (hp : T.rows.IsLawfulBelow _ p) {q : Fin T.card → Label.{u}} (hq : T.rows.IsLawful q)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hag : ∀ d, min (q d.1) h = min (p d) h) :
    ∃ r : Fin T.card → Label.{u}, T.rows.IsLawful r ∧ (∀ d, r d.1 = p d) ∧
      ∀ z, min (r z) h = min (q z) h := by
  have hX : ((univ : Finset (Fin 2)), 1) ∈ T.toCellScheme.gradedFaces :=
    ⟨T.univ_mem_faces, one_pos, by simp⟩
  have hY : ((univ : Finset (Fin 2)), 2) ∈ T.toCellScheme.gradedFaces :=
    ⟨T.univ_mem_faces, two_pos, by simp⟩
  have hl := hT.isBountiful hX hY ⟨subset_univ _, by omega⟩
  have hmem (z : Fin T.card) : z ∈ T.toCellScheme.below ((univ : Finset (Fin 2)), 2) :=
    ⟨subset_univ _, T.grade_le z⟩
  obtain ⟨r', hr', hrq, hrp⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists _).mp hl h hh
    p (fun d ↦ q d.1) hp (hq.isLawfulBelow _) hag
  refine ⟨fun z ↦ r' ⟨z, hmem z⟩, CellScheme.Rows.isLawful_of_isLawfulBelow_of_forall
    (X := ((univ : Finset (Fin 2)), 2)) (by convert hr' using 1) hmem, fun d ↦ hrp d,
    fun z ↦ hrq ⟨z, hmem z⟩⟩

variable (T D : StageType.{u} α 2) in
/-- **The raise from `T` into `D` at a cap `b`**, for references `ref` of the cells of `D` on `T`:
every lawful `sT` on `T` has a lawful `sD` on `D` that is `⊥` at the cells labelled `⊥`, at least
`sT b` at the cells labelled `⊤`, and reads each cell labelled in a block as its reference at the
offset `1` under the cap `sT b`. -/
def HasFullRaiseFrom (b : Fin T.card) (ref : Fin D.card → Fin T.card) : Prop :=
  ∀ sT : Fin T.card → Label.{u}, T.rows.IsLawful sT → ∃ sD : Fin D.card → Label.{u},
    D.rows.IsLawful sD ∧ (∀ z, D.label z = ⊥ → sD z = ⊥) ∧
      (∀ y, D.label y = ⊤ → sT b ≤ sD y) ∧
        ∀ f, D.label f ≠ ⊥ → D.label f ≠ ⊤ →
          min (sD f) (sT b) = min (visibilityReplace 2 1 (sT (ref f))) (sT b)

/-- **The raise when `D` has no cell labelled in a block**: the labels of `D` capped at `sT b`. -/
theorem hasFullRaiseFrom_of_bot_top {T D : StageType.{u} α 2} {b : Fin T.card}
    (hb : T.toCellScheme.grade b = 2) (hbt : ∀ z, D.label z = ⊥ ∨ D.label z = ⊤)
    (ref : Fin D.card → Fin T.card) : HasFullRaiseFrom T D b ref := by
  intro sT hsT
  have hvs : IsSelfVisible 2 (sT b) := hb ▸ hsT.orderly b
  refine ⟨fun z ↦ min (D.label z) (sT b),
    D.isLawful.min_const_of_isSelfVisible (K := 2) (fun d ↦ D.grade_le d) hvs,
    fun z hz ↦ by simp only [hz, min_bot_left], fun y hy ↦ by simp only [hy, min_top_left, le_refl],
    fun f h1 h2 ↦ ((hbt f).elim h1 h2).elim⟩

end StageType

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1}

/-! ### The coatoms of `Fin 3` -/

private theorem coatom_cases' {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x = Fin.last 2 ∧ y = Fin.castSucc (Fin.last 1)) ∨
      (x = Fin.castSucc (Fin.last 1) ∧ y = Fin.last 2) := by
  revert x y
  decide

private theorem erase_inter_erase' {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    univ.erase x ∩ univ.erase y = {0} := by
  revert x y
  decide

private theorem scope_subset_or' {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    (d : Fin I.amalgam.card) :
    I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∨
      I.amalgam.toCellScheme.scope d ⊆ univ.erase y := by
  have h := I.subset_or_subset _ (I.amalgam.isWellFormed.isWellFormed.scope_mem d)
    (I.scope_ne_univ d)
  rcases coatom_cases' hxy hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, h.symm]

private theorem not_univ_le_erase (x : Fin 3) (j g : ℕ) :
    ¬ ((univ : Finset (Fin 3)), j) ≤ (univ.erase x, g) :=
  fun h ↦ Finset.notMem_erase x univ (h.1 (mem_univ x))

/-- Every cell of the lower layer lies below `(univ.erase x, 2)`, `(univ, 1)` or
`(univ.erase y, 2)`. -/
theorem mem_below_three {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    (e : Fin I.lowerFieldLayer.card) :
    e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
      e ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) ∨
        e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase y, 2) := by
  induction e using Fin.addCases with
  | right i =>
    exact .inr (.inl (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i).le)
  | left d =>
    have hsc : I.lowerFieldLayer.toCellScheme.scope (Fin.castAdd _ d) =
        I.amalgam.toCellScheme.scope d :=
      Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d
    have hg := I.lowerFieldLayer_grade_le (Fin.castAdd _ d)
    rcases scope_subset_or' hxy hx hy d with hd | hd
    · exact .inl ⟨(hsc ▸ hd : I.lowerFieldLayer.toCellScheme.scope (Fin.castAdd _ d) ⊆ _), hg⟩
    · exact .inr (.inr ⟨(hsc ▸ hd :
        I.lowerFieldLayer.toCellScheme.scope (Fin.castAdd _ d) ⊆ _), hg⟩)

/-- A cell below the other coatom and on the boundary has grade at most `1`. -/
theorem grade_le_one_of_boundary {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    {e : Fin I.lowerFieldLayer.card}
    (he : e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase y, 2))
    (hb : e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
      e ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)) :
    I.lowerFieldLayer.toCellScheme.grade e ≤ 1 := by
  rcases hb with hb | hb
  · have hsub : I.lowerFieldLayer.toCellScheme.scope e ⊆ {0} :=
      (subset_inter hb.1 he.1).trans (erase_inter_erase' hxy hx hy).le
    exact (I.isWellFormed_lowerFieldLayer.isWellFormed.grade_le_card e).trans
      ((card_le_card hsub).trans (by simp))
  · exact hb.2

/-! ### Copies of the cells of a coatom type -/

/-- **Lawfulness through a coatom**: a labelling of the lower layer is lawful below
`(univ.erase y, k)` exactly when its copy on the coatom type along `f` is lawful below
`(univ, k)`. -/
theorem isLawfulBelow_coatom_iff {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) {y : Fin 3} (hy : univ.map f = univ.erase y) (k : ℕ)
    {v : Fin I.lowerFieldLayer.card → Label.{u}} :
    I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase y, k) (fun d ↦ v d) ↔
      E.rows.IsLawfulBelow ((univ : Finset (Fin 2)), k)
        (fun i ↦ v (Fin.castAdd _ (StageType.faceCell hE i))) := by
  have h1 := Scheme.isLawfulBelow_appendFullCells_iff (S := I.amalgam.toScheme) (k := 1)
    (M := (I.amalgam.toScheme.catalogue 1).card)
    (r := fun i ↦ I.amalgam.toScheme.fieldRow 1 (I.amalgam.toScheme.catalogueEntry 1 i))
    (h := I.not_univ_le 1) (not_univ_le_erase y 1 k) (v := v)
  have hpair : ((univ.erase y, k) : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map f) id ((univ : Finset (Fin 2)), k) := by
    simp only [Prod.map, id, hy]
  rw [h1, hpair]
  exact (Scheme.isLawfulBelow_faceCell_iff (StageType.comap_toScheme_of_restrictFace hE)
    (univ, k) (fun d ↦ v (Fin.castAdd _ d))).symm

/-- A copy of a cell of a coatom type lies below that coatom at grade `2`. -/
theorem faceCell_mem_below {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) {y : Fin 3} (hy : univ.map f = univ.erase y)
    (i : Fin E.card) :
    Fin.castAdd _ (StageType.faceCell hE i) ∈
      I.lowerFieldLayer.toCellScheme.below (univ.erase y, 2) := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨(StageType.scope_faceCell hE i).trans_subset
    ((map_subset_map.mpr (subset_univ _)).trans hy.subset),
    (StageType.grade_faceCell hE i).trans_le (E.grade_le i)⟩

/-- A cell below a coatom at grade `2` is a copy of a cell of the coatom type. -/
theorem exists_faceCell_of_mem_below {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) {y : Fin 3} (hy : univ.map f = univ.erase y)
    {d : Fin I.lowerFieldLayer.card}
    (hd : d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase y, 2)) :
    ∃ i, d = Fin.castAdd _ (StageType.faceCell hE i) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hd.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ y))
  | left e =>
    have h : I.amalgam.toCellScheme.scope e ⊆ univ.map f := by
      have h' := hd.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [hy]
      exact h'
    obtain ⟨i, hi⟩ := I.amalgam.toScheme.exists_faceCell_eq
      (StageType.comap_toScheme_of_restrictFace hE) (d := e)
      (by simp only [Scheme.visibleCells, mem_filter, mem_univ, true_and]; exact h)
    exact ⟨i, by rw [← hi]; rfl⟩

/-- The copies of the cells of a coatom type are distinct. -/
theorem faceCell_castAdd_injective {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) :
    Function.Injective fun i ↦
      (Fin.castAdd _ (StageType.faceCell hE i) : Fin I.lowerFieldLayer.card) :=
  fun _ _ h ↦ I.amalgam.toScheme.faceCell_injective
    (StageType.comap_toScheme_of_restrictFace hE) (Fin.castAdd_injective _ _ h)

/-! ### The fill: the lift at grade `1` and the assembly -/

/-- **The lift at grade `1` of a prescription on a coatom**: a labelling lawful below
`(univ.erase x, 2)` agreeing capped at `h` with a lawful `a` there extends to a labelling lawful
below `(univ.erase x, 2)` and below `(univ, 1)`, equal to it below `(univ.erase x, 2)` and agreeing
with `a` capped at `h` below `(univ, 1)`. -/
theorem exists_gradeOne {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase x, 2) fun d ↦ f d)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2),
      min (f d) h = min (a d) h) :
    ∃ w : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase x, 2) (fun d ↦ w d) ∧
      I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) (fun d ↦ w d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2), w d = f d) ∧
      ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1), min (w d) h = min (a d) h := by
  classical
  have hx1 : ((univ.erase x, 1) : Finset (Fin 3) × ℕ) ≤ (univ.erase x, 2) :=
    ⟨subset_rfl, one_le_two⟩
  obtain ⟨q₁, hq₁, hq₁a, hq₁f⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists _).mp
    (I.cappedLift_lowerFieldLayer hxy hx hy) h (hh.mono one_le_two)
    (fun d ↦ f d.1) (fun d ↦ a d.1) (hf.mono hx1) (ha.isLawfulBelow _)
    fun d ↦ (hfa d.1 ⟨d.2.1, d.2.2.trans one_le_two⟩).symm
  have hlow (d) (hd : d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2))
      (hd1 : d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)) :
      d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 1) := ⟨hd.1, hd1.2⟩
  have hw (d) (hd : d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2)) :
      (if h1 : d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) then q₁ ⟨d, h1⟩ else f d) =
        f d := by
    split_ifs with h1
    · exact hq₁f ⟨d, hlow d hd h1⟩
    · rfl
  refine ⟨fun d ↦ if h1 : d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) then q₁ ⟨d, h1⟩
    else f d, ?_, ?_, hw, fun d hd ↦ ?_⟩
  · convert hf using 1
    exact funext fun d ↦ hw d.1 d.2
  · convert hq₁ using 1
    exact funext fun d ↦ dite_eq_left d.2
  · exact (congrArg (min · h) (dite_eq_left hd)).trans (hq₁a ⟨d, hd⟩)

/-- **Assembly**: a labelling lawful below `(univ.erase x, 2)` and below `(univ, 1)`, and a lawful
labelling `s` of the other coatom type agreeing with it at the cells of grade `1`, give a lawful
labelling of the lower layer equal to the first on the boundary and to `s` on the copies. -/
theorem exists_assemble {x y : Fin 3} (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0)
    {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2} (hE : restrictFace f I.amalgam = some E)
    (hfy : univ.map f = univ.erase y) {w : Fin I.lowerFieldLayer.card → Label.{u}}
    (hwU : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase x, 2) (fun d ↦ w d))
    (hwV : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) (fun d ↦ w d))
    {s : Fin E.card → Label.{u}} (hs : E.rows.IsLawful s)
    (hsw : ∀ i, E.toCellScheme.grade i = 1 → s i = w (Fin.castAdd _ (StageType.faceCell hE i))) :
    ∃ g : Fin I.lowerFieldLayer.card → Label.{u}, I.lowerFieldLayer.rows.IsLawful g ∧
      (∀ e, e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
        e ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) → g e = w e) ∧
      ∀ i, g (Fin.castAdd _ (StageType.faceCell hE i)) = s i := by
  classical
  set S : Fin I.lowerFieldLayer.card → Label.{u} := fun e ↦
    if he : ∃ i, e = Fin.castAdd _ (StageType.faceCell hE i) then s he.choose else ⊥ with hSdef
  have hS (i : Fin E.card) : S (Fin.castAdd _ (StageType.faceCell hE i)) = s i := by
    have he : ∃ j, (Fin.castAdd _ (StageType.faceCell hE i) : Fin I.lowerFieldLayer.card) =
        Fin.castAdd _ (StageType.faceCell hE j) := ⟨i, rfl⟩
    rw [hSdef]
    exact (dite_eq_left he).trans
      (congrArg s (faceCell_castAdd_injective hE he.choose_spec).symm)
  set g : Fin I.lowerFieldLayer.card → Label.{u} := fun e ↦
    if e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
      e ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) then w e else S e with hgdef
  have hgb (e) (hb : e ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
      e ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)) : g e = w e := by
    rw [hgdef]
    exact ite_eq_left hb
  have hgs (i : Fin E.card) : g (Fin.castAdd _ (StageType.faceCell hE i)) = s i := by
    by_cases hb : Fin.castAdd _ (StageType.faceCell hE i) ∈
        I.lowerFieldLayer.toCellScheme.below (univ.erase x, 2) ∨
      Fin.castAdd _ (StageType.faceCell hE i) ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)
    · rw [hgb _ hb]
      have hg1 := grade_le_one_of_boundary hxy hx hy (faceCell_mem_below hE hfy i) hb
      have hgE : E.toCellScheme.grade i = 1 := by
        have hge : I.lowerFieldLayer.toCellScheme.grade
            (Fin.castAdd _ (StageType.faceCell hE i)) = E.toCellScheme.grade i :=
          (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
            (StageType.grade_faceCell hE i)
        have h0 : 0 < E.toCellScheme.grade i :=
          (E.isWellFormed.isWellFormed.gradedIndex_mem i).2.1
        omega
      exact (hsw i hgE).symm
    · rw [hgdef]
      exact (ite_eq_right hb).trans (hS i)
  have hW : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase y, 2) (fun d ↦ g d) := by
    refine (isLawfulBelow_coatom_iff hE hfy 2).mpr ?_
    convert hs.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 1
    exact funext fun i ↦ hgs i.1
  have hlaw : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 2) (fun d ↦ g d) :=
    CellScheme.Rows.IsLawfulBelow.glue₃ (U := (univ.erase x, 2)) (V := (univ, 1))
      (W := (univ.erase y, 2)) (by convert hwU using 1; exact funext fun e ↦ hgb e.1 (.inl e.2))
      (by convert hwV using 1; exact funext fun e ↦ hgb e.1 (.inr e.2)) hW
      fun e _ ↦ mem_below_three hxy hx hy e
  exact ⟨g, CellScheme.Rows.isLawful_of_isLawfulBelow_of_forall hlaw
    (fun d ↦ ⟨subset_univ _, I.lowerFieldLayer_grade_le d⟩), hgb, hgs⟩

/-! ### The data and the requests -/

variable (I) in
/-- **Marked-cap data with a donor**: a cap and a marker on `T = I.left`, an offset `R < 2`,
references on `T` for the cells of `D = I.right`, and a bottom class on `T`. -/
structure DonorCap where
  /-- The cap, a cell of `T`. -/
  cap : Fin I.left.card
  /-- The marker, a cell of `T`. -/
  marker : Fin I.left.card
  /-- The marker offset. -/
  R : ℕ
  /-- The marker offset is below `2`. -/
  R_lt_two : R < 2
  /-- The references of the cells of `D`, on `T`. -/
  ref : Fin I.right.card → Fin I.left.card
  /-- The bottom class on `T`. -/
  botCells : Set (Fin I.left.card)

variable (I) in
/-- The copy of a cell of `T` in the lower layer. -/
noncomputable abbrev privCell (z : Fin I.left.card) : Fin I.lowerFieldLayer.card :=
  Fin.castAdd _ (StageType.faceCell I.restrictFace_left z)

variable (I) in
/-- The copy of a cell of `D` in the lower layer. -/
noncomputable abbrev donCell (z : Fin I.right.card) : Fin I.lowerFieldLayer.card :=
  Fin.castAdd _ (StageType.faceCell I.restrictFace_right z)

namespace DonorCap

variable (c : I.DonorCap)

/-- The **marker value** of a labelling of `T`. -/
noncomputable def value (s : Fin I.left.card → Label.{u}) : Label.{u} :=
  min (visibilityReplace 2 c.R (s c.marker)) (s c.cap)

/-- A labelling of `T` is **in the bottom class** when it is `⊥` exactly at the bottom cells. -/
def InClass (s : Fin I.left.card → Label.{u}) : Prop := ∀ z, s z = ⊥ ↔ z ∈ c.botCells

variable {c}

theorem value_le_cap (s : Fin I.left.card → Label.{u}) : c.value s ≤ s c.cap := min_le_right _ _

theorem min_value_eq {h : Label.{u}} (hh : IsSelfVisible 2 h) {s t : Fin I.left.card → Label.{u}}
    (hst : ∀ z, min (s z) h = min (t z) h) : min (c.value s) h = min (c.value t) h := by
  unfold value
  rw [inf_inf_distrib_right, inf_inf_distrib_right (visibilityReplace 2 c.R (t c.marker)),
    Label.min_visibilityReplace_two_eq hh (by have := c.R_lt_two; omega) (hst c.marker),
    hst c.cap]

theorem InClass.of_min_eq {s t : Fin I.left.card → Label.{u}} {h : Label.{u}} (hh : ⊥ < h)
    (hst : ∀ z, min (s z) h = min (t z) h) (hs : c.InClass s) : c.InClass t := by
  intro z
  rw [← hs z]
  have e := hst z
  constructor
  · intro ht
    rw [ht, min_bot_left] at e
    rcases min_eq_bot.mp e with h' | h'
    · exact h'
    · exact absurd h' hh.ne'
  · intro hs'
    rw [hs', min_bot_left] at e
    rcases min_eq_bot.mp e.symm with h' | h'
    · exact h'
    · exact absurd h' hh.ne'

end DonorCap

variable (I) in
/-- **The (R4) cap requests with a donor** on the lower layer. -/
noncomputable def requestsD (c : I.DonorCap) : CapRequests (Fin I.lowerFieldLayer.card) where
  cap := I.privCell c.cap
  N := 2
  R := c.R
  R_lt_N := c.R_lt_two
  Z := I.donCell '' {z | I.right.label z = ⊥}
  F := I.donCell '' {f | I.right.label f ≠ ⊥ ∧ I.right.label f ≠ ⊤}
  T := I.donCell '' {y | I.right.label y = ⊤}
  ref d := by
    classical
    exact if h : ∃ i, I.donCell i = d then I.privCell (c.ref h.choose) else d
  off _ := 1
  marker := I.privCell c.marker

variable (I) in
/-- **The admission with a donor**: capped correctness in the bottom class of the copies of the
cells of `T`. -/
def admD (c : I.DonorCap) (e : Fin I.lowerFieldLayer.card → Label.{u}) : Prop :=
  (I.requestsD c).Admits (Set.range I.privCell) (I.privCell '' c.botCells) e

variable (I) in
/-- **The admitted layer with a donor** at the grade `2` over the lower layer. -/
noncomputable abbrev donorLayer (c : I.DonorCap) : Scheme.{u} 3 :=
  I.lowerFieldLayer.admittedFieldLayer 2 (I.admD c) I.not_univ_two_le_lowerFieldLayer

variable {c : I.DonorCap}

theorem privCell_injective : Function.Injective I.privCell :=
  faceCell_castAdd_injective I.restrictFace_left

theorem inBottomClass_iffD {e : Fin I.lowerFieldLayer.card → Label.{u}} :
    InBottomClass (Set.range I.privCell) (I.privCell '' c.botCells) e ↔
      c.InClass fun z ↦ e (I.privCell z) := by
  have key (z : Fin I.left.card) : I.privCell z ∈ I.privCell '' c.botCells ↔ z ∈ c.botCells :=
    ⟨fun ⟨z', hz', he⟩ ↦ privCell_injective he ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  constructor
  · intro hcl z
    exact (hcl _ ⟨z, rfl⟩).trans (key z)
  · rintro hcl _ ⟨z, rfl⟩
    exact (hcl z).trans (key z).symm

/-- **Correctness with a donor without block labels**: `⊥` at the copies of the cells of `D`
labelled `⊥` under the cap, and at least the marker value at those labelled `⊤`. -/
theorem isCorrect_requestsD (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hZ : ∀ z, I.right.label z = ⊥ → min (g (I.donCell z)) (g (I.privCell c.cap)) = ⊥)
    (hT : ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ g (I.privCell z)) ≤ g (I.donCell y)) :
    (I.requestsD c).IsCorrect g where
  eq_bot := by
    rintro _ ⟨z, hz, rfl⟩
    exact hZ z hz
  eq_refValue := by
    rintro _ ⟨f, ⟨h1, h2⟩, rfl⟩
    exact ((hbt f).elim h1 h2).elim
  markerValue_le := by
    rintro _ ⟨y, hy, rfl⟩
    exact le_min (hT y hy) (DonorCap.value_le_cap (c := c) fun z ↦ g (I.privCell z))

theorem eq_bot_of_isCorrectD {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hc : (I.requestsD c).IsCorrect g) {z : Fin I.right.card} (hz : I.right.label z = ⊥) :
    min (g (I.donCell z)) (g (I.privCell c.cap)) = ⊥ :=
  hc.eq_bot _ ⟨z, hz, rfl⟩

theorem le_of_isCorrectD {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hc : (I.requestsD c).IsCorrect g) {y : Fin I.right.card} (hy : I.right.label y = ⊤) :
    c.value (fun z ↦ g (I.privCell z)) ≤ g (I.donCell y) :=
  (hc.markerValue_le _ ⟨y, hy, rfl⟩).trans (min_le_left _ _)

/-- **The orbit code of an admitted state is admitted.** -/
theorem admD_orbitCode {W : Fin I.lowerFieldLayer.card → Label.{u}} (hadm : I.admD c W) :
    I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsp : I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W = W :=
    funext fun d ↦ CellScheme.splice_of_le (I.lowerFieldLayer_grade_le d)
  rw [hsp]
  have hcode : orbitCode 2 W = orbitMap 2 W ∘ W := funext fun d ↦ orbitCode_apply d
  intro hcl
  have hcl' : InBottomClass (Set.range I.privCell) (I.privCell '' c.botCells) W := by
    intro d hd
    rw [← hcl d hd, hcode, Function.comp_apply, orbitMap_eq_bot_iff]
  rw [hcode]
  exact (hadm hcl').comp (isWitness_orbitMap 2 W) le_rfl fun _ _ ↦ by
    change 1 ≤ 2
    omega

theorem admD_of_not {W : Fin I.lowerFieldLayer.card → Label.{u}}
    (hn : ¬ c.InClass fun z ↦ W (I.privCell z)) : I.admD c W :=
  fun hcl ↦ absurd (inBottomClass_iffD.mp hcl) hn

/-- The admission of a lawful state whose copies satisfy the requests in the bottom class. -/
theorem admD_orbitCode_of (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (h4 : c.InClass (fun z ↦ g (I.privCell z)) →
      (∀ z, I.right.label z = ⊥ → min (g (I.donCell z)) (g (I.privCell c.cap)) = ⊥) ∧
        ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ g (I.privCell z)) ≤ g (I.donCell y)) :
    I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  by_cases hcl : c.InClass fun z ↦ g (I.privCell z)
  · exact admD_orbitCode (isCorrect_requestsD hbt (h4 hcl).1 (h4 hcl).2).admits
  · exact admD_orbitCode (admD_of_not hcl)

/-! ### The copies of a lawful labelling -/

theorem isLawful_privOf {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) fun d ↦ v d) :
    I.left.rows.IsLawful fun z ↦ v (I.privCell z) :=
  ((isLawfulBelow_coatom_iff I.restrictFace_left (Coatom.univ_map_left (m := 1)) 2).mp hv).isLawful
    fun d ↦ ⟨subset_univ _, I.left.grade_le d⟩

theorem isLawful_donOf {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      fun d ↦ v d) :
    I.right.rows.IsLawful fun z ↦ v (I.donCell z) :=
  ((isLawfulBelow_coatom_iff I.restrictFace_right (Coatom.univ_map_right (m := 1)) 2).mp
    hv).isLawful fun d ↦ ⟨subset_univ _, I.right.grade_le d⟩

theorem privCell_mem_below (z : Fin I.left.card) :
    I.privCell z ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2) :=
  faceCell_mem_below I.restrictFace_left (Coatom.univ_map_left (m := 1)) z

theorem donCell_mem_below (z : Fin I.right.card) :
    I.donCell z ∈
      I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2) :=
  faceCell_mem_below I.restrictFace_right (Coatom.univ_map_right (m := 1)) z

/-- A labelling lawful below `(univ, 1)` is `⊥` at the copies of the dead cells of `D`. -/
theorem eq_bot_donCell_of_dead (hd : I.right.HasDeadLowCells)
    {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) fun d ↦ v d) {z : Fin I.right.card}
    (hz : I.right.toCellScheme.grade z = 1) : v (I.donCell z) = ⊥ := by
  have h1 := (isLawfulBelow_coatom_iff I.restrictFace_right (Coatom.univ_map_right (m := 1)) 1).mp
    (hv.mono (X := (univ.erase (Fin.castSucc (Fin.last 1)), 1)) ⟨subset_univ _, le_rfl⟩)
  exact h1.eq_bot_of_row_self (w := fun i ↦ v (I.donCell i)) ⟨subset_univ _, hz.le⟩ (hd z hz)

/-- A labelling lawful below `(univ, 1)` extends at the copies of the cells of grade `1` of `T`. -/
theorem isLawfulBelow_privOf_one {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) fun d ↦ v d) :
    I.left.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) fun i ↦ v (I.privCell i.1) :=
  (isLawfulBelow_coatom_iff I.restrictFace_left (Coatom.univ_map_left (m := 1)) 1).mp
    (hv.mono (X := (univ.erase (Fin.last 2), 1)) ⟨subset_univ _, le_rfl⟩)

theorem privCell_mem_below_one {z : Fin I.left.card} (hz : I.left.toCellScheme.grade z ≤ 1) :
    I.privCell z ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨subset_univ _, (StageType.grade_faceCell I.restrictFace_left z).trans_le hz⟩

/-! ### The provisions -/

private theorem hxyL : (Fin.last 2 : Fin 3) ≠ Fin.castSucc (Fin.last 1) := by decide
private theorem hxL : (Fin.last 2 : Fin 3) ≠ 0 := by decide
private theorem hyL : (Fin.castSucc (Fin.last 1) : Fin 3) ≠ 0 := by decide

/-- **The lift provision at a positive cap from the coatom of `T`.**  The copy on `D` is the raise
from `T` when the prescription is in the bottom class with its marker value above `h`, and
otherwise the lift of `D` from its cells of grade `1` (all `⊥`) along the entry. -/
theorem capProvisionD_left (hD : I.right.IsLegal) (hd : I.right.HasDeadLowCells)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hraise : I.left.HasFullRaiseFrom I.right c.cap c.ref)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsT := isLawful_privOf hf
  have heD := isLawful_donOf (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hagT (z : Fin I.left.card) : min (f (I.privCell z)) h = min (a (I.privCell z)) h :=
    hfa _ (privCell_mem_below z)
  have hm := DonorCap.min_value_eq (c := c) hh hagT
  obtain ⟨w, hwU, hwV, hwf, hwa⟩ := exists_gradeOne hxyL hxL hyL hh hf ha hfa
  have heD1 (i : Fin I.right.card) (hi : I.right.toCellScheme.grade i = 1) :
      a (I.donCell i) = ⊥ := hd.eq_bot heD hi
  obtain ⟨sD, hsD, hsDa, hsDT⟩ : ∃ sD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful sD ∧
      (∀ i, min (sD i) h = min (a (I.donCell i)) h) ∧
      (c.InClass (fun z ↦ f (I.privCell z)) →
        (∀ z, I.right.label z = ⊥ → min (sD z) (f (I.privCell c.cap)) = ⊥) ∧
          ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ f (I.privCell z)) ≤ sD y) := by
    by_cases hc : c.InClass (fun z ↦ f (I.privCell z)) ∧ h < c.value (fun z ↦ f (I.privCell z))
    · have hclE := hc.1.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      have hma : h ≤ c.value (fun z ↦ a (I.privCell z)) := by
        have e1 := hm
        rw [min_eq_right hc.2.le] at e1
        exact min_eq_right_iff.mp e1.symm
      have hcap : h ≤ a (I.privCell c.cap) := hma.trans (DonorCap.value_le_cap _)
      obtain ⟨sD, hsD, hZ, hTT, -⟩ := hraise _ hsT
      refine ⟨sD, hsD, fun i ↦ ?_, fun _ ↦ ⟨fun z hz ↦ by rw [hZ z hz, min_bot_left],
        fun y hy ↦ (DonorCap.value_le_cap _).trans (hTT y hy)⟩⟩
      rcases hbt i with hi | hi
      · have h0 := eq_bot_of_isCorrectD hcorr hi
        have hai : a (I.donCell i) = ⊥ := by
          rcases min_eq_bot.mp h0 with h' | h'
          · exact h'
          · exact absurd h' (ne_bot_of_gt (hbh.trans_le hcap))
        rw [hZ i hi, hai]
      · have h1 : h ≤ sD i := hc.2.le.trans ((DonorCap.value_le_cap _).trans (hTT i hi))
        have h2 : h ≤ a (I.donCell i) := hma.trans (le_of_isCorrectD hcorr hi)
        rw [min_eq_right h1, min_eq_right h2]
    · obtain ⟨r, hr, -, hra⟩ := StageType.exists_lift_one_two hD (p := fun _ ↦ ⊥)
        (q := fun i ↦ a (I.donCell i)) (CellScheme.Rows.isLawful_const_bot (R := I.right.rows))
        heD hh
        fun z hz ↦ by
          show min ⊥ h = min (a (I.donCell z)) h
          rw [heD1 z hz]
      refine ⟨r, hr, hra, fun hcl ↦ ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩⟩
      · have hclE := hcl.of_min_eq hbh hagT
        have h0 := eq_bot_of_isCorrectD (hA (inBottomClass_iffD.mpr hclE)) hz
        rcases min_eq_bot.mp h0 with h' | h'
        · have e := hra z
          rw [h', min_bot_left] at e
          rw [(min_eq_bot.mp e).resolve_right hbh.ne', min_bot_left]
        · have e := hagT c.cap
          rw [h', min_bot_left] at e
          rw [(min_eq_bot.mp e).resolve_right hbh.ne', min_bot_right]
      · have hle : c.value (fun z ↦ f (I.privCell z)) ≤ h := not_lt.mp fun hlt ↦ hc ⟨hcl, hlt⟩
        have hclE := hcl.of_min_eq hbh hagT
        calc c.value (fun z ↦ f (I.privCell z))
            = min (c.value (fun z ↦ f (I.privCell z))) h := (min_eq_left hle).symm
          _ = min (c.value fun z ↦ a (I.privCell z)) h := hm
          _ ≤ min (a (I.donCell y)) h :=
            min_le_min_right _ (le_of_isCorrectD (hA (inBottomClass_iffD.mpr hclE)) hy)
          _ = min (r y) h := (hra y).symm
          _ ≤ r y := min_le_left _ _
  have hsw (i : Fin I.right.card) (hi : I.right.toCellScheme.grade i = 1) :
      sD i = w (I.donCell i) :=
    (hd.eq_bot hsD hi).trans (eq_bot_donCell_of_dead hd hwV hi).symm
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyL hxL hyL I.restrictFace_right
    (Coatom.univ_map_right (m := 1)) hwU hwV hsD hsw
  have hpriv (z : Fin I.left.card) : g (I.privCell z) = f (I.privCell z) :=
    (hgw _ (.inl (privCell_mem_below z))).trans (hwf _ (privCell_mem_below z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    fun d _ ↦ ?_, admD_orbitCode_of hbt fun hcl ↦ ?_⟩
  · by_cases hb : d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2) ∨
        d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)
    · rw [hgw d hb]
      rcases hb with hb | hb
      · rw [hwf d hb]
        exact hfa d hb
      · exact hwa d hb
    · obtain ⟨i, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
        (Coatom.univ_map_right (m := 1))
        (((mem_below_three hxyL hxL hyL d).resolve_left fun h' ↦ hb (.inl h')).resolve_left
          fun h' ↦ hb (.inr h'))
      rw [hgs]
      exact hsDa i
  · have e : (fun z ↦ g (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hpriv
    rw [e] at hcl ⊢
    obtain ⟨hZ, hTT⟩ := hsDT hcl
    refine ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hgs, hpriv]
      exact hZ z hz
    · rw [hgs]
      exact hTT y hy

/-- **The lift provision at the cap `⊥` from the coatom of `T`**: the raise from `T`. -/
theorem botProvisionD_left (hd : I.right.HasDeadLowCells)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hraise : I.left.HasFullRaiseFrom I.right c.cap c.ref)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsT := isLawful_privOf hf
  obtain ⟨w, hwU, hwV, hwf, -⟩ := exists_gradeOne hxyL hxL hyL (isSelfVisible_bot 2) hf
    (CellScheme.Rows.isLawful_const_bot (R := I.lowerFieldLayer.rows))
    fun _ _ ↦ by rw [min_bot_right, min_bot_right]
  obtain ⟨sD, hsD, hZ, hTT, -⟩ := hraise _ hsT
  have hsw (i : Fin I.right.card) (hi : I.right.toCellScheme.grade i = 1) :
      sD i = w (I.donCell i) :=
    (hd.eq_bot hsD hi).trans (eq_bot_donCell_of_dead hd hwV hi).symm
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyL hxL hyL I.restrictFace_right
    (Coatom.univ_map_right (m := 1)) hwU hwV hsD hsw
  have hpriv (z : Fin I.left.card) : g (I.privCell z) = f (I.privCell z) :=
    (hgw _ (.inl (privCell_mem_below z))).trans (hwf _ (privCell_mem_below z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    admD_orbitCode_of hbt fun _ ↦ ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rw [hgs, hZ z hz, min_bot_left]
  · have e : (fun z ↦ g (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hpriv
    rw [e, hgs]
    exact (DonorCap.value_le_cap _).trans (hTT y hy)

/-- **The lift provision at a positive cap from the coatom of `D`**: the copy on `T` is the lift
of `T` from its cells of grade `1` along the entry, capped at `h` at the cells of grade `2`. -/
theorem capProvisionD_right (hT : I.left.IsLegal)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have heT := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hagD (i : Fin I.right.card) : min (f (I.donCell i)) h = min (a (I.donCell i)) h :=
    hfa _ (donCell_mem_below i)
  obtain ⟨w, hwU, hwV, hwf, hwa⟩ := exists_gradeOne hxyL.symm hyL hxL hh hf ha hfa
  obtain ⟨r, hr, hrp, hra⟩ := StageType.exists_lift_from_one hT (isLawfulBelow_privOf_one hwV)
    heT hh fun d ↦ (hwa _ (privCell_mem_below_one d.2.2)).symm
  have hsT := StageType.isLawful_capTwo hr hh
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      (if I.left.toCellScheme.grade i = 2 then min (r i) h else r i) = w (I.privCell i) := by
    simp only [show I.left.toCellScheme.grade i ≠ 2 by omega, ↓reduceIte]
    exact hrp ⟨i, ⟨subset_univ _, hi.le⟩⟩
  have hsTa (i : Fin I.left.card) :
      min (if I.left.toCellScheme.grade i = 2 then min (r i) h else r i) h =
        min (a (I.privCell i)) h := by
    split_ifs
    · rw [min_assoc, min_self, hra]
    · exact hra i
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyL.symm hyL hxL I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hdon (z : Fin I.right.card) : g (I.donCell z) = f (I.donCell z) :=
    (hgw _ (.inl (donCell_mem_below z))).trans (hwf _ (donCell_mem_below z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    fun d _ ↦ ?_, admD_orbitCode_of hbt fun hcl ↦ ?_⟩
  · by_cases hb' : d ∈ I.lowerFieldLayer.toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2) ∨
        d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)
    · rw [hgw d hb']
      rcases hb' with hb' | hb'
      · rw [hwf d hb']
        exact hfa d hb'
      · exact hwa d hb'
    · obtain ⟨i, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
        (Coatom.univ_map_left (m := 1))
        (((mem_below_three hxyL.symm hyL hxL d).resolve_left fun h' ↦ hb' (.inl h')).resolve_left
          fun h' ↦ hb' (.inr h'))
      rw [hgs]
      exact hsTa i
  · have e : (fun z ↦ g (I.privCell z)) =
        fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h else r z := funext hgs
    rw [e] at hcl ⊢
    have hclE := hcl.of_min_eq hbh hsTa
    have hcorr := hA (inBottomClass_iffD.mpr hclE)
    have hcapL : (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) ≤ h :=
      by simp only [hb, ↓reduceIte]; exact min_le_right _ _
    have hcapE : (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) ≤
        a (I.privCell c.cap) := by
      have e1 := hsTa c.cap
      rw [min_eq_left hcapL] at e1
      exact e1.symm ▸ min_le_left _ _
    refine ⟨fun z hz ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hdon, hgs]
      refine le_bot_iff.mp ?_
      calc _ = min (min (f (I.donCell z)) h)
            (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) := by
            rw [min_assoc, min_eq_right hcapL]
        _ = min (min (a (I.donCell z)) h)
            (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) := by
            rw [hagD z]
        _ = min (a (I.donCell z))
            (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) := by
            rw [min_assoc, min_eq_right hcapL]
        _ ≤ min (a (I.donCell z)) (a (I.privCell c.cap)) := min_le_min_left _ hcapE
        _ = ⊥ := eq_bot_of_isCorrectD hcorr hz
        _ ≤ ⊥ := le_rfl
    · rw [hdon]
      have hle := (DonorCap.value_le_cap (c := c)
        (fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h else r z)).trans hcapL
      calc _ = min (c.value fun z ↦
              if I.left.toCellScheme.grade z = 2 then min (r z) h else r z) h :=
            (min_eq_left hle).symm
        _ = min (c.value fun z ↦ a (I.privCell z)) h := DonorCap.min_value_eq hh hsTa
        _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
        _ = min (f (I.donCell y)) h := (hagD y).symm
        _ ≤ f (I.donCell y) := min_le_left _ _

/-- **The lift provision at the cap `⊥` from the coatom of `D`**: the copy on `T` is a lawful
extension with its cells of grade `2` capped at `⊥`. -/
theorem botProvisionD_right (hT : I.left.IsLegal)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hb : I.left.toCellScheme.grade c.cap = 2) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  obtain ⟨w, hwU, hwV, hwf, -⟩ := exists_gradeOne hxyL.symm hyL hxL (isSelfVisible_bot 2) hf
    (CellScheme.Rows.isLawful_const_bot (R := I.lowerFieldLayer.rows))
    fun _ _ ↦ by rw [min_bot_right, min_bot_right]
  obtain ⟨r, hr, hrp, -⟩ := StageType.exists_lift_from_one hT (isLawfulBelow_privOf_one hwV)
    (CellScheme.Rows.isLawful_const_bot (R := I.left.rows)) (isSelfVisible_bot 2)
    fun _ ↦ by rw [min_bot_right, min_bot_right]
  have hsT := StageType.isLawful_capTwo hr (isSelfVisible_bot 2)
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      (if I.left.toCellScheme.grade i = 2 then min (r i) ⊥ else r i) = w (I.privCell i) := by
    simp only [show I.left.toCellScheme.grade i ≠ 2 by omega, ↓reduceIte]
    exact hrp ⟨i, ⟨subset_univ _, hi.le⟩⟩
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyL.symm hyL hxL I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hcap : g (I.privCell c.cap) = ⊥ := by
    rw [hgs]
    simp only [hb, ↓reduceIte, min_bot_right]
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    admD_orbitCode_of hbt fun _ ↦ ⟨fun z _ ↦ by rw [hcap, min_bot_right], fun y _ ↦ ?_⟩⟩
  exact ((DonorCap.value_le_cap (c := c) _).trans hcap.le).trans bot_le

/-! ### Legality -/

private theorem erase_ne_univD (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

private theorem exists_gradedIndex_left_two :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c = (univ.erase (Fin.last 2), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.last 2), 2)
    ⟨I.erase_last_mem_faces, two_pos, by decide⟩ (erase_ne_univD _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

private theorem exists_gradedIndex_right_two :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c =
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.castSucc (Fin.last 1)), 2)
    ⟨I.erase_castSucc_mem_faces, two_pos, by decide⟩ (erase_ne_univD _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

/-- **The lift from the coatom of `T` into the admitted layer with a donor.** -/
theorem cappedLift_donorLayer_left (hD : I.right.IsLegal) (hd : I.right.HasDeadLowCells)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hraise : I.left.HasFullRaiseFrom I.right c.cap c.ref) :
    (I.donorLayer c).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_lowerFieldLayer)
    I.isConsistent_lowerFieldLayer (CapRequests.admits_bot _ _ _) (erase_ne_univD _)
    exists_gradedIndex_left_two (I.cappedLift_lowerFieldLayer hxyL hxL hyL)
    (fun _ hf ↦ botProvisionD_left hd hbt hraise hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionD_left hD hd hbt hraise hh hbh ha hA hf hfa)

/-- **The lift from the coatom of `D` into the admitted layer with a donor.** -/
theorem cappedLift_donorLayer_right (hT : I.left.IsLegal)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hb : I.left.toCellScheme.grade c.cap = 2) :
    (I.donorLayer c).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_lowerFieldLayer)
    I.isConsistent_lowerFieldLayer (CapRequests.admits_bot _ _ _) (erase_ne_univD _)
    exists_gradedIndex_right_two (I.cappedLift_lowerFieldLayer hxyL.symm hyL hxL)
    (fun _ hf ↦ botProvisionD_right hT hbt hb hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionD_right hT hbt hb hh hbh ha hA hf hfa)

/-- **Bountifulness of the admitted layer with a donor**, from the two lifts at grade `2`. -/
theorem isBountiful_donorLayer
    (hL : (I.donorLayer c).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩)
    (hR : (I.donorLayer c).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) :
    (I.donorLayer c).rows.IsBountiful := by
  have hemb := Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2
    (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)).card
    (fun i ↦ I.lowerFieldLayer.fieldRowOn 2 (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c))
      (Scheme.entryOn _ i)) I.not_univ_two_le_lowerFieldLayer
  have hlow := Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1)
  have e1 : (I.donorLayer c).rows.comap hemb = I.lowerFieldLayer.rows :=
    Scheme.comap_rows_castAdd (S := I.lowerFieldLayer) (k := 2)
      (M := (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)).card)
      (r := fun i ↦ I.lowerFieldLayer.fieldRowOn 2
        (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)) (Scheme.entryOn _ i))
      (h := I.not_univ_two_le_lowerFieldLayer)
  have e2 : I.lowerFieldLayer.rows.comap hlow = I.amalgam.rows := Scheme.comap_rows_fieldLayer
  have hsp1 : I.lowerFieldLayer.toCellScheme.IsSourcePrefix (I.donorLayer c).toCellScheme
      (Fin.castAdd _) ((univ : Finset (Fin 3)), 1) :=
    ⟨hemb, Scheme.appendFullCellsScheme_scope_castAdd _ _ _,
      fun d hd ↦ ⟨⟨d, Scheme.lt_card_of_mem_below (fun h ↦ absurd h.2 (by omega)) hd⟩, rfl⟩⟩
  have hone (U : Finset (Fin 3)) (hU : I.lowerFieldLayer.rows.CappedLift (X := (U, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨subset_univ _, le_rfl⟩) :
      (I.donorLayer c).rows.CappedLift (X := (U, 1)) (Y := ((univ : Finset (Fin 3)), 1))
        ⟨subset_univ _, le_rfl⟩ := by
    refine (hsp1.cappedLift_iff _ le_rfl).mp ?_
    change ((I.donorLayer c).rows.comap hemb).CappedLift _
    rw [e1]
    exact hU
  have hle (z : Fin 3) (j : ℕ) (hj : j ≤ #(univ.erase z)) : j ≤ 2 := by
    rw [card_erase_of_mem (mem_univ z)] at hj
    simpa using hj
  have hwf : (I.donorLayer c).IsWellFormed :=
    Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isWellFormed_lowerFieldLayer two_pos (by omega)
  have hfull (z : Fin 3) (hlift1 : I.lowerFieldLayer.rows.CappedLift (X := (univ.erase z, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩)
      (hlift2 : (I.donorLayer c).rows.CappedLift (X := (univ.erase z, 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) (j : ℕ) (hj : j ≤ 2) :
      (I.donorLayer c).rows.CappedLift (X := (univ.erase z, j)) (Y := ((univ : Finset (Fin 3)), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact hwf.isWellFormed.cappedLift _ (Or.inl rfl) _
    · exact hone _ hlift1
    · exact hlift2
  refine CellScheme.Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 2)
    (b := Fin.castSucc (Fin.last 1)) (mem_univ _) (mem_univ _) I.subset_or_subset
    I.erase_last_mem_faces I.erase_castSucc_mem_faces (fun X Y hX hY hXY hYne ↦ ?_)
    (fun j hj ↦ hfull _ (I.cappedLift_lowerFieldLayer hxyL hxL hyL) hL j (hle _ j hj))
    (fun j hj ↦ hfull _ (I.cappedLift_lowerFieldLayer hxyL.symm hyL hxL) hR j (hle _ j hj))
  have h : I.amalgam.toCellScheme.IsSourcePrefix (I.donorLayer c).toCellScheme
      (fun d ↦ Fin.castAdd _ (Fin.castAdd _ d)) Y := by
    refine ⟨hemb.comp hlow, fun t ↦
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _), fun d hd ↦ ?_⟩
    have hsc : (I.donorLayer c).toCellScheme.scope d ≠ univ := fun he ↦
      hYne (subset_antisymm (subset_univ _) (he ▸ hd.1))
    induction d using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hsc
    | left d =>
      induction d using Fin.addCases with
      | right i =>
        exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hsc
      | left a => exact ⟨a, rfl⟩
  refine h.cappedLift_of_isBountiful ?_ hX hY hXY le_rfl
  have hc : (I.donorLayer c).rows.comap h.isLowerEmbedding = I.amalgam.rows := by
    change (((I.donorLayer c).rows.comap hemb).comap hlow) = _
    rw [e1, e2]
  rw [hc]
  exact I.isBountiful

/-- **The admitted completion with a donor at the arity one.**  For a seed with coatom types `T`
and `D` (both legal), marked-cap data with the cap of grade `2` in `T`, `D` with dead cells of grade
`1` and no cell labelled in a block, and the raise from `T` into `D` at the cap, the admitted layer
at the grade `2` over the canonical lower layer is legal below the full grade. -/
theorem isLegalBelowFullGrade_donorLayer (hT : I.left.IsLegal) (hD : I.right.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2) (hd : I.right.HasDeadLowCells)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤)
    (hraise : I.left.HasFullRaiseFrom I.right c.cap c.ref) :
    (I.donorLayer c).IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
    I.isWellFormed_lowerFieldLayer two_pos (by omega)
  isCoded := Scheme.isCoded_admittedFieldLayer (Scheme.isCoded_fieldLayer I.amalgam.isCoded)
  isConsistent := Scheme.isConsistent_admittedFieldLayer I.isConsistent_lowerFieldLayer
  isBountiful := isBountiful_donorLayer (cappedLift_donorLayer_left hD hd hbt hraise)
    (cappedLift_donorLayer_right hT hbt hb)
  grade_lt d := by
    induction d using Fin.addCases with
    | left e =>
      exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_lt
        ((I.lowerFieldLayer_grade_le e).trans_lt (by omega))
    | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨C, j⟩ := X
    have hj0 : 0 < j := hX.2.1
    by_cases hC : C = univ
    · subst hC
      rcases (show j = 1 ∨ j = 2 by simp only at hX2; omega) with rfl | rfl
      · obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
          (S := I.amalgam.toScheme) (k := 1) (p := fun _ ↦ ⊥)
          (CellScheme.Rows.isLawfulBelow_const_bot _))
        exact ⟨Fin.castAdd _ (Fin.natAdd _ i),
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
            (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)⟩
      · exact Scheme.exists_gradedIndex_eq_admittedFieldLayer (CapRequests.admits_bot _ _ _)
    · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
      exact ⟨Fin.castAdd _ (Fin.castAdd _ d),
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd)⟩

/-- **The admitted completion with a donor labelled `⊥` and `⊤`**: the raise is the labels of `D`
capped at `sT b` (`StageType.hasFullRaiseFrom_of_bot_top`). -/
theorem isLegalBelowFullGrade_donorLayer_of_bot_top (hT : I.left.IsLegal) (hD : I.right.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2) (hd : I.right.HasDeadLowCells)
    (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤) :
    (I.donorLayer c).IsLegalBelowFullGrade :=
  isLegalBelowFullGrade_donorLayer hT hD hb hd hbt
    (StageType.hasFullRaiseFrom_of_bot_top hb hbt c.ref)

end Seed

/-! ### Instances -/

namespace GatedExtensionCounterexample

variable (α : Ordinal.{u})

/-- **Donor data at `P`** over the canonical lower layer: cap and marker the full cell `4`, bottom
class the dead cells `{0, 1, 2}`. -/
def capDonorP (R : ℕ) (hR : R < 2) : (seedP α).DonorCap where
  cap := ((4 : Fin 5) : Fin (P α).card)
  marker := ((4 : Fin 5) : Fin (P α).card)
  R := R
  R_lt_two := hR
  ref := id
  botCells := ({0, 1, 2} : Set (Fin 5))

/-- **The admitted layer with a donor at `P` is legal below the full grade** (the canonical lower
layer; `D = P` has dead cells of grade `1` and labels `⊥` and `⊤` only). -/
theorem isLegalBelowFullGrade_donorLayer_P (R : ℕ) (hR : R < 2) :
    ((seedP α).donorLayer (capDonorP α R hR)).IsLegalBelowFullGrade :=
  Seed.isLegalBelowFullGrade_donorLayer_of_bot_top (isLegal_P α) (isLegal_P α) rfl
    (hasDeadLowCells_P α) (by
      change ∀ z : Fin 5, labelling ⊤ ⊤ z = ⊥ ∨ labelling ⊤ ⊤ z = ⊤
      intro z
      fin_cases z <;> simp [labelling])

end GatedExtensionCounterexample

namespace CoupledGatedExtensionCounterexample

/-- **The coupled-gate type as a donor breaks two hypotheses**: its cell `z₁ = 2` of grade `1` is
labelled `1`, so it is neither dead nor labelled `⊥` or `⊤`. -/
theorem not_botTop_P (α : Ordinal.{u}) (hα : 1 < α) :
    ¬ (∀ z, (P α hα).label z = ⊥ ∨ (P α hα).label z = ⊤) ∧ ¬ (P α hα).HasDeadLowCells := by
  refine ⟨fun h ↦ ?_, not_hasDeadLowCells_P α hα⟩
  rcases h ((2 : Fin 5) : Fin (P α hα).card) with h2 | h2
  · exact absurd h2 (by change (1 : Label.{u}) ≠ ⊥; exact WithBot.coe_ne_bot)
  · exact absurd h2 (by
      change (1 : Label.{u}) ≠ ⊤
      exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h))

end CoupledGatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDonorApex
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryDonorMarked

/-!
# The donor coface with the apex, and stable recovery of the donor

Roadmap, Layer 3, 3.3 (the (R4) cap) and Layer 4 (stable recovery schemes); the admitted layer with
a donor of `VaughtConjecture.Continuation.StableRecoveryDonorMarked`.

Let `I` be a seed on three points with coatom types `T` and `D`, and donor data `c` satisfying the
hypotheses of `Seed.isLegalBelowFullGrade_donorLayer` (bundled as `Seed.DonorHyp`).

* `Seed.donorCompletion`: the admitted layer with a donor is a completion below the full grade, with
  the glued labelling (the labels of `T` and `D`) extended through both layers; the glued labelling
  is admitted (correct: `D` is `⊥` at its cells labelled `⊥` and `⊤` at those labelled `⊤`).
* `Seed.isCorrect_of_isLawful_donorLayer` (**the reading back with a donor**): a lawful labelling
  of the admitted layer labelling the copy of the cap `⊤`, with its copy of `T` in the bottom class
  (bottom cells of `T` dead), is correct on the lower layer.
* `Seed.isStableRecoveryScheme_donorApex`: **stable recovery of `D`**.  At a block stage
  `λ_{ξ+1}`, with the cap labelled `⊤` in `T`, the labels of `T` in the bottom class with dead
  bottom cells, and `γ` below the replaced marker label, the donor coface (the completion: the
  truncation and the apex) is a stable recovery scheme for `T`, `Fin.castSuccEmb`, the donor `D`,
  and `γ`: every stage type on its scheme with face `T` along the first coatom has face along the
  second coatom on the scheme of `D`, `⊥` at the cells of `D` labelled `⊥` (the requests read as
  `⊥` under the cap `⊤`) and above `γ` at those labelled `⊤` (the requests from below).
* Instance: `GatedExtensionCounterexample.isStableRecoveryScheme_donorApex_P` (`D = T = P`, every
  `γ`).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {c : I.DonorCap}

variable (I c) in
/-- **The hypotheses of the donor completion.** -/
structure DonorHyp : Prop where
  /-- `T` is legal. -/
  legalT : I.left.IsLegal
  /-- `D` is legal. -/
  legalD : I.right.IsLegal
  /-- The cap has grade `2`. -/
  cap_grade : I.left.toCellScheme.grade c.cap = 2
  /-- The cells of grade `1` of `D` are dead. -/
  dead : I.right.HasDeadLowCells
  /-- `D` has no cell labelled in a block. -/
  botTop : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤

/-! ### The labelling -/

/-- The glued labelling, extended through the lower layer, is correct. -/
theorem exists_isLawful_lower_glued (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤) :
    ∃ r : Fin I.lowerFieldLayer.card → Label.{u}, I.lowerFieldLayer.rows.IsLawful r ∧
      (∀ d, r (Fin.castAdd _ d) = I.amalgam.label d) ∧ (I.requestsD c).IsCorrect r := by
  obtain ⟨r, hr, hrp⟩ := Scheme.exists_isLawful_fieldLayer (S := I.amalgam.toScheme) (k := 1)
    (hS := I.not_univ_le 1) I.amalgam.isLawful
  have hd (z : Fin I.right.card) : r (I.donCell z) = I.right.label z :=
    (hrp _).trans (StageType.label_faceCell _ z)
  refine ⟨r, hr, hrp, isCorrect_requestsD hbt (fun z hz ↦ ?_) fun y hy ↦ ?_⟩
  · rw [hd, hz, min_bot_left]
  · rw [hd, hy]
    exact le_top

/-- Every cell of the admitted layer with a donor lies below `(univ, 2)`. -/
theorem mem_below_donorLayer (d : Fin (I.donorLayer c).card) :
    d ∈ (I.donorLayer c).toCellScheme.below ((univ : Finset (Fin 3)), 2) := by
  refine ⟨subset_univ _, ?_⟩
  induction d using Fin.addCases with
  | left e =>
    refine (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_le ?_
    exact I.lowerFieldLayer_grade_le e
  | right i => exact (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

/-- **A lawful labelling of the admitted layer with a donor** extending the glued labelling. -/
theorem exists_isLawful_donorLayer (hbt : ∀ z, I.right.label z = ⊥ ∨ I.right.label z = ⊤) :
    ∃ q : Fin (I.donorLayer c).card → Label.{u}, (I.donorLayer c).rows.IsLawful q ∧
      ∀ d, q (Fin.castAdd _ (Fin.castAdd _ d)) = I.amalgam.label d := by
  obtain ⟨r, hr, hrp, hrc⟩ := exists_isLawful_lower_glued (c := c) hbt
  have hb : orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) r) ∈
      I.lowerFieldLayer.admittedCatalogue 2 (I.admD c) :=
    Scheme.mem_admittedCatalogue.mpr ⟨Scheme.orbitCode_splice_bot_mem_catalogue
      (hr.isLawfulBelow _), admD_orbitCode hrc.admits⟩
  obtain ⟨q, hq, hqp⟩ := Scheme.exists_isLawfulBelow_fieldLayerOn
    (hS := I.not_univ_two_le_lowerFieldLayer) Scheme.admittedCatalogue_subset hb
  refine ⟨fun d ↦ q ⟨d, mem_below_donorLayer d⟩,
    CellScheme.Rows.isLawful_of_isLawfulBelow_of_forall (X := ((univ : Finset (Fin 3)), 2))
      hq mem_below_donorLayer, fun d ↦ ?_⟩
  exact (hqp _ (I.lowerFieldLayer_grade_le _)).trans (hrp d)

theorem exists_donorOld_eq {d : Fin (I.donorLayer c).card}
    (hd : (I.donorLayer c).toCellScheme.scope d ≠ univ) :
    ∃ a, Fin.castAdd _ (Fin.castAdd _ a) = d := by
  induction d using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hd
  | left d =>
    induction d using Fin.addCases with
    | right i =>
      exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hd
    | left a => exact ⟨a, rfl⟩

variable (I c) in
/-- **The donor completion below the full grade.** -/
noncomputable def donorCompletion (hc : I.DonorHyp c) : CompletionBelowFullGrade I where
  scheme := I.donorLayer c
  embed := (Fin.castAddOrderEmb _).trans (Fin.castAddOrderEmb _)
  isLowerEmbedding := (Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2 _
      (fun i ↦ I.lowerFieldLayer.fieldRowOn 2 _ (Scheme.entryOn _ i))
      I.not_univ_two_le_lowerFieldLayer).comp
    (Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1))
  scope_embed d := (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
    (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _)
  comap_rows := by
    have hle2 := Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2 _
      (fun i ↦ I.lowerFieldLayer.fieldRowOn 2
        (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)) (Scheme.entryOn _ i))
      I.not_univ_two_le_lowerFieldLayer
    have hle1 := Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1)
    have e1 : (I.donorLayer c).rows.comap hle2 = I.lowerFieldLayer.rows :=
      Scheme.comap_rows_castAdd (S := I.lowerFieldLayer) (k := 2)
        (M := (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)).card)
        (r := fun i ↦ I.lowerFieldLayer.fieldRowOn 2
          (I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)) (Scheme.entryOn _ i))
        (h := I.not_univ_two_le_lowerFieldLayer)
    have e2 : I.lowerFieldLayer.rows.comap hle1 = I.amalgam.rows := Scheme.comap_rows_fieldLayer
    change ((I.donorLayer c).rows.comap hle2).comap hle1 = _
    rw [e1, e2]
  mem_range_embed z hz := by
    obtain ⟨a, rfl⟩ := exists_donorOld_eq hz
    exact ⟨a, rfl⟩
  faces_eq := rfl
  isLegalBelowFullGrade := isLegalBelowFullGrade_donorLayer_of_bot_top hc.legalT hc.legalD
    hc.cap_grade hc.dead hc.botTop
  label := Classical.choose (exists_isLawful_donorLayer (c := c) hc.botTop)
  isLawful := (Classical.choose_spec (exists_isLawful_donorLayer (c := c) hc.botTop)).1
  label_embed d := (Classical.choose_spec (exists_isLawful_donorLayer (c := c) hc.botTop)).2 d

/-! ### Reading back -/

/-- **Reading back the requests with a donor.** -/
theorem isCorrect_of_isLawful_donorLayer (hb : I.left.toCellScheme.grade c.cap = 2)
    (hdead : ∀ z ∈ c.botCells, I.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    {q : Fin (I.donorLayer c).card → Label.{u}} (hq : (I.donorLayer c).rows.IsLawful q)
    (htop : q (Fin.castAdd _ (I.privCell c.cap)) = ⊤)
    (hcl : c.InClass fun z ↦ q (Fin.castAdd _ (I.privCell z))) :
    (I.requestsD c).IsCorrect fun d ↦ q (Fin.castAdd _ d) := by
  obtain ⟨i₀, -⟩ := Scheme.exists_entryOn_eq
    (Scheme.bot_mem_admittedCatalogue (k := 2) (S := I.lowerFieldLayer) (A := I.admD c)
      (CapRequests.admits_bot _ _ _))
  have hgcap : I.lowerFieldLayer.toCellScheme.grade (I.privCell c.cap) = 2 :=
    (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      ((StageType.grade_faceCell _ _).trans hb)
  obtain ⟨u, hu, hle⟩ := hq.availability (Fin.castAdd _ (I.privCell c.cap)) (Fin.natAdd _ i₀)
    (by rw [Scheme.appendFullCellsScheme_scope_natAdd]; exact subset_univ _)
    ((Scheme.appendFullCellsScheme_grade_castAdd _ _ _ _).trans
      (hgcap.trans (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i₀).symm))
  obtain ⟨i, rfl⟩ :=
    Scheme.exists_natAdd_eq_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
      (hu.trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀))
  have hqu : q (Fin.natAdd _ i) = ⊤ := top_le_iff.mp (htop ▸ hle)
  obtain ⟨g, σ, hw, hgs⟩ := hq.locality (Fin.natAdd _ i)
  have heC := Scheme.mem_admittedCatalogue.mp (Scheme.entryOn_mem (C :=
    I.lowerFieldLayer.admittedCatalogue 2 (I.admD c)) i)
  have he := (Scheme.mem_catalogue.mp heC.1).1
  have hcm (d : Fin I.lowerFieldLayer.card) : Fin.castAdd _ d ∈
      (I.donorLayer c).toCellScheme.below
        ((I.donorLayer c).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact mem_below_donorLayer _
  have hstate (d : Fin I.lowerFieldLayer.card) : q (Fin.castAdd _ d) =
      min (σ (Scheme.entryOn _ i d)) (g (I.lowerFieldLayer.toCellScheme.grade d)) := by
    have h : min (q (Fin.castAdd _ d)) (q (Fin.natAdd _ i)) =
        min (σ ((I.donorLayer c).rows.row (Fin.natAdd _ i) ⟨_, hcm d⟩))
          (g ((I.donorLayer c).toCellScheme.grade (Fin.castAdd _ d))) := hgs ⟨_, hcm d⟩
    rw [hqu, min_top_right] at h
    rw [h, Scheme.fieldLayerOn_row_castAdd (hS := I.not_univ_two_le_lowerFieldLayer) i d (hcm d),
      Scheme.appendFullCellsScheme_grade_castAdd]
  have heT := isLawful_privOf (he.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hcle : c.InClass fun z ↦ Scheme.entryOn _ i (I.privCell z) := fun z ↦ by
    by_cases hz : z ∈ c.botCells
    · exact ⟨fun _ ↦ hz, fun _ ↦ (heT.isLawfulBelow ((univ : Finset (Fin 2)), 2)).eq_bot_of_row_self
        (w := fun z ↦ Scheme.entryOn _ i (I.privCell z)) ⟨subset_univ _, I.left.grade_le z⟩
          (hdead z hz)⟩
    · refine ⟨fun h ↦ absurd ((hcl z).mp ?_) hz, fun h ↦ absurd h hz⟩
      change q (Fin.castAdd _ (I.privCell z)) = ⊥
      rw [hstate, show Scheme.entryOn _ i (I.privCell z) = ⊥ from h, hw.map_bot, min_bot_left]
  have hcorr := heC.2 (inBottomClass_iffD.mpr hcle)
  have hgr : (I.requestsD c).IsGraded I.lowerFieldLayer.toCellScheme.grade := by
    have h2 (d : Fin I.lowerFieldLayer.card) : I.lowerFieldLayer.toCellScheme.grade d ≤
        I.lowerFieldLayer.toCellScheme.grade (I.requestsD c).cap := by
      change _ ≤ I.lowerFieldLayer.toCellScheme.grade (I.privCell c.cap)
      rw [hgcap]
      exact I.lowerFieldLayer_grade_le d
    exact ⟨hgcap.ge, fun _ _ ↦ by change 1 ≤ 2; omega, fun z _ ↦ h2 z, fun f _ ↦ h2 f,
      fun y _ ↦ h2 y, fun f _ ↦ h2 _, h2 _⟩
  have e : (fun d ↦ q (Fin.castAdd _ d)) = fun d ↦
      min (σ (Scheme.entryOn _ i d)) (g (I.lowerFieldLayer.toCellScheme.grade d)) :=
    funext hstate
  rw [e]
  exact hcorr.map hgr hw

end Seed

/-! ### The donor coface at a block stage -/

namespace CompletionBelowFullGrade

variable {ξ : Ordinal.{u}} {J : Seed.{u} (blockStage (ξ + 1)) 1}
  (F : CompletionBelowFullGrade J)

theorem gradedIndex_completion_last :
    (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toCellScheme.gradedIndex (Fin.last _) =
      ((univ : Finset (Fin 3)), 3) :=
  Scheme.appendFullCellScheme_gradedIndex_last _ _

theorem gradedIndex_completion_castSucc (z : Fin F.scheme.card) :
    (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toCellScheme.gradedIndex z.castSucc =
      F.scheme.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellScheme_gradedIndex_castSucc _ _ _

private theorem mem_range_old_completion {f : Fin 2 ↪ Fin 3} (hf : univ.map f ≠ univ)
    (z : Fin (F.completion (isSuccPrelimit_blockStage (ξ + 1))).card)
    (hz : ((F.completion (isSuccPrelimit_blockStage (ξ + 1))).toCellScheme.scope z :
      Set (Fin 3)) ⊆ Set.range f) :
    z ∈ Set.range fun d ↦ (F.embed d).castSucc := by
  have huniv {C : Finset (Fin 3)} (hC : C = univ) (hCf : (C : Set (Fin 3)) ⊆ Set.range f) :
      False := by
    subst hC
    refine hf (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨y, hy⟩ := hCf (mem_coe.mpr (mem_univ x))
    exact mem_map.mpr ⟨y, mem_univ _, hy⟩
  induction z using Fin.lastCases with
  | last => exact (huniv (congrArg Prod.fst F.gradedIndex_completion_last) hz).elim
  | cast z =>
    have hs := congrArg Prod.fst (F.gradedIndex_completion_castSucc z)
    obtain ⟨a, rfl⟩ := F.mem_range_embed z fun he ↦ huniv (hs.trans he) hz
    exact ⟨a, rfl⟩

private theorem cellMap_completion_eq {f : Fin 2 ↪ Fin 3} (hf : univ.map f ≠ univ)
    {k : Fin ((F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.comap f).card}
    {i : Fin (J.amalgam.toScheme.comap f).card} (hik : (i : ℕ) = k) :
    (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.cellMap f k =
      (F.embed (J.amalgam.toScheme.cellMap f i)).castSucc := by
  refine Scheme.cellMap_eq_of_strictMono_of_mem_range (S := J.amalgam.toScheme)
    (T := (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme)
    (φ := fun d ↦ (F.embed d).castSucc) f ?_ ?_ (F.mem_range_old_completion hf) hik
  · exact Fin.strictMono_castSucc.comp F.embed.strictMono
  · intro d
    exact (congrArg Prod.fst (F.gradedIndex_completion_castSucc _)).trans (F.scope_embed d)

theorem cellMap_completion_left
    {k : Fin ((F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.comap
      Fin.castSuccEmb).card} {z : Fin J.left.card} (hkz : (k : ℕ) = z) :
    (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.cellMap Fin.castSuccEmb k =
      (F.embed (StageType.faceCell J.restrictFace_left z)).castSucc :=
  F.cellMap_completion_eq Coatom.univ_map_left_ne (i := Fin.cast
    (congrArg Scheme.card (StageType.comap_toScheme_of_restrictFace J.restrictFace_left)).symm z)
    hkz.symm

theorem cellMap_completion_right
    {k : Fin ((F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.comap
      (extendByLast Fin.castSuccEmb)).card} {z : Fin J.right.card} (hkz : (k : ℕ) = z) :
    (F.completion (isSuccPrelimit_blockStage (ξ + 1))).toScheme.cellMap
        (extendByLast Fin.castSuccEmb) k =
      (F.embed (StageType.faceCell J.restrictFace_right z)).castSucc :=
  F.cellMap_completion_eq Coatom.univ_map_right_ne (i := Fin.cast
    (congrArg Scheme.card (StageType.comap_toScheme_of_restrictFace J.restrictFace_right)).symm z)
    hkz.symm

end CompletionBelowFullGrade

namespace Seed

variable {ξ : Ordinal.{u}} {J : Seed.{u} (blockStage (ξ + 1)) 1} {c : J.DonorCap}

variable (J c) in
/-- **The donor coface**: the completion of the donor completion at `λ_{ξ+1}`. -/
noncomputable abbrev donorApex (hc : J.DonorHyp c) : StageType.{u} (blockStage (ξ + 1)) (1 + 2) :=
  (J.donorCompletion c hc).completion (isSuccPrelimit_blockStage (ξ + 1))

/-- **Stable recovery of the donor.**  For a seed with coatom types `T` and `D` at `λ_{ξ+1}`
satisfying `Seed.DonorHyp`, the cap labelled `⊤` in `T`, the labels of `T` in the bottom class with
dead bottom cells, and `γ` below the replaced marker label, the donor coface is a stable recovery
scheme for `T`, `Fin.castSuccEmb`, the donor `D`, and `γ`. -/
theorem isStableRecoveryScheme_donorApex (hc : J.DonorHyp c)
    (htop : J.left.label c.cap = ⊤) (hcl : c.InClass J.left.label)
    (hdead : ∀ z ∈ c.botCells, J.left.rows.row z ⟨z, CellScheme.mem_below_gradedIndex _ z⟩ = ⊥)
    {γ : Ordinal.{u}} (hγ : (γ : Label.{u}) < visibilityReplace 2 c.R (J.left.label c.marker)) :
    J.left.IsStableRecoveryScheme Fin.castSuccEmb J.right γ (J.donorApex c hc).toScheme := by
  have hα := isSuccPrelimit_blockStage (ξ + 1)
  have hfL : restrictFace Fin.castSuccEmb (J.donorApex c hc) = some J.left :=
    (J.donorCompletion c hc).restrictFace_left_completion hα
  have hfR : restrictFace (extendByLast Fin.castSuccEmb) (J.donorApex c hc) = some J.right :=
    (J.donorCompletion c hc).restrictFace_right_completion hα
  refine ⟨⟨(J.donorApex c hc).reduce (isSuccPrelimit_blockStage ξ),
    reduce_mem_cofaces _ ⟨(J.donorCompletion c hc).isLegal_completion hα, hfL⟩, rfl⟩,
    fun Q' hQ' hQ'f ↦ ?_⟩
  obtain ⟨Qs, Ql, Qwf, Qc, Qlaw, Qat⟩ := Q'
  change Qs = _ at hQ'
  subst hQ'
  have hmem : univ.map (extendByLast Fin.castSuccEmb) ∈
      (J.donorApex c hc).toCellScheme.faces := ((restrictFace_eq_some_iff _ _).mp hfR).1
  refine ⟨StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem,
    restrictFace_of_mem (t := ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩) _ hmem,
    (comap_toScheme_of_restrictFace hfR : (J.donorApex c hc).toScheme.comap _ = _),
    fun i j hij ↦ ?_⟩
  have hq : (J.donorLayer c).rows.IsLawful fun e ↦ Ql e.castSucc := by
    have hlow := Scheme.isLowerEmbedding_castSucc (S := J.donorLayer c) 3
      (apexRow (t := (J.donorCompletion c hc).truncate hα)
        (J.donorCompletion c hc).isLegalBelowFullGrade)
      (J.donorCompletion c hc).isLegalBelowFullGrade.not_le
    have hcr : CellScheme.Rows.comap (J.donorApex c hc).rows hlow = (J.donorLayer c).rows :=
      Scheme.comap_rows_castSucc (h := (J.donorCompletion c hc).isLegalBelowFullGrade.not_le)
    have h := Qlaw.comap hlow
    rw [hcr] at h
    exact h
  have hpriv (z : Fin J.left.card) : Ql (Fin.castAdd _ (J.privCell z)).castSucc =
      J.left.label z := by
    obtain ⟨k, hkz, hlab, -⟩ := exists_cellMap_of_restrictFace_eq hQ'f z
    rw [← hlab]
    change _ = Ql (((J.donorCompletion c hc).completion
      (isSuccPrelimit_blockStage (ξ + 1))).toScheme.cellMap Fin.castSuccEmb k)
    rw [(J.donorCompletion c hc).cellMap_completion_left hkz]
    rfl
  have hlab : (StageType.comap ⟨_, Ql, Qwf, Qc, Qlaw, Qat⟩ _ hmem).label i =
      Ql (Fin.castAdd _ (J.donCell j)).castSucc := by
    change Ql (((J.donorCompletion c hc).completion
      (isSuccPrelimit_blockStage (ξ + 1))).toScheme.cellMap (extendByLast Fin.castSuccEmb) i) = _
    rw [(J.donorCompletion c hc).cellMap_completion_right hij]
    rfl
  rw [hlab]
  have hcorr := isCorrect_of_isLawful_donorLayer hc.cap_grade hdead hq
    ((hpriv c.cap).trans htop)
    fun z ↦ (iff_of_eq (congrArg (· = ⊥) (hpriv z))).trans (hcl z)
  rcases hc.botTop j with hj | hj
  · have h0 := eq_bot_of_isCorrectD hcorr hj
    change min (Ql (Fin.castAdd _ (J.donCell j)).castSucc)
      (Ql (Fin.castAdd _ (J.privCell c.cap)).castSucc) = ⊥ at h0
    rw [hpriv, htop, min_top_right] at h0
    refine ⟨fun _ ↦ h0.trans hj.symm, fun htj ↦ ?_⟩
    rw [hj] at htj
    exact absurd htj bot_ne_top
  · refine ⟨fun hne ↦ absurd hj hne, fun _ ↦ ?_⟩
    have hle := le_of_isCorrectD hcorr hj
    unfold DonorCap.value at hle
    change min (visibilityReplace 2 c.R (Ql (Fin.castAdd _ (J.privCell c.marker)).castSucc))
      (Ql (Fin.castAdd _ (J.privCell c.cap)).castSucc) ≤
        Ql (Fin.castAdd _ (J.donCell j)).castSucc at hle
    rw [hpriv, hpriv, htop, min_top_right] at hle
    exact hγ.trans_le hle

end Seed

/-! ### Instance -/

namespace GatedExtensionCounterexample

variable (ξ : Ordinal.{u})

theorem donorHyp_P (R : ℕ) (hR : R < 2) :
    (seedP (blockStage (ξ + 1))).DonorHyp (capDonorP (blockStage (ξ + 1)) R hR) where
  legalT := isLegal_P _
  legalD := isLegal_P _
  cap_grade := rfl
  dead := hasDeadLowCells_P _
  botTop := by
    change ∀ z : Fin 5, labelling ⊤ ⊤ z = ⊥ ∨ labelling ⊤ ⊤ z = ⊤
    intro z
    fin_cases z <;> simp [labelling]

/-- **Stable recovery of the donor at `P`** (`D = T = P`, over the canonical lower layer), at every
`γ`. -/
theorem isStableRecoveryScheme_donorApex_P (R : ℕ) (hR : R < 2) (γ : Ordinal.{u}) :
    (seedP (blockStage (ξ + 1))).left.IsStableRecoveryScheme Fin.castSuccEmb
      (seedP (blockStage (ξ + 1))).right γ
      (Seed.donorApex (seedP (blockStage (ξ + 1))) (capDonorP (blockStage (ξ + 1)) R hR)
        (donorHyp_P ξ R hR)).toScheme :=
  Seed.isStableRecoveryScheme_donorApex _ rfl
    (by
      change ∀ z : Fin 5, labelling ⊤ ⊤ z = ⊥ ↔ z = 0 ∨ z = 1 ∨ z = 2
      intro z
      fin_cases z <;> simp [labelling])
    (by rintro z (rfl | rfl | rfl) <;> exact hasDeadLowCells_P _ _ rfl)
    (by
      change (γ : Label.{u}) < visibilityReplace 2 R ⊤
      rw [visibilityReplace_top]
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))

end GatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDonorInstance
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryDonorApex

/-!
# A donor other than the input: the coupled-gate type with the private type `P`

Roadmap, Layer 3, 3.3 (the (R4) cap) and Layer 4 (stable recovery schemes); an instance of
`VaughtConjecture.Continuation.StableRecoveryDonorApex` with `D ≠ T`.

**The common face.**  The coupled-gate type `T` (`CoupledGatedExtensionCounterexample.P`) and the
private type `D` (`GatedExtensionCounterexample.P`) have the same face along `Fin.castSuccEmb`
(`DonorPair.restrictFace_eq`): both faces are the face of the scheme `DonorPair.S0` with one dead
cell of graded index `({0}, 1)`, whose cell is the cell `0` of either type
(`Scheme.comap_eq_of_strictMono`), labelled `⊥` in both.

**The seed** `DonorPair.seedTD α hα` of `T` and `D` over that face, and the donor data
`DonorPair.capTD R hR`: cap the full cell `4` of `T`, marker its cell `z₂ = 3` (labelled `⊤`),
references `0`, bottom class `{0, 1}`.

* `DonorPair.isLegalBelowFullGrade_donorLayer_TD`: the admitted layer with the donor `D` is legal
  below the full grade.
* `DonorPair.isStableRecoveryScheme_donorApex_TD`: at every block stage `λ_{ξ+1}` and every `γ`, the
  donor coface is a stable recovery scheme for `T`, `Fin.castSuccEmb`, the donor `D` and `γ`.
* `DonorPair.left_ne_right`: the two coatom types are different (`T` has a cell of grade `1`
  labelled `1`; `D` has none).

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace DonorPair

/-- The cells of the common face: one cell of graded index `({0}, 1)` on two points. -/
def cells0 : CellScheme (Fin 1) (Fin 2) :=
  ⟨univ, Geometry.intervalPlan univ, fun _ ↦ {0}, fun _ ↦ 1⟩

/-- The scheme of the common face, on two points: one cell reading itself at `⊥`. -/
noncomputable def S0 : Scheme.{u} 2 := ⟨1, cells0, ⟨fun _ _ ↦ ⊥⟩⟩

theorem fin_S0 (a : Fin S0.{u}.card) : (a : ℕ) = 0 := by
  have := a.2
  change (a : ℕ) < 1 at this
  omega

/-! ### The coupled-gate type -/

section T

variable (α : Ordinal.{u}) (hα : 1 < α)

private theorem cellScope_T :
    ∀ z : Fin 5, z ≠ 0 → (1 : Fin 2) ∈ CoupledGatedExtensionCounterexample.cellScope z := by
  decide

private theorem eq_zero_T {z : Fin (CoupledGatedExtensionCounterexample.P α hα).card}
    (hz : ((CoupledGatedExtensionCounterexample.P α hα).toCellScheme.scope z : Set (Fin 2)) ⊆
      Set.range (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) :
    z = ((0 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card) := by
  by_contra h0
  have h1 : (1 : Fin 2) ∈ (CoupledGatedExtensionCounterexample.P α hα).toCellScheme.scope z :=
    cellScope_T z h0
  obtain ⟨y, hy⟩ := hz (mem_coe.mpr h1)
  have : (y : ℕ) = 1 := congrArg Fin.val hy
  omega

private theorem isLowerEmbedding_T :
    S0.{u}.toCellScheme.IsLowerEmbedding (CoupledGatedExtensionCounterexample.P α hα).toCellScheme
      (fun _ ↦ ((0 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card)) where
  injective a b _ := Fin.ext ((fin_S0 a).trans (fin_S0 b).symm)
  grade_eq _ := rfl
  le_iff _ _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  mem_range _ d hd := by
    refine ⟨⟨0, by change 0 < 1; omega⟩, (eq_zero_T α hα (z := d) fun x hx ↦ ?_).symm⟩
    have hsub : (CoupledGatedExtensionCounterexample.P α hα).toCellScheme.scope d ⊆ {0} := hd.1
    obtain rfl := mem_singleton.mp (hsub (mem_coe.mp hx))
    exact ⟨0, rfl⟩

private theorem comap_T :
    (CoupledGatedExtensionCounterexample.P α hα).toScheme.comap Fin.castSuccEmb =
      S0.{u}.comap Fin.castSuccEmb :=
  Scheme.comap_eq_of_strictMono (S := S0)
    (φ := fun _ ↦ ((0 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card))
    Fin.castSuccEmb (fun a b h ↦ absurd h (by rw [Fin.lt_def, fin_S0 a, fin_S0 b]; omega))
    (isLowerEmbedding_T α hα) (fun _ ↦ rfl) (by ext s t; rfl) rfl rfl
    fun z hz ↦ ⟨⟨0, by change 0 < 1; omega⟩, (eq_zero_T α hα hz).symm⟩

end T

/-! ### The private type -/

section D

variable (α : Ordinal.{u})

private theorem cellScope_D :
    ∀ z : Fin 5, z ≠ 0 → (1 : Fin 2) ∈ GatedExtensionCounterexample.cellScope z := by
  decide

private theorem eq_zero_D {z : Fin (GatedExtensionCounterexample.P α).card}
    (hz : ((GatedExtensionCounterexample.P α).toCellScheme.scope z : Set (Fin 2)) ⊆
      Set.range (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) :
    z = ((0 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card) := by
  by_contra h0
  have h1 : (1 : Fin 2) ∈ (GatedExtensionCounterexample.P α).toCellScheme.scope z :=
    cellScope_D z h0
  obtain ⟨y, hy⟩ := hz (mem_coe.mpr h1)
  have : (y : ℕ) = 1 := congrArg Fin.val hy
  omega

private theorem isLowerEmbedding_D :
    S0.{u}.toCellScheme.IsLowerEmbedding (GatedExtensionCounterexample.P α).toCellScheme
      (fun _ ↦ ((0 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card)) where
  injective a b _ := Fin.ext ((fin_S0 a).trans (fin_S0 b).symm)
  grade_eq _ := rfl
  le_iff _ _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  mem_range _ d hd := by
    refine ⟨⟨0, by change 0 < 1; omega⟩, (eq_zero_D α (z := d) fun x hx ↦ ?_).symm⟩
    have hsub : (GatedExtensionCounterexample.P α).toCellScheme.scope d ⊆ {0} := hd.1
    obtain rfl := mem_singleton.mp (hsub (mem_coe.mp hx))
    exact ⟨0, rfl⟩

private theorem comap_D :
    (GatedExtensionCounterexample.P α).toScheme.comap Fin.castSuccEmb =
      S0.{u}.comap Fin.castSuccEmb :=
  Scheme.comap_eq_of_strictMono (S := S0)
    (φ := fun _ ↦ ((0 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card))
    Fin.castSuccEmb (fun a b h ↦ absurd h (by rw [Fin.lt_def, fin_S0 a, fin_S0 b]; omega))
    (isLowerEmbedding_D α) (fun _ ↦ rfl) (by ext s t; rfl) rfl rfl
    fun z hz ↦ ⟨⟨0, by change 0 < 1; omega⟩, (eq_zero_D α hz).symm⟩

end D

/-! ### The common face and the seed -/

variable (α : Ordinal.{u}) (hα : 1 < α)

/-- **The common face**: the faces of `T` and `D` along `Fin.castSuccEmb` are equal. -/
theorem restrictFace_eq :
    StageType.restrictFace Fin.castSuccEmb (GatedExtensionCounterexample.P α) =
      some ((CoupledGatedExtensionCounterexample.P α hα).comap Fin.castSuccEmb
        (CoupledGatedExtensionCounterexample.mem_faces_castSuccEmb α hα)) := by
  rw [restrictFace_of_mem _ _ (GatedExtensionCounterexample.mem_faces_castSuccEmb α)]
  refine congrArg some (StageType.ext ((comap_D α).trans (comap_T α hα).symm) fun i j _ ↦ ?_)
  rw [comap_label, comap_label,
    eq_zero_D α (Scheme.mem_visibleCells.mp (Scheme.cellMap_mem _ _ i)),
    eq_zero_T α hα (Scheme.mem_visibleCells.mp (Scheme.cellMap_mem _ _ j))]
  rfl

/-- **The seed of the coupled-gate type `T` and the private type `D`** over their common face. -/
noncomputable abbrev seedTD : Seed.{u} α 1 :=
  Seed.ofCoatoms (CoupledGatedExtensionCounterexample.isLegal_P α hα)
    (GatedExtensionCounterexample.isLegal_P α)
    (restrictFace_of_mem _ _ (CoupledGatedExtensionCounterexample.mem_faces_castSuccEmb α hα))
    (restrictFace_eq α hα)

/-- **The two coatom types differ**: `T` has a cell labelled `1`, every label of `D` is `⊥` or
`⊤`. -/
theorem left_ne_right : (seedTD α hα).left ≠ (seedTD α hα).right := by
  intro h'
  change CoupledGatedExtensionCounterexample.P α hα = GatedExtensionCounterexample.P α at h'
  have hbt : ∀ z, (CoupledGatedExtensionCounterexample.P α hα).label z = ⊥ ∨
      (CoupledGatedExtensionCounterexample.P α hα).label z = ⊤ := by
    rw [h']
    change ∀ z : Fin 5, GatedExtensionCounterexample.labelling ⊤ ⊤ z = ⊥ ∨
      GatedExtensionCounterexample.labelling ⊤ ⊤ z = ⊤
    intro z
    fin_cases z <;> simp [GatedExtensionCounterexample.labelling]
  exact (CoupledGatedExtensionCounterexample.not_botTop_P α hα).1 hbt

/-- **The donor data**: cap the full cell `4` of `T`, marker its cell `z₂ = 3` (labelled `⊤`),
references `0`, bottom class `{0, 1}`. -/
def capTD (R : ℕ) (hR : R < 2) : (seedTD α hα).DonorCap where
  cap := ((4 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card)
  marker := ((3 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card)
  R := R
  R_lt_two := hR
  ref _ := ((0 : Fin 5) : Fin (CoupledGatedExtensionCounterexample.P α hα).card)
  botCells := ({0, 1} : Set (Fin 5))

/-- The hypotheses of the donor completion hold at the pair. -/
theorem donorHyp_TD (R : ℕ) (hR : R < 2) : (seedTD α hα).DonorHyp (capTD α hα R hR) where
  legalT := CoupledGatedExtensionCounterexample.isLegal_P α hα
  legalD := GatedExtensionCounterexample.isLegal_P α
  cap_grade := rfl
  dead := GatedExtensionCounterexample.hasDeadLowCells_P α
  botTop := by
    change ∀ z : Fin 5, GatedExtensionCounterexample.labelling ⊤ ⊤ z = ⊥ ∨
      GatedExtensionCounterexample.labelling ⊤ ⊤ z = ⊤
    intro z
    fin_cases z <;> simp [GatedExtensionCounterexample.labelling]

/-- **The admitted layer with the donor `D ≠ T` is legal below the full grade.** -/
theorem isLegalBelowFullGrade_donorLayer_TD (R : ℕ) (hR : R < 2) :
    ((seedTD α hα).donorLayer (capTD α hα R hR)).IsLegalBelowFullGrade :=
  have hc := donorHyp_TD α hα R hR
  Seed.isLegalBelowFullGrade_donorLayer hc.legalT hc.legalD hc.cap_grade hc.dead hc.botTop
    (StageType.hasFullRaiseFrom_of_bot_top hc.cap_grade hc.botTop _)

private theorem one_lt_blockStage' (ξ : Ordinal.{u}) : 1 < blockStage ξ :=
  Ordinal.one_lt_omega0.trans_le (omega0_le_blockStage ξ)

/-- **Stable recovery of the donor `D ≠ T`**, at every block stage `λ_{ξ+1}` and every `γ`. -/
theorem isStableRecoveryScheme_donorApex_TD (ξ : Ordinal.{u}) (R : ℕ) (hR : R < 2)
    (γ : Ordinal.{u}) :
    (seedTD (blockStage (ξ + 1)) (one_lt_blockStage' _)).left.IsStableRecoveryScheme
      Fin.castSuccEmb (seedTD (blockStage (ξ + 1)) (one_lt_blockStage' _)).right γ
      (Seed.donorApex (seedTD (blockStage (ξ + 1)) (one_lt_blockStage' _))
        (capTD _ (one_lt_blockStage' _) R hR)
        (donorHyp_TD _ (one_lt_blockStage' _) R hR)).toScheme :=
  Seed.isStableRecoveryScheme_donorApex _ rfl
    (by
      change ∀ z : Fin 5, CoupledGatedExtensionCounterexample.lab 1 ⊤ ⊤ z = ⊥ ↔ z = 0 ∨ z = 1
      intro z
      fin_cases z <;> simp [CoupledGatedExtensionCounterexample.lab])
    (by rintro z (rfl | rfl) <;> rfl)
    (by
      change (γ : Label.{u}) < visibilityReplace 2 R ⊤
      rw [visibilityReplace_top]
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))

end DonorPair

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDonorBlock
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryDonorInstance
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells

/-!
# Marked caps with a donor whose cells are labelled in a block

Roadmap, Layer 3, 3.1, (R6) and 3.3 (the (R4) cap); the admitted layer with a donor of
`VaughtConjecture.Continuation.StableRecoveryDonorMarked`, now with cells of `D` labelled in a block
(the requests `F`) and live cells of grade `1` in `D`.

Here the cells of grade `1` of `T` are dead (`StageType.HasDeadLowCells`), and those of `D` need not
be.  The lift at grade `1` is taken from the coatom of `D` (with the copy on `D` prescribed), and
the copy on `T` is assembled to it; the deadness of `T` makes the two agree at grade `1`.

**Exactness** (`Seed.DonorCap.DonorExact c sT sD`): the copy `sD` reads every cell of `D`
labelled in a block as the visibility replacement at the offset `1` of its reference under `sT`,
under the cap `sT b`.

**The two hypotheses on `D`.**

* `Seed.DonorCap.HasRaiseFromD c` (the raise): every lawful `sT` has a lawful `sD`, `⊥` at the
  cells of `D` labelled `⊥`, at least the marker value of `sT` at those labelled `⊤`, and exact.
* `Seed.DonorCap.HasExactLiftD c` (the capped exact lift): for every cap `h` (self-visible at `2`,
  positive), every lawful `sT` with marker value at most `h` and cap above `h`, every lawful `eT`
  agreeing with `sT` capped at `h`, and every lawful `eD` exact for `eT`, some lawful `sD` agrees
  with `eD` capped at `h` and is exact for `sT`.  The agreement with the entry `eD` is part of the
  statement: an exact `sD` alone would not keep the observation of the entry at `h`.  With the
  marker at the cap the hypothesis holds vacuously (`Seed.hasExactLiftD_of_marker_eq_cap`): the
  marker value is then the cap value.

**Results.**

* `Seed.isLegalBelowFullGrade_donorLayer_block`: for `T` and `D` legal, the cap of grade `2`, `T`
  with dead cells of grade `1`, the raise and the capped exact lift, the admitted layer with a donor
  is legal below the full grade.  The fills from the coatom of `T`: the raise when the prescription
  is in the bottom class with its marker value above `h`; the capped exact lift when its marker
  value is at most `h` and its cap above `h`; the copy of the entry on `D` otherwise.
* Instance with a live cell labelled in a block
  (`DonorPair.isLegalBelowFullGrade_donorLayer_DT`): `T` the private type `P` (dead cells of grade
  `1`) and `D` the coupled-gate type (its cell `z₁` of grade `1` labelled `1`), cap and marker the
  full cell `4` of `T`, the reference of every cell the cap.  The raise is the constant labelling
  `⊥, ⊥, ⊤, ⊤, ⊤` of `D` (`DonorPair.isLawful_lab_top`).
* **No recovery of the block label there** (`DonorPair.donCell_ne_one_DT`): every correct state with
  the cap `⊤` reads the copy of `z₁` other than `1`, because a reference on a type with dead cells
  of grade `1` is `⊥` or self-visible at `2`, and its replacement at the offset `1` is never `1`.
  Reading a label `μ + 1` back needs a reference of grade `1` that is not dead.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {c : I.DonorCap}

private theorem hxyB : (Fin.last 2 : Fin 3) ≠ Fin.castSucc (Fin.last 1) := by decide
private theorem hxB : (Fin.last 2 : Fin 3) ≠ 0 := by decide
private theorem hyB : (Fin.castSucc (Fin.last 1) : Fin 3) ≠ 0 := by decide

/-- **Exactness**: `sD` reads every cell of `D` labelled in a block as the replacement at the
offset `1` of its reference under `sT`, under the cap `sT b`. -/
def DonorCap.DonorExact (c : I.DonorCap) (sT : Fin I.left.card → Label.{u})
    (sD : Fin I.right.card → Label.{u}) : Prop :=
  ∀ f, I.right.label f ≠ ⊥ → I.right.label f ≠ ⊤ →
    min (sD f) (sT c.cap) = min (visibilityReplace 2 1 (sT (c.ref f))) (sT c.cap)

/-- **The raise from `T` into `D`** with exactness and the marker value. -/
def DonorCap.HasRaiseFromD (c : I.DonorCap) : Prop :=
  ∀ sT : Fin I.left.card → Label.{u}, I.left.rows.IsLawful sT → ∃ sD : Fin I.right.card → Label.{u},
    I.right.rows.IsLawful sD ∧ (∀ z, I.right.label z = ⊥ → sD z = ⊥) ∧
      (∀ y, I.right.label y = ⊤ → c.value sT ≤ sD y) ∧ c.DonorExact sT sD

/-- **The capped exact lift into `D`**. -/
def DonorCap.HasExactLiftD (c : I.DonorCap) : Prop :=
  ∀ h : Label.{u}, IsSelfVisible 2 h → ⊥ < h →
    ∀ sT eT : Fin I.left.card → Label.{u}, I.left.rows.IsLawful sT → I.left.rows.IsLawful eT →
      (∀ z, min (sT z) h = min (eT z) h) → c.value sT ≤ h → h < sT c.cap →
      ∀ eD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful eD → c.DonorExact eT eD →
        ∃ sD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful sD ∧
          (∀ z, min (sD z) h = min (eD z) h) ∧ c.DonorExact sT sD

/-- **With the marker at the cap, the capped exact lift holds vacuously**: for a lawful `sT` the
marker value is the cap value (self-visible at `2`). -/
theorem hasExactLiftD_of_marker_eq_cap (hb : I.left.toCellScheme.grade c.cap = 2)
    (hm : c.marker = c.cap) : c.HasExactLiftD := by
  intro h _ _ sT _ hsT _ _ hval hcap
  have hvs : IsSelfVisible 2 (sT c.cap) := hb ▸ hsT.orderly c.cap
  have : c.value sT = sT c.cap := by
    unfold DonorCap.value
    rw [hm, hvs.visibilityReplace_eq, min_self]
  exact absurd (hval.trans_lt hcap) (by rw [this]; exact lt_irrefl _)

/-! ### Requests with block labels -/

theorem ref_donCell (f : Fin I.right.card) :
    (I.requestsD c).ref (I.donCell f) = I.privCell (c.ref f) := by
  classical
  have he : ∃ i, I.donCell i = I.donCell f := ⟨f, rfl⟩
  change (if h : ∃ i, I.donCell i = I.donCell f then I.privCell (c.ref h.choose)
    else I.donCell f) = _
  rw [dite_eq_left he]
  exact congrArg (fun i ↦ I.privCell (c.ref i))
    (faceCell_castAdd_injective I.restrictFace_right he.choose_spec)

/-- **Correctness with a donor**: `⊥` at the copies of the cells labelled `⊥`, exact at those
labelled in a block, and at least the marker value at those labelled `⊤`, under the cap. -/
theorem isCorrect_requestsD_block {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hZ : ∀ z, I.right.label z = ⊥ → min (g (I.donCell z)) (g (I.privCell c.cap)) = ⊥)
    (hF : c.DonorExact (fun z ↦ g (I.privCell z)) fun z ↦ g (I.donCell z))
    (hT : ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ g (I.privCell z)) ≤ g (I.donCell y)) :
    (I.requestsD c).IsCorrect g where
  eq_bot := by
    rintro _ ⟨z, hz, rfl⟩
    exact hZ z hz
  eq_refValue := by
    rintro _ ⟨f, ⟨h1, h2⟩, rfl⟩
    change _ = min (visibilityReplace 2 1 (g ((I.requestsD c).ref (I.donCell f))))
      (g (I.privCell c.cap))
    rw [ref_donCell]
    exact hF f h1 h2
  markerValue_le := by
    rintro _ ⟨y, hy, rfl⟩
    exact le_min (hT y hy) (DonorCap.value_le_cap (c := c) fun z ↦ g (I.privCell z))

theorem donorExact_of_isCorrect {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hc : (I.requestsD c).IsCorrect g) :
    c.DonorExact (fun z ↦ g (I.privCell z)) fun z ↦ g (I.donCell z) := by
  intro f h1 h2
  have := hc.eq_refValue _ ⟨f, ⟨h1, h2⟩, rfl⟩
  change _ = min (visibilityReplace 2 1 (g ((I.requestsD c).ref (I.donCell f))))
    (g (I.privCell c.cap)) at this
  rw [ref_donCell] at this
  exact this

/-- The admission of a lawful state whose copies satisfy the requests in the bottom class. -/
theorem admD_orbitCode_block {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (h4 : c.InClass (fun z ↦ g (I.privCell z)) →
      (∀ z, I.right.label z = ⊥ → min (g (I.donCell z)) (g (I.privCell c.cap)) = ⊥) ∧
        c.DonorExact (fun z ↦ g (I.privCell z)) (fun z ↦ g (I.donCell z)) ∧
          ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ g (I.privCell z)) ≤ g (I.donCell y)) :
    I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) g)) := by
  by_cases hcl : c.InClass fun z ↦ g (I.privCell z)
  · obtain ⟨hZ, hF, hT⟩ := h4 hcl
    exact admD_orbitCode (isCorrect_requestsD_block hZ hF hT).admits
  · exact admD_orbitCode (admD_of_not hcl)

/-! ### Copies and dead cells -/

/-- A lawful labelling of a coatom type is the copy of a labelling of the lower layer lawful below
that coatom. -/
theorem exists_coatom_labelling {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) {y : Fin 3} (hfy : univ.map f = univ.erase y)
    {s : Fin E.card → Label.{u}} (hs : E.rows.IsLawful s) :
    ∃ v : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase y, 2) (fun d ↦ v d) ∧
        ∀ i, v (Fin.castAdd _ (StageType.faceCell hE i)) = s i := by
  classical
  set v : Fin I.lowerFieldLayer.card → Label.{u} := fun e ↦
    if he : ∃ i, e = Fin.castAdd _ (StageType.faceCell hE i) then s he.choose else ⊥ with hvdef
  have hv (i : Fin E.card) : v (Fin.castAdd _ (StageType.faceCell hE i)) = s i := by
    have he : ∃ j, (Fin.castAdd _ (StageType.faceCell hE i) : Fin I.lowerFieldLayer.card) =
        Fin.castAdd _ (StageType.faceCell hE j) := ⟨i, rfl⟩
    rw [hvdef]
    exact (dite_eq_left he).trans
      (congrArg s (faceCell_castAdd_injective hE he.choose_spec).symm)
  refine ⟨v, (isLawfulBelow_coatom_iff hE hfy 2).mpr ?_, hv⟩
  convert hs.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 1
  exact funext fun i ↦ hv i.1

/-- A labelling lawful below `(univ, 1)` is `⊥` at the copies of the dead cells of `T`. -/
theorem eq_bot_privCell_of_dead (hd : I.left.HasDeadLowCells)
    {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) fun d ↦ v d) {z : Fin I.left.card}
    (hz : I.left.toCellScheme.grade z = 1) : v (I.privCell z) = ⊥ :=
  (isLawfulBelow_privOf_one hv).eq_bot_of_row_self (w := fun i ↦ v (I.privCell i))
    ⟨subset_univ _, hz.le⟩ (hd z hz)

theorem donCell_mem_below' (z : Fin I.right.card) :
    I.donCell z ∈
      I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2) :=
  donCell_mem_below z

/-! ### The provisions -/

/-- **The lift provision at a positive cap from the coatom of `T`**, with block labels. -/
theorem capProvisionB_left (hdT : I.left.HasDeadLowCells) (hraise : c.HasRaiseFromD)
    (hexact : c.HasExactLiftD) {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsT := isLawful_privOf hf
  have heT := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have heD := isLawful_donOf (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hagT (z : Fin I.left.card) : min (f (I.privCell z)) h = min (a (I.privCell z)) h :=
    hfa _ (privCell_mem_below z)
  have hm := DonorCap.min_value_eq (c := c) hh hagT
  have hvR (z : Fin I.left.card) :
      min (visibilityReplace 2 1 (f (I.privCell z))) h =
        min (visibilityReplace 2 1 (a (I.privCell z))) h :=
    Label.min_visibilityReplace_two_eq hh (by omega) (hagT z)
  -- the copy on `D`
  obtain ⟨sD, hsD, hsDa, hsDT⟩ : ∃ sD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful sD ∧
      (∀ i, min (sD i) h = min (a (I.donCell i)) h) ∧
      (c.InClass (fun z ↦ f (I.privCell z)) →
        (∀ z, I.right.label z = ⊥ → min (sD z) (f (I.privCell c.cap)) = ⊥) ∧
          c.DonorExact (fun z ↦ f (I.privCell z)) sD ∧
            ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ f (I.privCell z)) ≤ sD y) := by
    by_cases hc : c.InClass (fun z ↦ f (I.privCell z)) ∧
        h < c.value (fun z ↦ f (I.privCell z))
    · -- the raise
      have hclE := hc.1.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      have hma : h ≤ c.value (fun z ↦ a (I.privCell z)) := by
        have e1 := hm
        rw [min_eq_right hc.2.le] at e1
        exact min_eq_right_iff.mp e1.symm
      have hcapE : h ≤ a (I.privCell c.cap) := hma.trans (DonorCap.value_le_cap _)
      have hcapS : h ≤ f (I.privCell c.cap) := hc.2.le.trans (DonorCap.value_le_cap _)
      obtain ⟨sD, hsD, hZ, hTT, hFF⟩ := hraise _ hsT
      refine ⟨sD, hsD, fun i ↦ ?_, fun _ ↦ ⟨fun z hz ↦ by rw [hZ z hz, min_bot_left], hFF,
        hTT⟩⟩
      by_cases hi0 : I.right.label i = ⊥
      · have h0 := eq_bot_of_isCorrectD hcorr hi0
        have hai : a (I.donCell i) = ⊥ := by
          rcases min_eq_bot.mp h0 with h' | h'
          · exact h'
          · exact absurd h' (ne_bot_of_gt (hbh.trans_le hcapE))
        rw [hZ i hi0, hai]
      by_cases hiT : I.right.label i = ⊤
      · have h1 : h ≤ sD i := hc.2.le.trans (hTT i hiT)
        have h2 : h ≤ a (I.donCell i) := hma.trans (le_of_isCorrectD hcorr hiT)
        rw [min_eq_right h1, min_eq_right h2]
      · have hE := donorExact_of_isCorrect hcorr i hi0 hiT
        calc min (sD i) h = min (min (sD i) (f (I.privCell c.cap))) h := by
              rw [min_assoc, min_eq_right hcapS]
          _ = min (min (visibilityReplace 2 1 (f (I.privCell (c.ref i))))
              (f (I.privCell c.cap))) h := by rw [hFF i hi0 hiT]
          _ = min (visibilityReplace 2 1 (f (I.privCell (c.ref i)))) h := by
              rw [min_assoc, min_eq_right hcapS]
          _ = min (visibilityReplace 2 1 (a (I.privCell (c.ref i)))) h := hvR _
          _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref i))))
              (a (I.privCell c.cap))) h := by rw [min_assoc, min_eq_right hcapE]
          _ = min (min (a (I.donCell i)) (a (I.privCell c.cap))) h := by rw [hE]
          _ = min (a (I.donCell i)) h := by rw [min_assoc, min_eq_right hcapE]
    by_cases hc2 : c.InClass (fun z ↦ f (I.privCell z)) ∧ h < f (I.privCell c.cap)
    · -- the capped exact lift
      have hle : c.value (fun z ↦ f (I.privCell z)) ≤ h := not_lt.mp fun hlt ↦ hc ⟨hc2.1, hlt⟩
      have hclE := hc2.1.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      obtain ⟨sD, hsD, hsDa, hFF⟩ := hexact h hh hbh _ _ hsT heT hagT hle hc2.2 _ heD
        (donorExact_of_isCorrect hcorr)
      have hcapE : h ≤ a (I.privCell c.cap) := by
        have e := hagT c.cap
        rw [min_eq_right hc2.2.le] at e
        exact min_eq_right_iff.mp e.symm
      refine ⟨sD, hsD, hsDa, fun _ ↦ ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ ?_⟩⟩
      · have h0 := eq_bot_of_isCorrectD hcorr hz
        have hai : a (I.donCell z) = ⊥ := by
          rcases min_eq_bot.mp h0 with h' | h'
          · exact h'
          · exact absurd h' (ne_bot_of_gt (hbh.trans_le hcapE))
        have e := hsDa z
        rw [hai, min_bot_left] at e
        rw [(min_eq_bot.mp e).resolve_right hbh.ne', min_bot_left]
      · calc c.value (fun z ↦ f (I.privCell z))
            = min (c.value (fun z ↦ f (I.privCell z))) h := (min_eq_left hle).symm
          _ = min (c.value fun z ↦ a (I.privCell z)) h := hm
          _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
          _ = min (sD y) h := (hsDa y).symm
          _ ≤ sD y := min_le_left _ _
    · -- the copy of the entry
      refine ⟨fun i ↦ a (I.donCell i), heD, fun _ ↦ rfl, fun hcl ↦ ?_⟩
      have hsle : f (I.privCell c.cap) ≤ h := not_lt.mp fun hlt ↦ hc2 ⟨hcl, hlt⟩
      have hclE := hcl.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      have hsE : f (I.privCell c.cap) ≤ a (I.privCell c.cap) := by
        have e := hagT c.cap
        rw [min_eq_left hsle] at e
        exact e ▸ min_le_left _ _
      refine ⟨fun z hz ↦ le_bot_iff.mp ?_, fun g' h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
      · calc min (a (I.donCell z)) (f (I.privCell c.cap))
            ≤ min (a (I.donCell z)) (a (I.privCell c.cap)) := min_le_min_left _ hsE
          _ = ⊥ := eq_bot_of_isCorrectD hcorr hz
          _ ≤ ⊥ := le_rfl
      · have hE := donorExact_of_isCorrect hcorr g' h1 h2
        calc min (a (I.donCell g')) (f (I.privCell c.cap))
            = min (min (a (I.donCell g')) (a (I.privCell c.cap))) (f (I.privCell c.cap)) := by
              rw [min_assoc, min_eq_right hsE]
          _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g'))))
              (a (I.privCell c.cap))) (f (I.privCell c.cap)) := by rw [hE]
          _ = min (visibilityReplace 2 1 (a (I.privCell (c.ref g')))) (f (I.privCell c.cap)) := by
              rw [min_assoc, min_eq_right hsE]
          _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g')))) h)
              (f (I.privCell c.cap)) := by rw [min_assoc, min_eq_right hsle]
          _ = min (min (visibilityReplace 2 1 (f (I.privCell (c.ref g')))) h)
              (f (I.privCell c.cap)) := by rw [hvR]
          _ = min (visibilityReplace 2 1 (f (I.privCell (c.ref g')))) (f (I.privCell c.cap)) := by
              rw [min_assoc, min_eq_right hsle]
      · have hle := (DonorCap.value_le_cap (c := c) fun z ↦ f (I.privCell z)).trans hsle
        calc c.value (fun z ↦ f (I.privCell z))
            = min (c.value (fun z ↦ f (I.privCell z))) h := (min_eq_left hle).symm
          _ = min (c.value fun z ↦ a (I.privCell z)) h := hm
          _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
          _ ≤ a (I.donCell y) := min_le_left _ _
  -- the lift at grade `1` from the coatom of `D`, with the copy on `D` prescribed
  obtain ⟨v, hv, hvs⟩ := exists_coatom_labelling I.restrictFace_right
    (Coatom.univ_map_right (m := 1)) hsD
  have hva : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below
      (univ.erase (Fin.castSucc (Fin.last 1)), 2), min (v d) h = min (a d) h := by
    intro d hd
    obtain ⟨i, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
      (Coatom.univ_map_right (m := 1)) hd
    rw [hvs]
    exact hsDa i
  obtain ⟨w, hwU, hwV, hwv, hwa⟩ := exists_gradeOne hxyB.symm hyB hxB hh hv ha hva
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      f (I.privCell i) = w (I.privCell i) :=
    (hdT.eq_bot hsT hi).trans (eq_bot_privCell_of_dead hdT hwV hi).symm
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyB.symm hyB hxB I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hdon (z : Fin I.right.card) : g (I.donCell z) = sD z :=
    (hgw _ (.inl (donCell_mem_below z))).trans ((hwv _ (donCell_mem_below z)).trans (hvs z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ ?_, admD_orbitCode_block fun hcl ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hgs z
  · by_cases hb : d ∈ I.lowerFieldLayer.toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2) ∨
        d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)
    · rw [hgw d hb]
      rcases hb with hb | hb
      · rw [hwv d hb]
        exact hva d hb
      · exact hwa d hb
    · obtain ⟨i, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
        (Coatom.univ_map_left (m := 1))
        (((mem_below_three hxyB.symm hyB hxB d).resolve_left fun h' ↦ hb (.inl h')).resolve_left
          fun h' ↦ hb (.inr h'))
      rw [hgs]
      exact hagT i
  · have e : (fun z ↦ g (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hgs
    have e' : (fun z ↦ g (I.donCell z)) = sD := funext hdon
    rw [e] at hcl ⊢
    rw [e']
    obtain ⟨hZ, hFF, hTT⟩ := hsDT hcl
    refine ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ ?_⟩
    · rw [hdon, hgs]
      exact hZ z hz
    · rw [hdon]
      exact hTT y hy

/-- **The lift provision at the cap `⊥` from the coatom of `T`**, with block labels: the raise. -/
theorem botProvisionB_left (hdT : I.left.HasDeadLowCells) (hraise : c.HasRaiseFromD)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsT := isLawful_privOf hf
  obtain ⟨sD, hsD, hZ, hTT, hFF⟩ := hraise _ hsT
  obtain ⟨v, hv, hvs⟩ := exists_coatom_labelling I.restrictFace_right
    (Coatom.univ_map_right (m := 1)) hsD
  obtain ⟨w, hwU, hwV, hwv, -⟩ := exists_gradeOne hxyB.symm hyB hxB (isSelfVisible_bot 2) hv
    (CellScheme.Rows.isLawful_const_bot (R := I.lowerFieldLayer.rows))
    fun _ _ ↦ by rw [min_bot_right, min_bot_right]
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      f (I.privCell i) = w (I.privCell i) :=
    (hdT.eq_bot hsT hi).trans (eq_bot_privCell_of_dead hdT hwV hi).symm
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyB.symm hyB hxB I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hdon (z : Fin I.right.card) : g (I.donCell z) = sD z :=
    (hgw _ (.inl (donCell_mem_below z))).trans ((hwv _ (donCell_mem_below z)).trans (hvs z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, admD_orbitCode_block fun _ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hgs z
  · have e : (fun z ↦ g (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hgs
    have e' : (fun z ↦ g (I.donCell z)) = sD := funext hdon
    rw [e, e']
    refine ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ by rw [hdon]; exact hTT y hy⟩
    rw [hdon, hZ z hz, min_bot_left]

/-- **The lift provision at a positive cap from the coatom of `D`**, with block labels: the copy
on `T` is the lift of `T` from its dead cells of grade `1`, capped at `h` at grade `2`. -/
theorem capProvisionB_right (hT : I.left.IsLegal) (hdT : I.left.HasDeadLowCells)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have heT := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hagD (i : Fin I.right.card) : min (f (I.donCell i)) h = min (a (I.donCell i)) h :=
    hfa _ (donCell_mem_below i)
  obtain ⟨w, hwU, hwV, hwf, hwa⟩ := exists_gradeOne hxyB.symm hyB hxB hh hf ha hfa
  obtain ⟨r, hr, hrp, hra⟩ := StageType.exists_lift_one_two hT (p := fun _ ↦ ⊥)
    (q := fun i ↦ a (I.privCell i)) (CellScheme.Rows.isLawful_const_bot (R := I.left.rows))
    heT hh fun z hz ↦ by
      show min ⊥ h = min (a (I.privCell z)) h
      rw [hdT.eq_bot heT hz]
  have hsT := StageType.isLawful_capTwo hr hh
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      (if I.left.toCellScheme.grade i = 2 then min (r i) h else r i) = w (I.privCell i) := by
    simp only [show I.left.toCellScheme.grade i ≠ 2 by omega, ↓reduceIte]
    exact (hrp i hi).trans (eq_bot_privCell_of_dead hdT hwV hi).symm
  have hsTa (i : Fin I.left.card) :
      min (if I.left.toCellScheme.grade i = 2 then min (r i) h else r i) h =
        min (a (I.privCell i)) h := by
    split_ifs
    · rw [min_assoc, min_self, hra]
    · exact hra i
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyB.symm hyB hxB I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hdon (z : Fin I.right.card) : g (I.donCell z) = f (I.donCell z) :=
    (hgw _ (.inl (donCell_mem_below z))).trans (hwf _ (donCell_mem_below z))
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    fun d _ ↦ ?_, admD_orbitCode_block fun hcl ↦ ?_⟩
  · by_cases hb' : d ∈ I.lowerFieldLayer.toCellScheme.below
        (univ.erase (Fin.castSucc (Fin.last 1)), 2) ∨
        d ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1)
    · rw [hgw d hb']
      rcases hb' with hb' | hb'
      · rw [hwf d hb']
        exact hfa d hb'
      · exact hwa d hb'
    · obtain ⟨i, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
        (Coatom.univ_map_left (m := 1))
        (((mem_below_three hxyB.symm hyB hxB d).resolve_left fun h' ↦ hb' (.inl h')).resolve_left
          fun h' ↦ hb' (.inr h'))
      rw [hgs]
      exact hsTa i
  · set sT : Fin I.left.card → Label.{u} :=
      fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h else r z with hsTdef
    have e : (fun z ↦ g (I.privCell z)) = sT := funext hgs
    have e' : (fun z ↦ g (I.donCell z)) = fun z ↦ f (I.donCell z) := funext hdon
    rw [e] at hcl ⊢
    rw [e']
    have hclE := hcl.of_min_eq hbh hsTa
    have hcorr := hA (inBottomClass_iffD.mpr hclE)
    have hcapL : sT c.cap ≤ h := by
      rw [hsTdef]
      simp only [hb, ↓reduceIte]
      exact min_le_right _ _
    have hcapE : sT c.cap ≤ a (I.privCell c.cap) := by
      have e1 := hsTa c.cap
      rw [show (if I.left.toCellScheme.grade c.cap = 2 then min (r c.cap) h else r c.cap) =
        sT c.cap from rfl, min_eq_left hcapL] at e1
      exact e1.symm ▸ min_le_left _ _
    have hvR (z : Fin I.left.card) :
        min (visibilityReplace 2 1 (sT z)) h = min (visibilityReplace 2 1 (a (I.privCell z))) h :=
      Label.min_visibilityReplace_two_eq hh (by omega) (hsTa z)
    -- reduce under the cap `sT b ≤ h`
    have hred (x y : Label.{u}) (hxy : min x h = min y h) (hyz : min y (a (I.privCell c.cap)) = ⊥) :
        min x (sT c.cap) = ⊥ := by
      refine le_bot_iff.mp ?_
      calc min x (sT c.cap) = min (min x h) (sT c.cap) := by rw [min_assoc, min_eq_right hcapL]
        _ = min (min y h) (sT c.cap) := by rw [hxy]
        _ = min y (sT c.cap) := by rw [min_assoc, min_eq_right hcapL]
        _ ≤ min y (a (I.privCell c.cap)) := min_le_min_left _ hcapE
        _ = ⊥ := hyz
        _ ≤ ⊥ := le_rfl
    refine ⟨fun z hz ↦ ?_, fun g' h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hdon, hgs]
      exact hred _ _ (hagD z) (eq_bot_of_isCorrectD hcorr hz)
    · have hE := donorExact_of_isCorrect hcorr g' h1 h2
      calc min (f (I.donCell g')) (sT c.cap)
          = min (min (f (I.donCell g')) h) (sT c.cap) := by rw [min_assoc, min_eq_right hcapL]
        _ = min (min (a (I.donCell g')) h) (sT c.cap) := by rw [hagD]
        _ = min (min (a (I.donCell g')) (a (I.privCell c.cap))) (sT c.cap) := by
            rw [min_assoc, min_eq_right hcapL, min_assoc, min_eq_right hcapE]
        _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g'))))
            (a (I.privCell c.cap))) (sT c.cap) := by rw [hE]
        _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g')))) h) (sT c.cap) := by
            rw [min_assoc, min_eq_right hcapE, min_assoc, min_eq_right hcapL]
        _ = min (min (visibilityReplace 2 1 (sT (c.ref g'))) h) (sT c.cap) := by rw [hvR]
        _ = min (visibilityReplace 2 1 (sT (c.ref g'))) (sT c.cap) := by
            rw [min_assoc, min_eq_right hcapL]
    · rw [hdon]
      have hle := (DonorCap.value_le_cap (c := c) sT).trans hcapL
      calc c.value sT = min (c.value sT) h := (min_eq_left hle).symm
        _ = min (c.value fun z ↦ a (I.privCell z)) h := DonorCap.min_value_eq hh hsTa
        _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
        _ = min (f (I.donCell y)) h := (hagD y).symm
        _ ≤ f (I.donCell y) := min_le_left _ _

/-- **The lift provision at the cap `⊥` from the coatom of `D`**, with block labels. -/
theorem botProvisionB_right (hT : I.left.IsLegal) (hdT : I.left.HasDeadLowCells)
    (hb : I.left.toCellScheme.grade c.cap = 2) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  obtain ⟨w, hwU, hwV, hwf, -⟩ := exists_gradeOne hxyB.symm hyB hxB (isSelfVisible_bot 2) hf
    (CellScheme.Rows.isLawful_const_bot (R := I.lowerFieldLayer.rows))
    fun _ _ ↦ by rw [min_bot_right, min_bot_right]
  obtain ⟨r, hr, hrp, -⟩ := StageType.exists_lift_one_two hT (p := fun _ ↦ ⊥)
    (q := fun _ ↦ ⊥) (CellScheme.Rows.isLawful_const_bot (R := I.left.rows))
    (CellScheme.Rows.isLawful_const_bot (R := I.left.rows)) (isSelfVisible_bot 2)
    fun _ _ ↦ rfl
  have hsT := StageType.isLawful_capTwo hr (isSelfVisible_bot 2)
  have hsw (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i = 1) :
      (if I.left.toCellScheme.grade i = 2 then min (r i) ⊥ else r i) = w (I.privCell i) := by
    simp only [show I.left.toCellScheme.grade i ≠ 2 by omega, ↓reduceIte]
    exact (hrp i hi).trans (eq_bot_privCell_of_dead hdT hwV hi).symm
  obtain ⟨g, hg, hgw, hgs⟩ := exists_assemble hxyB.symm hyB hxB I.restrictFace_left
    (Coatom.univ_map_left (m := 1)) hwU hwV hsT hsw
  have hcap : g (I.privCell c.cap) = ⊥ := by
    rw [hgs]
    simp only [hb, ↓reduceIte, min_bot_right]
  refine ⟨g, hg.isLawfulBelow _, fun d hd' ↦ (hgw d (.inl hd')).trans (hwf d hd'),
    admD_orbitCode_block fun _ ↦ ⟨fun z _ ↦ by rw [hcap, min_bot_right], fun _ _ _ ↦ ?_,
      fun y _ ↦ ?_⟩⟩
  · change min _ (g (I.privCell c.cap)) = min _ (g (I.privCell c.cap))
    rw [hcap, min_bot_right, min_bot_right]
  · exact ((DonorCap.value_le_cap (c := c) _).trans hcap.le).trans bot_le

/-! ### Legality -/

private theorem erase_ne_univB (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

private theorem exists_gradedIndex_left_twoB :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c = (univ.erase (Fin.last 2), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.last 2), 2)
    ⟨I.erase_last_mem_faces, two_pos, by decide⟩ (erase_ne_univB _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

private theorem exists_gradedIndex_right_twoB :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c =
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.castSucc (Fin.last 1)), 2)
    ⟨I.erase_castSucc_mem_faces, two_pos, by decide⟩ (erase_ne_univB _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

/-- **The admitted completion with a donor labelled in blocks.**  For a seed with coatom types `T`
and `D` (`T` legal), donor data with the cap of grade `2` in `T`, `T` with dead cells of grade
`1`, the raise from `T` into `D` and the capped exact lift, the admitted layer at the grade `2`
over the canonical lower layer is legal below the full grade. -/
theorem isLegalBelowFullGrade_donorLayer_block (hT : I.left.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2) (hdT : I.left.HasDeadLowCells)
    (hraise : c.HasRaiseFromD) (hexact : c.HasExactLiftD) :
    (I.donorLayer c).IsLegalBelowFullGrade :=
  let L1 := Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := I.not_univ_two_le_lowerFieldLayer) I.isConsistent_lowerFieldLayer
    (CapRequests.admits_bot _ _ _) (erase_ne_univB _) exists_gradedIndex_left_twoB
    (I.cappedLift_lowerFieldLayer hxyB hxB hyB)
    (fun _ hf ↦ botProvisionB_left (c := c) hdT hraise hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionB_left hdT hraise hexact hh hbh ha hA hf hfa)
  let L2 := Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := I.not_univ_two_le_lowerFieldLayer) I.isConsistent_lowerFieldLayer
    (CapRequests.admits_bot _ _ _) (erase_ne_univB _) exists_gradedIndex_right_twoB
    (I.cappedLift_lowerFieldLayer hxyB.symm hyB hxB)
    (fun _ hf ↦ botProvisionB_right (c := c) hT hdT hb hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionB_right hT hdT hb hh hbh ha hA hf hfa)
  { isWellFormed := Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isWellFormed_lowerFieldLayer two_pos (by omega)
    isCoded := Scheme.isCoded_admittedFieldLayer (Scheme.isCoded_fieldLayer I.amalgam.isCoded)
    isConsistent := Scheme.isConsistent_admittedFieldLayer I.isConsistent_lowerFieldLayer
    isBountiful := isBountiful_donorLayer L1 L2
    grade_lt := fun d ↦ by
      induction d using Fin.addCases with
      | left e =>
        exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_lt
          ((I.lowerFieldLayer_grade_le e).trans_lt (by omega))
      | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
    exists_gradedIndex_eq := fun X hX hX2 ↦ by
      obtain ⟨C, j⟩ := X
      have hj0 : 0 < j := hX.2.1
      by_cases hC : C = univ
      · subst hC
        rcases (show j = 1 ∨ j = 2 by simp only at hX2; omega) with rfl | rfl
        · obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq
            (Scheme.orbitCode_splice_bot_mem_catalogue (S := I.amalgam.toScheme) (k := 1)
              (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))
          exact ⟨Fin.castAdd _ (Fin.natAdd _ i),
            (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
              (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)⟩
        · exact Scheme.exists_gradedIndex_eq_admittedFieldLayer (CapRequests.admits_bot _ _ _)
      · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
        exact ⟨Fin.castAdd _ (Fin.castAdd _ d),
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
            ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd)⟩ }

end Seed

/-! ### References on a type with dead cells of grade `1` -/

/-- **The replacement at the offset `1` of a reference on a type with dead cells of grade `1` is
never `1`**: the reference is `⊥` (grade `1`) or self-visible at `2` (grade `2`). -/
theorem StageType.visibilityReplace_ne_one {α : Ordinal.{u}} {T : StageType.{u} α 2}
    (hd : T.HasDeadLowCells) {s : Fin T.card → Label.{u}} (hs : T.rows.IsLawful s)
    (r : Fin T.card) : visibilityReplace 2 1 (s r) ≠ ((1 : ℕ) : Label.{u}) := by
  rcases grade_one_or_two' r with h1 | h2
  · rw [hd.eq_bot hs h1, visibilityReplace_bot]
    exact (natCast_label_ne_bot 1).symm
  · have hvs : IsSelfVisible 2 (s r) := h2 ▸ hs.orderly r
    rw [hvs.visibilityReplace_eq]
    intro h
    have h' := hvs.visibilityReplace_eq 2
    rw [h, Label.visibilityReplace_natCast] at h'
    simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, Nat.cast_inj] at h'
    omega

/-! ### The instance: the private type as input, the coupled-gate type as donor -/

namespace DonorPair

/-- The shifter sending every label other than `⊥` to `⊤`. -/
private noncomputable def toTop (v : Label.{u}) : Label.{u} := by
  classical
  exact if v = ⊥ then ⊥ else ⊤

private theorem toTop_bot : toTop (⊥ : Label.{u}) = ⊥ := by simp [toTop]

private theorem toTop_of_ne {v : Label.{u}} (hv : v ≠ ⊥) : toTop v = ⊤ := by simp [toTop, hv]

private theorem isWitness_toTop : IsWitness (stepSuppressor 2) (toTop : Label.{u} → Label.{u}) where
  antitone := (IsWitness.id_step 2).antitone
  isSelfVisible := (IsWitness.id_step 2).isSelfVisible
  map_bot := toTop_bot
  monotone := by
    intro x y hxy
    by_cases hx : x = ⊥
    · rw [hx, toTop_bot]
      exact bot_le
    · have hy : y ≠ ⊥ := fun h ↦ hx (le_bot_iff.mp (h ▸ hxy))
      rw [toTop_of_ne hx, toTop_of_ne hy]
  visibilityReplace_comm x k _ i _ := by
    by_cases hx : x = ⊥
    · rw [hx, visibilityReplace_bot, toTop_bot, visibilityReplace_bot]
    · rw [toTop_of_ne (fun h ↦ hx (visibilityReplace_eq_bot_iff.mp h)), toTop_of_ne hx,
        visibilityReplace_top]

variable (α : Ordinal.{u}) (hα : 1 < α)

private theorem availability_casesCP : ∀ s t : Fin 5,
    CoupledGatedExtensionCounterexample.cellScope s ⊆
      CoupledGatedExtensionCounterexample.cellScope t →
    CoupledGatedExtensionCounterexample.cellGrade s =
      CoupledGatedExtensionCounterexample.cellGrade t →
    (s = 0 ∨ s = 1) ∨ (CoupledGatedExtensionCounterexample.cellScope t =
      CoupledGatedExtensionCounterexample.cellScope s ∧
        CoupledGatedExtensionCounterexample.cellGrade t =
          CoupledGatedExtensionCounterexample.cellGrade s) := by
  decide

/-- **The constant labelling `⊥, ⊥, ⊤, ⊤, ⊤` of the coupled-gate type is lawful**: every row read
with the shifter sending the labels other than `⊥` to `⊤`. -/
theorem isLawful_lab_top :
    (CoupledGatedExtensionCounterexample.P α hα).rows.IsLawful
      (CoupledGatedExtensionCounterexample.lab ⊤ ⊤ ⊤) where
  orderly d := by
    fin_cases d
    exacts [isSelfVisible_bot _, isSelfVisible_bot _, isSelfVisible_top _, isSelfVisible_top _,
      isSelfVisible_top _]
  locality s := by
    fin_cases s
    · exact ⟨fun _ ↦ ⊤, fun _ ↦ ⊥, IsWitness.bot_top, fun d ↦ by
        change min _ ⊥ = min ⊥ ⊤
        rw [min_bot_right, min_bot_left]⟩
    · exact ⟨fun _ ↦ ⊤, fun _ ↦ ⊥, IsWitness.bot_top, fun d ↦ by
        change min _ ⊥ = min ⊥ ⊤
        rw [min_bot_right, min_bot_left]⟩
    all_goals
      refine ⟨stepSuppressor 2, toTop, isWitness_toTop, fun d ↦ ?_⟩
      obtain ⟨d, hd⟩ := d
      fin_cases d
      all_goals first
        | exact absurd hd.2 (by change ¬ ((2 : ℕ) ≤ 1); omega)
        | (change min ⊥ _ = min (toTop ⊥) _; rw [toTop_bot, min_bot_left, min_bot_left])
        | (change min ⊤ ⊤ = min (toTop ((1 : ℕ) : Label.{u})) ⊤
           rw [toTop_of_ne (natCast_label_ne_bot 1)])
  availability s t hst hg := by
    rcases availability_casesCP s t hst hg with hs | ⟨h1, h2⟩
    · refine ⟨t, rfl, ?_⟩
      rcases hs with rfl | rfl <;> exact bot_le
    · exact ⟨s, Prod.ext h1.symm h2.symm, le_rfl⟩

/-- **The seed of the private type `T = P` and the coupled-gate type `D`** over their common
face. -/
noncomputable abbrev seedDT : Seed.{u} α 1 :=
  Seed.ofCoatoms (GatedExtensionCounterexample.isLegal_P α)
    (CoupledGatedExtensionCounterexample.isLegal_P α hα) (restrictFace_eq α hα)
    (restrictFace_of_mem _ _ (CoupledGatedExtensionCounterexample.mem_faces_castSuccEmb α hα))

/-- **Donor data with a cell labelled in a block**: cap and marker the full cell `4` of `T = P`,
the reference of every cell of `D` the cap, bottom class `{0, 1, 2}`. -/
def capDT (R : ℕ) (hR : R < 2) : (seedDT α hα).DonorCap where
  cap := ((4 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card)
  marker := ((4 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card)
  R := R
  R_lt_two := hR
  ref _ := ((4 : Fin 5) : Fin (GatedExtensionCounterexample.P α).card)
  botCells := ({0, 1, 2} : Set (Fin 5))

/-- **The raise into the coupled-gate type**: the constant labelling `⊥, ⊥, ⊤, ⊤, ⊤`. -/
theorem hasRaiseFromD_DT (R : ℕ) (hR : R < 2) : (capDT α hα R hR).HasRaiseFromD := by
  intro sT hsT
  have hvs : IsSelfVisible 2 (sT (capDT α hα R hR).cap) := hsT.orderly _
  refine ⟨CoupledGatedExtensionCounterexample.lab ⊤ ⊤ ⊤, isLawful_lab_top α hα, ?_, ?_, ?_⟩
  · change ∀ z : Fin 5, CoupledGatedExtensionCounterexample.lab 1 ⊤ ⊤ z = ⊥ →
      CoupledGatedExtensionCounterexample.lab ⊤ ⊤ ⊤ z = ⊥
    intro z hz
    fin_cases z
    all_goals first
      | rfl
      | exact absurd hz (by simp [CoupledGatedExtensionCounterexample.lab])
  · intro y _
    revert y
    change ∀ y : Fin 5, CoupledGatedExtensionCounterexample.lab 1 ⊤ ⊤ y = ⊤ →
      _ ≤ CoupledGatedExtensionCounterexample.lab ⊤ ⊤ ⊤ y
    intro y hy
    fin_cases y
    all_goals first
      | exact le_top
      | exact absurd hy (by simp [CoupledGatedExtensionCounterexample.lab])
  · have key : ∀ f : Fin 5, CoupledGatedExtensionCounterexample.lab 1 ⊤ ⊤ f ≠ ⊥ →
        CoupledGatedExtensionCounterexample.lab 1 ⊤ ⊤ f ≠ ⊤ →
          CoupledGatedExtensionCounterexample.lab (⊤ : Label.{u}) ⊤ ⊤ f = ⊤ := by
      intro f h1 h2
      fin_cases f
      all_goals first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | rfl
    intro f h1 h2
    have hf : CoupledGatedExtensionCounterexample.lab (⊤ : Label.{u}) ⊤ ⊤ f = ⊤ := key f h1 h2
    change min (CoupledGatedExtensionCounterexample.lab ⊤ ⊤ ⊤ f) (sT (capDT α hα R hR).cap) =
      min (visibilityReplace 2 1 (sT (capDT α hα R hR).cap)) (sT (capDT α hα R hR).cap)
    rw [hf, min_top_left, hvs.visibilityReplace_eq, min_self]

/-- **The admitted layer with the coupled-gate type as donor is legal below the full grade** (a
donor with a cell `z₁` of grade `1` labelled `1`, read from the cap of `T = P`). -/
theorem isLegalBelowFullGrade_donorLayer_DT (R : ℕ) (hR : R < 2) :
    ((seedDT α hα).donorLayer (capDT α hα R hR)).IsLegalBelowFullGrade :=
  Seed.isLegalBelowFullGrade_donorLayer_block (GatedExtensionCounterexample.isLegal_P α) rfl
    (GatedExtensionCounterexample.hasDeadLowCells_P α) (hasRaiseFromD_DT α hα R hR)
    (Seed.hasExactLiftD_of_marker_eq_cap rfl rfl)

/-- **No reading back of the block label `1`**: every correct state of the pair whose copy of `T`
is lawful reads the copy of `z₁` other than `1`; so no stage type on a scheme with these requests
recovers the label `1` of `z₁`. -/
theorem donCell_ne_one_DT (R : ℕ) (hR : R < 2)
    {g : Fin (seedDT α hα).lowerFieldLayer.card → Label.{u}}
    (hc : ((seedDT α hα).requestsD (capDT α hα R hR)).IsCorrect g)
    (hcap : g ((seedDT α hα).privCell ((4 : Fin 5) :
      Fin (GatedExtensionCounterexample.P α).card)) = ⊤)
    (hT : (GatedExtensionCounterexample.P α).rows.IsLawful
      fun z ↦ g ((seedDT α hα).privCell z)) :
    g ((seedDT α hα).donCell ((2 : Fin 5) :
      Fin (CoupledGatedExtensionCounterexample.P α hα).card)) ≠ ((1 : ℕ) : Label.{u}) := by
  have hE : min (g ((seedDT α hα).donCell ((2 : Fin 5) :
      Fin (CoupledGatedExtensionCounterexample.P α hα).card)))
      (g ((seedDT α hα).privCell (capDT α hα R hR).cap)) =
      min (visibilityReplace 2 1 (g ((seedDT α hα).privCell (capDT α hα R hR).cap)))
        (g ((seedDT α hα).privCell (capDT α hα R hR).cap)) :=
    Seed.donorExact_of_isCorrect hc _
      (by change (1 : Label.{u}) ≠ ⊥; exact WithBot.coe_ne_bot)
      (by
        change (1 : Label.{u}) ≠ ⊤
        exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h))
  have hcap' : g ((seedDT α hα).privCell (capDT α hα R hR).cap) = ⊤ := hcap
  rw [hcap', min_top_right, min_top_right] at hE
  rw [hE, ← hcap']
  exact StageType.visibilityReplace_ne_one (GatedExtensionCounterexample.hasDeadLowCells_P α) hT _

end DonorPair

end VaughtConjecture

end

-- VaughtConjecture.Continuation.StableRecoveryDonorLive
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.StableRecoveryDonorBlock
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells

/-!
# Both coatoms prescribed at grade one: the lift on the canonical lower layer

Roadmap, Layer 3, 3.1, (R6) and 3.3 (the (R4) cap); the admitted layer with a donor of
`VaughtConjecture.Continuation.StableRecoveryDonorBlock`, with live cells of grade `1` on both
coatoms.

Reading back a label `μ + 1` of a cell of `D` needs a reference of grade `1` in `T` that is not
dead (`StageType.visibilityReplace_ne_one`), so both coatoms are live at grade `1`.  The lift at
grade `1` must then be prescribed on both coatoms at once.

* **Root agreement** (`Seed.RootAgree sT sD`): labellings of `T` and `D` agreeing at the cells of
  the common face.
* **Gluing** (`Seed.exists_isLawful_glue₂`): two lawful labellings with root agreement glue to a
  lawful labelling of the amalgam; **the extension at the cap `⊥`**
  (`Seed.exists_isLawful_lower_two`): it extends through the lower layer.
* **The two-coatom lift** (`Seed.HasTwoCoatomLift I`, a hypothesis): at every positive cap `h`
  self-visible at `2`, lawful `sT`, `sD` with root agreement, both agreeing capped at `h` with the
  copies of a lawful ambient `a` of the lower layer, extend to a lawful labelling of the lower
  layer agreeing with `a` capped at `h` everywhere, the cells of the field layer at grade `1`
  included.  The one-coatom lift `Seed.cappedLift_lowerFieldLayer` fixes one coatom literally and
  the other only capped at `h`; the two-coatom lift is not derived from it here.
* **The lift from the common face** (`Seed.exists_lift_root`): within a coatom type, a labelling
  of the common face extends to a lawful labelling agreeing capped with a lawful ambient.
* `Seed.isLegalBelowFullGrade_donorLayer_live`: with `T` live at grade `1`, legality of the
  admitted layer with a donor from the raise and the capped exact lift **with root agreement** and
  the two-coatom lift.  The provisions at the cap `⊥` need no hypothesis beyond the raise
  (`Seed.exists_isLawful_lower_two`).
* **Reading back a block label** (`Seed.donCell_eq_of_isCorrect`): under the cap `⊤` a correct
  state reads the copy of a cell of `D` labelled in a block as the replacement at the offset `1` of
  the copy of its reference; with a live reference labelled `1` this is `1`.
* **A recovered block label** (`CoupledGatedExtensionCounterexample.recovers_z₁_capSepCP`): over
  the doubled lower layer of the coupled-gate type with itself (its copies of full scope at grade
  `1` read the two copies of a cell alike, tying the donor copy of `z₁` to its reference, the
  private copy of `z₁`), every stage type on the marked coface with face `T` has the donor copy of
  `z₁` labelled `1`: the label `1` of `z₁` is recovered.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType
open Ordinal hiding univ

namespace Seed

variable {α : Ordinal.{u}} {I : Seed.{u} α 1} {c : I.DonorCap}

variable (I) in
/-- **Root agreement**: labellings of `T` and `D` agreeing at the cells of the common face. -/
def RootAgree (sT : Fin I.left.card → Label.{u}) (sD : Fin I.right.card → Label.{u}) : Prop :=
  ∀ zT zD, StageType.faceCell I.restrictFace_left zT = StageType.faceCell I.restrictFace_right zD →
    sT zT = sD zD

theorem faceCell_injective' {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) :
    Function.Injective (StageType.faceCell hE) :=
  I.amalgam.toScheme.faceCell_injective (StageType.comap_toScheme_of_restrictFace hE)

/-- An amalgam labelling from a labelling of a coatom type (`⊥` off the coatom). -/
theorem exists_amalgam_of_coatom {f : Fin 2 ↪ Fin 3} {E : StageType.{u} α 2}
    (hE : restrictFace f I.amalgam = some E) {y : Fin 3} (hfy : univ.map f = univ.erase y)
    {s : Fin E.card → Label.{u}} (hs : E.rows.IsLawful s) :
    ∃ x : Fin I.amalgam.card → Label.{u},
      I.amalgam.rows.IsLawfulBelow (univ.erase y, 2) (fun d ↦ x d) ∧
        ∀ i, x (StageType.faceCell hE i) = s i := by
  classical
  set x : Fin I.amalgam.card → Label.{u} := fun d ↦
    if hd : ∃ i, StageType.faceCell hE i = d then s hd.choose else ⊥ with hxdef
  have hx (i : Fin E.card) : x (StageType.faceCell hE i) = s i := by
    have hd : ∃ j, StageType.faceCell hE j = StageType.faceCell hE i := ⟨i, rfl⟩
    rw [hxdef]
    exact (dite_eq_left hd).trans (congrArg s (faceCell_injective' hE hd.choose_spec))
  refine ⟨x, ?_, hx⟩
  have hpair : ((univ.erase y, 2) : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map f) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, hfy]
  rw [hpair]
  refine (Scheme.isLawfulBelow_faceCell_iff (StageType.comap_toScheme_of_restrictFace hE)
    (univ, 2) (fun d ↦ x d)).mp ?_
  convert hs.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 1
  exact funext fun i ↦ hx i.1

open Classical in
/-- **Gluing a labelling of `T` and one of `D`** agreeing at the common face. -/
theorem exists_isLawful_glue₂ {sT : Fin I.left.card → Label.{u}}
    {sD : Fin I.right.card → Label.{u}} (hsT : I.left.rows.IsLawful sT)
    (hsD : I.right.rows.IsLawful sD) (hroot : I.RootAgree sT sD) :
    ∃ w : Fin I.amalgam.card → Label.{u}, I.amalgam.rows.IsLawful w ∧
      (∀ z, w (StageType.faceCell I.restrictFace_left z) = sT z) ∧
      ∀ z, w (StageType.faceCell I.restrictFace_right z) = sD z := by
  set w : Fin I.amalgam.card → Label.{u} := fun d ↦
    if hd : ∃ i, StageType.faceCell I.restrictFace_left i = d then sT hd.choose
    else if hd' : ∃ i, StageType.faceCell I.restrictFace_right i = d then sD hd'.choose
    else ⊥ with hwdef
  have hwL (z : Fin I.left.card) : w (StageType.faceCell I.restrictFace_left z) = sT z := by
    have hd : ∃ i, StageType.faceCell I.restrictFace_left i =
        StageType.faceCell I.restrictFace_left z := ⟨z, rfl⟩
    rw [hwdef]
    exact (dite_eq_left hd).trans
      (congrArg sT (faceCell_injective' I.restrictFace_left hd.choose_spec))
  have hwR (z : Fin I.right.card) : w (StageType.faceCell I.restrictFace_right z) = sD z := by
    by_cases hd : ∃ i, StageType.faceCell I.restrictFace_left i =
        StageType.faceCell I.restrictFace_right z
    · rw [hwdef]
      exact (dite_eq_left hd).trans (hroot _ _ hd.choose_spec)
    · have hd' : ∃ i, StageType.faceCell I.restrictFace_right i =
          StageType.faceCell I.restrictFace_right z := ⟨z, rfl⟩
      rw [hwdef]
      exact (dite_eq_right hd).trans ((dite_eq_left hd').trans
        (congrArg sD (faceCell_injective' I.restrictFace_right hd'.choose_spec)))
  have hU : I.amalgam.rows.IsLawfulBelow ((univ : Finset (Fin 2)).map (Coatom.left 1), 2)
      fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_faceCell_iff
      (StageType.comap_toScheme_of_restrictFace I.restrictFace_left) (univ, 2) w).mp ?_
    convert hsT.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 1
    funext i
    exact hwL i
  have hV : I.amalgam.rows.IsLawfulBelow ((univ : Finset (Fin 2)).map (Coatom.right 1), 2)
      fun d ↦ w d := by
    refine (Scheme.isLawfulBelow_faceCell_iff
      (StageType.comap_toScheme_of_restrictFace I.restrictFace_right) (univ, 2) w).mp ?_
    convert hsD.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 1
    funext i
    exact hwR i
  have hgrade (d : Fin I.amalgam.card) : I.amalgam.toCellScheme.grade d ≤ 2 :=
    Nat.lt_succ_iff.mp (I.grade_lt d)
  have hY : I.amalgam.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) fun d ↦ w d := by
    refine CellScheme.Rows.IsLawfulBelow.glue hU hV fun d _ ↦ ?_
    rcases I.mem_visibleCells_or d with hd | hd
    · refine Or.inl ⟨fun x hx ↦ ?_, hgrade d⟩
      obtain ⟨y, hy⟩ := Scheme.mem_visibleCells.mp hd hx
      exact mem_map.mpr ⟨y, mem_univ _, hy⟩
    · refine Or.inr ⟨fun x hx ↦ ?_, hgrade d⟩
      obtain ⟨y, hy⟩ := Scheme.mem_visibleCells.mp hd hx
      exact mem_map.mpr ⟨y, mem_univ _, hy⟩
  exact ⟨w, hY.isLawful fun d ↦ ⟨subset_univ _, hgrade d⟩, hwL, hwR⟩

/-- **The extension at the cap `⊥` with both coatoms prescribed**: lawful labellings of `T` and
`D` with root agreement extend to a lawful labelling of the lower layer. -/
theorem exists_isLawful_lower_two {sT : Fin I.left.card → Label.{u}}
    {sD : Fin I.right.card → Label.{u}} (hsT : I.left.rows.IsLawful sT)
    (hsD : I.right.rows.IsLawful sD) (hroot : I.RootAgree sT sD) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u}, I.lowerFieldLayer.rows.IsLawful W ∧
      (∀ z, W (I.privCell z) = sT z) ∧ ∀ z, W (I.donCell z) = sD z := by
  obtain ⟨w, hw, hwL, hwR⟩ := exists_isLawful_glue₂ hsT hsD hroot
  obtain ⟨r, hr, hrp⟩ := Scheme.exists_isLawful_fieldLayer (S := I.amalgam.toScheme) (k := 1)
    (hS := I.not_univ_le 1) hw
  exact ⟨r, hr, fun z ↦ (hrp _).trans (hwL z), fun z ↦ (hrp _).trans (hwR z)⟩

variable (I) in
/-- **The two-coatom lift on the lower layer** (a hypothesis). -/
def HasTwoCoatomLift : Prop :=
  ∀ h : Label.{u}, IsSelfVisible 2 h → ⊥ < h →
    ∀ (sT : Fin I.left.card → Label.{u}) (sD : Fin I.right.card → Label.{u}),
      I.left.rows.IsLawful sT → I.right.rows.IsLawful sD → I.RootAgree sT sD →
      ∀ a : Fin I.lowerFieldLayer.card → Label.{u}, I.lowerFieldLayer.rows.IsLawful a →
        (∀ z, min (sT z) h = min (a (I.privCell z)) h) →
        (∀ z, min (sD z) h = min (a (I.donCell z)) h) →
        ∃ W : Fin I.lowerFieldLayer.card → Label.{u}, I.lowerFieldLayer.rows.IsLawful W ∧
          (∀ z, W (I.privCell z) = sT z) ∧ (∀ z, W (I.donCell z) = sD z) ∧
            ∀ d, min (W d) h = min (a d) h

/-! ### The common face -/

private theorem root_point {y : Fin 2} {x : Fin 2} (hx : Coatom.right 1 x = Coatom.left 1 y) :
    y = 0 := by
  revert x y
  decide

/-- A cell of `T` on the common face has grade `1`. -/
theorem grade_left_of_root {zT : Fin I.left.card} {zD : Fin I.right.card}
    (h : StageType.faceCell I.restrictFace_left zT = StageType.faceCell I.restrictFace_right zD) :
    I.left.toCellScheme.grade zT = 1 := by
  have hs := congrArg (fun d ↦ I.amalgam.toCellScheme.scope d) h
  simp only [StageType.scope_faceCell] at hs
  have hsub : I.left.toCellScheme.scope zT ⊆ {0} := by
    intro y hy
    have hm : Coatom.left 1 y ∈ (I.right.toCellScheme.scope zD).map (Coatom.right 1) :=
      hs ▸ mem_map_of_mem _ hy
    obtain ⟨x, -, hx⟩ := mem_map.mp hm
    exact mem_singleton.mpr (root_point hx)
  have h0 : 0 < I.left.toCellScheme.grade zT :=
    (I.left.isWellFormed.isWellFormed.gradedIndex_mem zT).2.1
  have hc := (I.left.isWellFormed.isWellFormed.grade_le_card zT).trans (card_le_card hsub)
  rw [card_singleton] at hc
  omega

theorem grade_right_of_root {zT : Fin I.left.card} {zD : Fin I.right.card}
    (h : StageType.faceCell I.restrictFace_left zT = StageType.faceCell I.restrictFace_right zD) :
    I.right.toCellScheme.grade zD = 1 := by
  have hg := congrArg (fun d ↦ I.amalgam.toCellScheme.grade d) h
  simp only [StageType.grade_faceCell] at hg
  rw [← hg]
  exact grade_left_of_root h

/-! ### The hypotheses with root agreement -/

/-- **The raise from `T` into `D` with root agreement.** -/
def DonorCap.HasRaiseFromLive (c : I.DonorCap) : Prop :=
  ∀ sT : Fin I.left.card → Label.{u}, I.left.rows.IsLawful sT → ∃ sD : Fin I.right.card → Label.{u},
    I.right.rows.IsLawful sD ∧ I.RootAgree sT sD ∧ (∀ z, I.right.label z = ⊥ → sD z = ⊥) ∧
      (∀ y, I.right.label y = ⊤ → c.value sT ≤ sD y) ∧ c.DonorExact sT sD

/-- **The capped exact lift into `D` with root agreement.** -/
def DonorCap.HasExactLiftLive (c : I.DonorCap) : Prop :=
  ∀ h : Label.{u}, IsSelfVisible 2 h → ⊥ < h →
    ∀ sT eT : Fin I.left.card → Label.{u}, I.left.rows.IsLawful sT → I.left.rows.IsLawful eT →
      (∀ z, min (sT z) h = min (eT z) h) → c.value sT ≤ h → h < sT c.cap →
      ∀ eD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful eD → c.DonorExact eT eD →
        ∃ sD : Fin I.right.card → Label.{u}, I.right.rows.IsLawful sD ∧ I.RootAgree sT sD ∧
          (∀ z, min (sD z) h = min (eD z) h) ∧ c.DonorExact sT sD

theorem hasExactLiftLive_of_marker_eq_cap (hb : I.left.toCellScheme.grade c.cap = 2)
    (hm : c.marker = c.cap) : c.HasExactLiftLive := by
  intro h _ _ sT _ hsT _ _ hval hcap
  have hvs : IsSelfVisible 2 (sT c.cap) := hb ▸ hsT.orderly c.cap
  have : c.value sT = sT c.cap := by
    unfold DonorCap.value
    rw [hm, hvs.visibilityReplace_eq, min_self]
  exact absurd (hval.trans_lt hcap) (by rw [this]; exact lt_irrefl _)

private theorem hxyV : (Fin.last 2 : Fin 3) ≠ Fin.castSucc (Fin.last 1) := by decide
private theorem hxV : (Fin.last 2 : Fin 3) ≠ 0 := by decide
private theorem hyV : (Fin.castSucc (Fin.last 1) : Fin 3) ≠ 0 := by decide

theorem isLawfulBelow_donOf_one {v : Fin I.lowerFieldLayer.card → Label.{u}}
    (hv : I.lowerFieldLayer.rows.IsLawfulBelow (univ, 1) fun d ↦ v d) :
    I.right.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) fun i ↦ v (I.donCell i.1) :=
  (isLawfulBelow_coatom_iff I.restrictFace_right (Coatom.univ_map_right (m := 1)) 1).mp
    (hv.mono (X := (univ.erase (Fin.castSucc (Fin.last 1)), 1)) ⟨subset_univ _, le_rfl⟩)

theorem donCell_mem_below_one {z : Fin I.right.card} (hz : I.right.toCellScheme.grade z ≤ 1) :
    I.donCell z ∈ I.lowerFieldLayer.toCellScheme.below (univ, 1) := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨subset_univ _, (StageType.grade_faceCell I.restrictFace_right z).trans_le hz⟩

/-! ### The provisions with both coatoms live -/

/-- **The lift provision at a positive cap from the coatom of `T`**, both coatoms live. -/
theorem capProvisionL_left (hD : I.right.IsLegal) (hraise : c.HasRaiseFromLive)
    (hexact : c.HasExactLiftLive) (htwo : I.HasTwoCoatomLift)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsT := isLawful_privOf hf
  have heT := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have heD := isLawful_donOf (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hagT (z : Fin I.left.card) : min (f (I.privCell z)) h = min (a (I.privCell z)) h :=
    hfa _ (privCell_mem_below z)
  have hm := DonorCap.min_value_eq (c := c) hh hagT
  have hvR (z : Fin I.left.card) :
      min (visibilityReplace 2 1 (f (I.privCell z))) h =
        min (visibilityReplace 2 1 (a (I.privCell z))) h :=
    Label.min_visibilityReplace_two_eq hh (by omega) (hagT z)
  obtain ⟨w, -, hwV, hwf, hwa⟩ := exists_gradeOne hxyV hxV hyV hh hf ha hfa
  -- the copy on `D`
  obtain ⟨sD, hsD, hroot, hsDa, hsDT⟩ : ∃ sD : Fin I.right.card → Label.{u},
      I.right.rows.IsLawful sD ∧ I.RootAgree (fun z ↦ f (I.privCell z)) sD ∧
      (∀ i, min (sD i) h = min (a (I.donCell i)) h) ∧
      (c.InClass (fun z ↦ f (I.privCell z)) →
        (∀ z, I.right.label z = ⊥ → min (sD z) (f (I.privCell c.cap)) = ⊥) ∧
          c.DonorExact (fun z ↦ f (I.privCell z)) sD ∧
            ∀ y, I.right.label y = ⊤ → c.value (fun z ↦ f (I.privCell z)) ≤ sD y) := by
    by_cases hc : c.InClass (fun z ↦ f (I.privCell z)) ∧
        h < c.value (fun z ↦ f (I.privCell z))
    · have hclE := hc.1.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      have hma : h ≤ c.value (fun z ↦ a (I.privCell z)) := by
        have e1 := hm
        rw [min_eq_right hc.2.le] at e1
        exact min_eq_right_iff.mp e1.symm
      have hcapE : h ≤ a (I.privCell c.cap) := hma.trans (DonorCap.value_le_cap _)
      have hcapS : h ≤ f (I.privCell c.cap) := hc.2.le.trans (DonorCap.value_le_cap _)
      obtain ⟨sD, hsD, hroot, hZ, hTT, hFF⟩ := hraise _ hsT
      refine ⟨sD, hsD, hroot, fun i ↦ ?_, fun _ ↦ ⟨fun z hz ↦ by rw [hZ z hz, min_bot_left],
        hFF, hTT⟩⟩
      by_cases hi0 : I.right.label i = ⊥
      · have h0 := eq_bot_of_isCorrectD hcorr hi0
        have hai : a (I.donCell i) = ⊥ := by
          rcases min_eq_bot.mp h0 with h' | h'
          · exact h'
          · exact absurd h' (ne_bot_of_gt (hbh.trans_le hcapE))
        rw [hZ i hi0, hai]
      by_cases hiT : I.right.label i = ⊤
      · have h1 : h ≤ sD i := hc.2.le.trans (hTT i hiT)
        have h2 : h ≤ a (I.donCell i) := hma.trans (le_of_isCorrectD hcorr hiT)
        rw [min_eq_right h1, min_eq_right h2]
      · have hE := donorExact_of_isCorrect hcorr i hi0 hiT
        calc min (sD i) h = min (min (sD i) (f (I.privCell c.cap))) h := by
              rw [min_assoc, min_eq_right hcapS]
          _ = min (min (visibilityReplace 2 1 (f (I.privCell (c.ref i))))
              (f (I.privCell c.cap))) h := by rw [hFF i hi0 hiT]
          _ = min (visibilityReplace 2 1 (f (I.privCell (c.ref i)))) h := by
              rw [min_assoc, min_eq_right hcapS]
          _ = min (visibilityReplace 2 1 (a (I.privCell (c.ref i)))) h := hvR _
          _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref i))))
              (a (I.privCell c.cap))) h := by rw [min_assoc, min_eq_right hcapE]
          _ = min (min (a (I.donCell i)) (a (I.privCell c.cap))) h := by rw [hE]
          _ = min (a (I.donCell i)) h := by rw [min_assoc, min_eq_right hcapE]
    by_cases hc2 : c.InClass (fun z ↦ f (I.privCell z)) ∧ h < f (I.privCell c.cap)
    · have hle : c.value (fun z ↦ f (I.privCell z)) ≤ h := not_lt.mp fun hlt ↦ hc ⟨hc2.1, hlt⟩
      have hclE := hc2.1.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      obtain ⟨sD, hsD, hroot, hsDa, hFF⟩ := hexact h hh hbh _ _ hsT heT hagT hle hc2.2 _ heD
        (donorExact_of_isCorrect hcorr)
      have hcapE : h ≤ a (I.privCell c.cap) := by
        have e := hagT c.cap
        rw [min_eq_right hc2.2.le] at e
        exact min_eq_right_iff.mp e.symm
      refine ⟨sD, hsD, hroot, hsDa, fun _ ↦ ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ ?_⟩⟩
      · have h0 := eq_bot_of_isCorrectD hcorr hz
        have hai : a (I.donCell z) = ⊥ := by
          rcases min_eq_bot.mp h0 with h' | h'
          · exact h'
          · exact absurd h' (ne_bot_of_gt (hbh.trans_le hcapE))
        have e := hsDa z
        rw [hai, min_bot_left] at e
        rw [(min_eq_bot.mp e).resolve_right hbh.ne', min_bot_left]
      · calc c.value (fun z ↦ f (I.privCell z))
            = min (c.value (fun z ↦ f (I.privCell z))) h := (min_eq_left hle).symm
          _ = min (c.value fun z ↦ a (I.privCell z)) h := hm
          _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
          _ = min (sD y) h := (hsDa y).symm
          _ ≤ sD y := min_le_left _ _
    · -- the lift of `D` from its cells of grade `1` read by the lift at grade `1`
      obtain ⟨r, hr, hrp, hra⟩ := StageType.exists_lift_from_one hD (isLawfulBelow_donOf_one hwV)
        heD hh fun d ↦ (hwa _ (donCell_mem_below_one d.2.2)).symm
      refine ⟨r, hr, fun zT zD hz ↦ ?_, hra, fun hcl ↦ ?_⟩
      · have hg := grade_right_of_root hz
        have hpz : I.privCell zT = I.donCell zD := congrArg (Fin.castAdd _) hz
        rw [hrp ⟨zD, ⟨subset_univ _, hg.le⟩⟩]
        change f (I.privCell zT) = w (I.donCell zD)
        rw [← hpz, hwf _ (privCell_mem_below zT)]
      have hsle : f (I.privCell c.cap) ≤ h := not_lt.mp fun hlt ↦ hc2 ⟨hcl, hlt⟩
      have hclE := hcl.of_min_eq hbh hagT
      have hcorr := hA (inBottomClass_iffD.mpr hclE)
      have hsE : f (I.privCell c.cap) ≤ a (I.privCell c.cap) := by
        have e := hagT c.cap
        rw [min_eq_left hsle] at e
        exact e ▸ min_le_left _ _
      have hred (x y : Label.{u}) (hxy : min x h = min y h) :
          min x (f (I.privCell c.cap)) = min y (f (I.privCell c.cap)) := by
        rw [← min_eq_right hsle, ← min_assoc, hxy, min_assoc]
      refine ⟨fun z hz ↦ le_bot_iff.mp ?_, fun g' h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hred _ _ (hra z)]
        calc min (a (I.donCell z)) (f (I.privCell c.cap))
            ≤ min (a (I.donCell z)) (a (I.privCell c.cap)) := min_le_min_left _ hsE
          _ = ⊥ := eq_bot_of_isCorrectD hcorr hz
          _ ≤ ⊥ := le_rfl
      · have hE := donorExact_of_isCorrect hcorr g' h1 h2
        rw [hred _ _ (hra g'), hred _ _ (hvR (c.ref g'))]
        calc min (a (I.donCell g')) (f (I.privCell c.cap))
            = min (min (a (I.donCell g')) (a (I.privCell c.cap))) (f (I.privCell c.cap)) := by
              rw [min_assoc, min_eq_right hsE]
          _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g'))))
              (a (I.privCell c.cap))) (f (I.privCell c.cap)) := by rw [hE]
          _ = min (visibilityReplace 2 1 (a (I.privCell (c.ref g')))) (f (I.privCell c.cap)) := by
              rw [min_assoc, min_eq_right hsE]
      · have hle := (DonorCap.value_le_cap (c := c) fun z ↦ f (I.privCell z)).trans hsle
        calc c.value (fun z ↦ f (I.privCell z))
            = min (c.value (fun z ↦ f (I.privCell z))) h := (min_eq_left hle).symm
          _ = min (c.value fun z ↦ a (I.privCell z)) h := hm
          _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
          _ = min (r y) h := (hra y).symm
          _ ≤ r y := min_le_left _ _
  -- the two-coatom lift
  obtain ⟨W, hW, hWT, hWD, hWa⟩ := htwo h hh hbh _ sD hsT hsD hroot a ha hagT hsDa
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hWa d, admD_orbitCode_block fun hcl ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hWT z
  · have e : (fun z ↦ W (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hWT
    have e' : (fun z ↦ W (I.donCell z)) = sD := funext hWD
    rw [e] at hcl ⊢
    rw [e']
    obtain ⟨hZ, hFF, hTT⟩ := hsDT hcl
    refine ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ ?_⟩
    · rw [hWD, hWT]
      exact hZ z hz
    · rw [hWD]
      exact hTT y hy

/-- **The lift provision at the cap `⊥` from the coatom of `T`**, both coatoms live. -/
theorem botProvisionL_left (hraise : c.HasRaiseFromLive)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsT := isLawful_privOf hf
  obtain ⟨sD, hsD, hroot, hZ, hTT, hFF⟩ := hraise _ hsT
  obtain ⟨W, hW, hWT, hWD⟩ := exists_isLawful_lower_two hsT hsD hroot
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, admD_orbitCode_block fun _ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hWT z
  · have e : (fun z ↦ W (I.privCell z)) = fun z ↦ f (I.privCell z) := funext hWT
    have e' : (fun z ↦ W (I.donCell z)) = sD := funext hWD
    rw [e, e']
    refine ⟨fun z hz ↦ ?_, hFF, fun y hy ↦ by rw [hWD]; exact hTT y hy⟩
    rw [hWD, hZ z hz, min_bot_left]

/-- **The lift provision at a positive cap from the coatom of `D`**, both coatoms live. -/
theorem capProvisionL_right (hT : I.left.IsLegal) (htwo : I.HasTwoCoatomLift)
    (hb : I.left.toCellScheme.grade c.cap = 2)
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbh : ⊥ < h)
    {a : Fin I.lowerFieldLayer.card → Label.{u}} (ha : I.lowerFieldLayer.rows.IsLawful a)
    (hA : I.admD c a) {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsD := isLawful_donOf hf
  have heT := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hagD (i : Fin I.right.card) : min (f (I.donCell i)) h = min (a (I.donCell i)) h :=
    hfa _ (donCell_mem_below i)
  obtain ⟨w, -, hwV, hwf, hwa⟩ := exists_gradeOne hxyV.symm hyV hxV hh hf ha hfa
  obtain ⟨r, hr, hrp, hra⟩ := StageType.exists_lift_from_one hT (isLawfulBelow_privOf_one hwV)
    heT hh fun d ↦ (hwa _ (privCell_mem_below_one d.2.2)).symm
  have hsT := StageType.isLawful_capTwo hr hh
  set sT : Fin I.left.card → Label.{u} :=
    fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) h else r z with hsTdef
  have hsTa (i : Fin I.left.card) : min (sT i) h = min (a (I.privCell i)) h := by
    change min (if I.left.toCellScheme.grade i = 2 then min (r i) h else r i) h = _
    split_ifs
    · rw [min_assoc, min_self, hra]
    · exact hra i
  have hroot : I.RootAgree sT fun z ↦ f (I.donCell z) := by
    intro zT zD hz
    have hg := grade_left_of_root hz
    have hpz : I.privCell zT = I.donCell zD := congrArg (Fin.castAdd _) hz
    rw [hsTdef]
    simp only [show I.left.toCellScheme.grade zT ≠ 2 by omega, ↓reduceIte]
    rw [hrp ⟨zT, ⟨subset_univ _, hg.le⟩⟩]
    change w (I.privCell zT) = f (I.donCell zD)
    rw [hpz, hwf _ (donCell_mem_below zD)]
  obtain ⟨W, hW, hWT, hWD, hWa⟩ := htwo h hh hbh sT _ hsT hsD hroot a ha hsTa hagD
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hWa d,
    admD_orbitCode_block fun hcl ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
      (Coatom.univ_map_right (m := 1)) hd
    exact hWD z
  · have e : (fun z ↦ W (I.privCell z)) = sT := funext hWT
    have e' : (fun z ↦ W (I.donCell z)) = fun z ↦ f (I.donCell z) := funext hWD
    rw [e] at hcl ⊢
    rw [e']
    have hclE := hcl.of_min_eq hbh hsTa
    have hcorr := hA (inBottomClass_iffD.mpr hclE)
    have hcapL : sT c.cap ≤ h := by
      rw [hsTdef]
      simp only [hb, ↓reduceIte]
      exact min_le_right _ _
    have hcapE : sT c.cap ≤ a (I.privCell c.cap) := by
      have e1 := hsTa c.cap
      rw [min_eq_left hcapL] at e1
      exact e1.symm ▸ min_le_left _ _
    have hvR (z : Fin I.left.card) :
        min (visibilityReplace 2 1 (sT z)) h = min (visibilityReplace 2 1 (a (I.privCell z))) h :=
      Label.min_visibilityReplace_two_eq hh (by omega) (hsTa z)
    have hred (x y : Label.{u}) (hxy : min x h = min y h) :
        min x (sT c.cap) = min y (sT c.cap) := by
      rw [← min_eq_right hcapL, ← min_assoc, hxy, min_assoc]
    refine ⟨fun z hz ↦ ?_, fun g' h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hWD, hWT, hred _ _ (hagD z)]
      refine le_bot_iff.mp ?_
      calc min (a (I.donCell z)) (sT c.cap)
          ≤ min (a (I.donCell z)) (a (I.privCell c.cap)) := min_le_min_left _ hcapE
        _ = ⊥ := eq_bot_of_isCorrectD hcorr hz
        _ ≤ ⊥ := le_rfl
    · have hE := donorExact_of_isCorrect hcorr g' h1 h2
      change min (f (I.donCell g')) (sT c.cap) =
        min (visibilityReplace 2 1 (sT (c.ref g'))) (sT c.cap)
      rw [hred _ _ (hagD g'), hred _ _ (hvR (c.ref g'))]
      calc min (a (I.donCell g')) (sT c.cap)
          = min (min (a (I.donCell g')) (a (I.privCell c.cap))) (sT c.cap) := by
            rw [min_assoc, min_eq_right hcapE]
        _ = min (min (visibilityReplace 2 1 (a (I.privCell (c.ref g'))))
            (a (I.privCell c.cap))) (sT c.cap) := by rw [hE]
        _ = min (visibilityReplace 2 1 (a (I.privCell (c.ref g')))) (sT c.cap) := by
            rw [min_assoc, min_eq_right hcapE]
    · rw [hWD]
      have hle := (DonorCap.value_le_cap (c := c) sT).trans hcapL
      calc c.value sT = min (c.value sT) h := (min_eq_left hle).symm
        _ = min (c.value fun z ↦ a (I.privCell z)) h := DonorCap.min_value_eq hh hsTa
        _ ≤ min (a (I.donCell y)) h := min_le_min_right _ (le_of_isCorrectD hcorr hy)
        _ = min (f (I.donCell y)) h := (hagD y).symm
        _ ≤ f (I.donCell y) := min_le_left _ _

/-- **The lift provision at the cap `⊥` from the coatom of `D`**, both coatoms live. -/
theorem botProvisionL_right (hT : I.left.IsLegal) (hb : I.left.toCellScheme.grade c.cap = 2)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      I.admD c (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  classical
  have hsD := isLawful_donOf hf
  obtain ⟨w, -, hwV, hwf, -⟩ := exists_gradeOne hxyV.symm hyV hxV (isSelfVisible_bot 2) hf
    (CellScheme.Rows.isLawful_const_bot (R := I.lowerFieldLayer.rows))
    fun _ _ ↦ by rw [min_bot_right, min_bot_right]
  obtain ⟨r, hr, hrp, -⟩ := StageType.exists_lift_from_one hT (isLawfulBelow_privOf_one hwV)
    (CellScheme.Rows.isLawful_const_bot (R := I.left.rows)) (isSelfVisible_bot 2)
    fun _ ↦ by rw [min_bot_right, min_bot_right]
  have hsT := StageType.isLawful_capTwo hr (isSelfVisible_bot 2)
  have hroot : I.RootAgree (fun z ↦ if I.left.toCellScheme.grade z = 2 then min (r z) ⊥ else r z)
      fun z ↦ f (I.donCell z) := by
    intro zT zD hz
    have hg := grade_left_of_root hz
    have hpz : I.privCell zT = I.donCell zD := congrArg (Fin.castAdd _) hz
    simp only [show I.left.toCellScheme.grade zT ≠ 2 by omega, ↓reduceIte]
    rw [hrp ⟨zT, ⟨subset_univ _, hg.le⟩⟩]
    change w (I.privCell zT) = f (I.donCell zD)
    rw [hpz, hwf _ (donCell_mem_below zD)]
  obtain ⟨W, hW, hWT, hWD⟩ := exists_isLawful_lower_two hsT hsD hroot
  have hcap : W (I.privCell c.cap) = ⊥ := by
    rw [hWT]
    simp only [hb, ↓reduceIte, min_bot_right]
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, admD_orbitCode_block fun _ ↦
    ⟨fun z _ ↦ by rw [hcap, min_bot_right], fun _ _ _ ↦ ?_, fun y _ ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
      (Coatom.univ_map_right (m := 1)) hd
    exact hWD z
  · change min _ (W (I.privCell c.cap)) = min _ (W (I.privCell c.cap))
    rw [hcap, min_bot_right, min_bot_right]
  · exact ((DonorCap.value_le_cap (c := c) _).trans hcap.le).trans bot_le

/-! ### Legality with both coatoms live -/

private theorem erase_ne_univV (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

private theorem exists_gradedIndex_left_twoV :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c = (univ.erase (Fin.last 2), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.last 2), 2)
    ⟨I.erase_last_mem_faces, two_pos, by decide⟩ (erase_ne_univV _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

private theorem exists_gradedIndex_right_twoV :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c =
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.castSucc (Fin.last 1)), 2)
    ⟨I.erase_castSucc_mem_faces, two_pos, by decide⟩ (erase_ne_univV _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

/-- **The admitted completion with a donor, both coatoms live at grade `1`.**  For a seed with
coatom types `T` and `D` (both legal), donor data with the cap of grade `2` in `T`, the raise and
the capped exact lift with root agreement, and the two-coatom lift on the lower layer, the admitted
layer at the grade `2` over the canonical lower layer is legal below the full grade. -/
theorem isLegalBelowFullGrade_donorLayer_live (hT : I.left.IsLegal) (hD : I.right.IsLegal)
    (hb : I.left.toCellScheme.grade c.cap = 2) (hraise : c.HasRaiseFromLive)
    (hexact : c.HasExactLiftLive) (htwo : I.HasTwoCoatomLift) :
    (I.donorLayer c).IsLegalBelowFullGrade :=
  let L1 := Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := I.not_univ_two_le_lowerFieldLayer) I.isConsistent_lowerFieldLayer
    (CapRequests.admits_bot _ _ _) (erase_ne_univV _) exists_gradedIndex_left_twoV
    (I.cappedLift_lowerFieldLayer hxyV hxV hyV)
    (fun _ hf ↦ botProvisionL_left (c := c) hraise hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦
      capProvisionL_left hD hraise hexact htwo hh hbh ha hA hf hfa)
  let L2 := Scheme.cappedLift_admittedFieldLayer (j := 1)
    (hS := I.not_univ_two_le_lowerFieldLayer) I.isConsistent_lowerFieldLayer
    (CapRequests.admits_bot _ _ _) (erase_ne_univV _) exists_gradedIndex_right_twoV
    (I.cappedLift_lowerFieldLayer hxyV.symm hyV hxV)
    (fun _ hf ↦ botProvisionL_right (c := c) hT hb hf)
    (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionL_right hT htwo hb hh hbh ha hA hf hfa)
  { isWellFormed := Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isWellFormed_lowerFieldLayer two_pos (by omega)
    isCoded := Scheme.isCoded_admittedFieldLayer (Scheme.isCoded_fieldLayer I.amalgam.isCoded)
    isConsistent := Scheme.isConsistent_admittedFieldLayer I.isConsistent_lowerFieldLayer
    isBountiful := isBountiful_donorLayer L1 L2
    grade_lt := fun d ↦ by
      induction d using Fin.addCases with
      | left e =>
        exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_lt
          ((I.lowerFieldLayer_grade_le e).trans_lt (by omega))
      | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
    exists_gradedIndex_eq := fun X hX hX2 ↦ by
      obtain ⟨C, j⟩ := X
      have hj0 : 0 < j := hX.2.1
      by_cases hC : C = univ
      · subst hC
        rcases (show j = 1 ∨ j = 2 by simp only at hX2; omega) with rfl | rfl
        · obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq
            (Scheme.orbitCode_splice_bot_mem_catalogue (S := I.amalgam.toScheme) (k := 1)
              (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))
          exact ⟨Fin.castAdd _ (Fin.natAdd _ i),
            (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
              (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)⟩
        · exact Scheme.exists_gradedIndex_eq_admittedFieldLayer (CapRequests.admits_bot _ _ _)
      · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
        exact ⟨Fin.castAdd _ (Fin.castAdd _ d),
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
            ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd)⟩ }

/-! ### Reading back a block label -/

/-- **Reading back a block label**: under the cap `⊤`, a correct state reads the copy of a cell of
`D` labelled in a block as the replacement at the offset `1` of the copy of its reference. -/
theorem donCell_eq_of_isCorrect {g : Fin I.lowerFieldLayer.card → Label.{u}}
    (hc : (I.requestsD c).IsCorrect g) (hcap : g (I.privCell c.cap) = ⊤) {f : Fin I.right.card}
    (h1 : I.right.label f ≠ ⊥) (h2 : I.right.label f ≠ ⊤) :
    g (I.donCell f) = visibilityReplace 2 1 (g (I.privCell (c.ref f))) := by
  have hE := donorExact_of_isCorrect hc f h1 h2
  change min (g (I.donCell f)) (g (I.privCell c.cap)) =
    min (visibilityReplace 2 1 (g (I.privCell (c.ref f)))) (g (I.privCell c.cap)) at hE
  rwa [hcap, min_top_right, min_top_right] at hE

end Seed

namespace CoupledGatedExtensionCounterexample

private theorem one_lt_blockStage₂ (ξ : Ordinal.{u}) : 1 < blockStage ξ :=
  Ordinal.one_lt_omega0.trans_le (omega0_le_blockStage ξ)

/-- **A recovered block label.**  Over the doubled lower layer of the coupled-gate type with itself,
with the separate marker (`capSepCP`: the donor copy of `z₁` read exactly through its reference,
the private copy of `z₁`, a live cell labelled `1`), every stage type on the marked coface with face
`T` along the first coatom has, along the second coatom, a face labelling `z₁` with `1`. -/
theorem recovers_z₁_capSepCP (ξ : Ordinal.{u}) (R : ℕ) (hR : R < 2)
    {Q' : StageType.{u} (blockStage (ξ + 1)) (2 + 1)}
    (hQ' : Q'.toScheme = (Seed.markedApex (seedCP (blockStage (ξ + 1)) (one_lt_blockStage₂ _)) rfl
      (capSepCP (blockStage (ξ + 1)) (one_lt_blockStage₂ _) R hR)
      (markedHyp_capSepCP ξ R hR)).toScheme)
    (hf : restrictFace Fin.castSuccEmb Q' =
      some (seedCP (blockStage (ξ + 1)) (one_lt_blockStage₂ _)).left) :
    ∃ Q, restrictFace (extendByLast Fin.castSuccEmb) Q' = some Q ∧
      ∀ i : Fin Q.card, (i : ℕ) = 2 → Q.label i = (1 : Label.{u}) := by
  obtain ⟨Q, hQ, -, hl⟩ := (isStableRecoveryScheme_markedApex_capSepCP ξ R hR 0).2 Q' hQ' hf
  refine ⟨Q, hQ, fun i hi ↦ ?_⟩
  have h1 : (seedCP (blockStage (ξ + 1)) (one_lt_blockStage₂ _)).left.label
      ((2 : Fin 5) : Fin (P (blockStage (ξ + 1)) (one_lt_blockStage₂ _)).card) = (1 : Label.{u}) :=
    rfl
  refine ((hl i _ hi).1 ?_).trans h1
  rw [h1]
  exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h)

end CoupledGatedExtensionCounterexample

end VaughtConjecture

end

-- VaughtConjecture.Continuation.H2Engine
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2ArityOne
-- import VaughtConjecture.Continuation.StableRecoveryDonorLive
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells

/-!
# The admitted completion at the arity one for an admission of states

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; the two-coatom lift on the lower layer (`Seed.HasTwoCoatomLift`) is
a hypothesis of the statements here, and every seed on three points has it
(`Seed.hasTwoCoatomLift`, `VaughtConjecture.Continuation.TwoCoatomLift`).

For a seed `I` on three points and a predicate `A` on labellings of the canonical lower layer
(`Seed.lowerFieldLayer`), the admitted layer at grade `2` (`Seed.admLayer I A`) is legal below the
full grade from the two coatom lifts (`Seed.isLegalBelowFullGrade_admLayer`; the assembly of
`Seed.isLegalBelowFullGrade_donorLayer`, for any `A`).  For an admission of states `Adm` (pairs of
faces sharing the common face, `H2.IsStateAdmission`), read on the copies (`Seed.AdmL`), the lift
provisions of `Scheme.cappedLift_admittedFieldLayer` follow from the state-level provisions, the
gluing `Seed.exists_isLawful_lower_two` (cap `⊥`) and the two-coatom lift (positive caps).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Seed

open Finset Label CellScheme StageType H2

variable {α : Ordinal.{u}} {I : Seed.{u} α 1}

/-! ### The common face -/

private theorem hxyH : (Fin.last 2 : Fin 3) ≠ Fin.castSucc (Fin.last 1) := by decide
private theorem hxH : (Fin.last 2 : Fin 3) ≠ 0 := by decide
private theorem hyH : (Fin.castSucc (Fin.last 1) : Fin 3) ≠ 0 := by decide

/-- The cells of the common face, as cells of the context type. -/
noncomputable abbrev rootL (x : Fin I.face.card) : Fin I.left.card :=
  StageType.faceCell I.restrictFace_face_left x

/-- The cells of the common face, as cells of the donor type. -/
noncomputable abbrev rootR (x : Fin I.face.card) : Fin I.right.card :=
  StageType.faceCell I.restrictFace_face_right x

/-- The copies of a cell of the common face through either coatom are one cell. -/
theorem faceCell_rootL (x : Fin I.face.card) :
    StageType.faceCell I.restrictFace_left (rootL x) =
      StageType.faceCell I.restrictFace_right (rootR x) :=
  StageType.faceCell_faceCell I.restrictFace_left I.restrictFace_right I.restrictFace_face_left
    I.restrictFace_face_right x

/-- **A cell on both coatoms is a cell of the common face.** -/
theorem exists_root_of_eq {zT : Fin I.left.card} {zD : Fin I.right.card}
    (h : StageType.faceCell I.restrictFace_left zT = StageType.faceCell I.restrictFace_right zD) :
    ∃ x, zT = rootL x ∧ zD = rootR x := by
  have hs := congrArg (fun d ↦ I.amalgam.toCellScheme.scope d) h
  simp only [StageType.scope_faceCell] at hs
  have hvis : zT ∈ I.left.toScheme.visibleCells (Coatom.face 1) := by
    refine Scheme.mem_visibleCells.mpr fun y hy ↦ ?_
    have hm : Coatom.left 1 y ∈ (I.right.toCellScheme.scope zD).map (Coatom.right 1) :=
      hs ▸ mem_map_of_mem _ (mem_coe.mp hy)
    obtain ⟨x, -, hx⟩ := mem_map.mp hm
    have key : ∀ x y : Fin 2, Coatom.right 1 x = Coatom.left 1 y → y = 0 := by decide
    have hy0 : y = 0 := key x y hx
    exact ⟨0, by rw [hy0]; rfl⟩
  obtain ⟨x, rfl⟩ := Scheme.exists_faceCell_eq
    (StageType.comap_toScheme_of_restrictFace I.restrictFace_face_left) hvis
  refine ⟨x, rfl, ?_⟩
  have e : StageType.faceCell I.restrictFace_right zD =
      StageType.faceCell I.restrictFace_right (rootR x) := h.symm.trans (faceCell_rootL x)
  exact faceCell_injective' I.restrictFace_right e

/-- Root agreement from agreement at the cells of the common face. -/
theorem rootAgree_of {sT : Fin I.left.card → Label.{u}} {sD : Fin I.right.card → Label.{u}}
    (h : ∀ x, sT (rootL x) = sD (rootR x)) : I.RootAgree sT sD := by
  intro zT zD hz
  obtain ⟨x, rfl, rfl⟩ := exists_root_of_eq hz
  exact h x

/-- Agreement at the cells of the common face from root agreement. -/
theorem root_of_rootAgree {sT : Fin I.left.card → Label.{u}} {sD : Fin I.right.card → Label.{u}}
    (h : I.RootAgree sT sD) (x : Fin I.face.card) : sT (rootL x) = sD (rootR x) :=
  h _ _ (faceCell_rootL x)

/-! ### The admitted layer for any predicate -/

variable {A : (Fin I.lowerFieldLayer.card → Label.{u}) → Prop}

variable (I A) in
/-- **The admitted layer** at the grade `2` over the canonical lower layer. -/
noncomputable abbrev admLayer : Scheme.{u} 3 :=
  I.lowerFieldLayer.admittedFieldLayer 2 A I.not_univ_two_le_lowerFieldLayer

private theorem erase_ne_univH (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

private theorem exists_gradedIndex_left_twoH :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c = (univ.erase (Fin.last 2), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.last 2), 2)
    ⟨I.erase_last_mem_faces, two_pos, by decide⟩ (erase_ne_univH _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

private theorem exists_gradedIndex_right_twoH :
    ∃ c, I.lowerFieldLayer.toCellScheme.gradedIndex c =
      (univ.erase (Fin.castSucc (Fin.last 1)), 2) := by
  obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (univ.erase (Fin.castSucc (Fin.last 1)), 2)
    ⟨I.erase_castSucc_mem_faces, two_pos, by decide⟩ (erase_ne_univH _)
  exact ⟨Fin.castAdd _ d, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd⟩

/-- **Bountifulness of the admitted layer**, from the two coatom lifts at grade `2`. -/
theorem isBountiful_admLayer
    (hL : (I.admLayer A).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩)
    (hR : (I.admLayer A).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) :
    (I.admLayer A).rows.IsBountiful := by
  have hemb := Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2
    (I.lowerFieldLayer.admittedCatalogue 2 A).card
    (fun i ↦ I.lowerFieldLayer.fieldRowOn 2 (I.lowerFieldLayer.admittedCatalogue 2 A)
      (Scheme.entryOn _ i)) I.not_univ_two_le_lowerFieldLayer
  have hlow := Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1)
  have e1 : (I.admLayer A).rows.comap hemb = I.lowerFieldLayer.rows :=
    Scheme.comap_rows_castAdd (S := I.lowerFieldLayer) (k := 2)
      (M := (I.lowerFieldLayer.admittedCatalogue 2 A).card)
      (r := fun i ↦ I.lowerFieldLayer.fieldRowOn 2
        (I.lowerFieldLayer.admittedCatalogue 2 A) (Scheme.entryOn _ i))
      (h := I.not_univ_two_le_lowerFieldLayer)
  have e2 : I.lowerFieldLayer.rows.comap hlow = I.amalgam.rows := Scheme.comap_rows_fieldLayer
  have hsp1 : I.lowerFieldLayer.toCellScheme.IsSourcePrefix (I.admLayer A).toCellScheme
      (Fin.castAdd _) ((univ : Finset (Fin 3)), 1) :=
    ⟨hemb, Scheme.appendFullCellsScheme_scope_castAdd _ _ _,
      fun d hd ↦ ⟨⟨d, Scheme.lt_card_of_mem_below (fun h ↦ absurd h.2 (by omega)) hd⟩, rfl⟩⟩
  have hone (U : Finset (Fin 3)) (hU : I.lowerFieldLayer.rows.CappedLift (X := (U, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨subset_univ _, le_rfl⟩) :
      (I.admLayer A).rows.CappedLift (X := (U, 1)) (Y := ((univ : Finset (Fin 3)), 1))
        ⟨subset_univ _, le_rfl⟩ := by
    refine (hsp1.cappedLift_iff _ le_rfl).mp ?_
    change ((I.admLayer A).rows.comap hemb).CappedLift _
    rw [e1]
    exact hU
  have hle (z : Fin 3) (j : ℕ) (hj : j ≤ #(univ.erase z)) : j ≤ 2 := by
    rw [card_erase_of_mem (mem_univ z)] at hj
    simpa using hj
  have hwf : (I.admLayer A).IsWellFormed :=
    Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isWellFormed_lowerFieldLayer two_pos (by omega)
  have hfull (z : Fin 3) (hlift1 : I.lowerFieldLayer.rows.CappedLift (X := (univ.erase z, 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩)
      (hlift2 : (I.admLayer A).rows.CappedLift (X := (univ.erase z, 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) (j : ℕ) (hj : j ≤ 2) :
      (I.admLayer A).rows.CappedLift (X := (univ.erase z, j)) (Y := ((univ : Finset (Fin 3)), j))
        ⟨erase_subset _ _, le_rfl⟩ := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact hwf.isWellFormed.cappedLift _ (Or.inl rfl) _
    · exact hone _ hlift1
    · exact hlift2
  refine CellScheme.Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last 2)
    (b := Fin.castSucc (Fin.last 1)) (mem_univ _) (mem_univ _) I.subset_or_subset
    I.erase_last_mem_faces I.erase_castSucc_mem_faces (fun X Y hX hY hXY hYne ↦ ?_)
    (fun j hj ↦ hfull _ (I.cappedLift_lowerFieldLayer hxyH hxH hyH) hL j (hle _ j hj))
    (fun j hj ↦ hfull _ (I.cappedLift_lowerFieldLayer hxyH.symm hyH hxH) hR j (hle _ j hj))
  have h : I.amalgam.toCellScheme.IsSourcePrefix (I.admLayer A).toCellScheme
      (fun d ↦ Fin.castAdd _ (Fin.castAdd _ d)) Y := by
    refine ⟨hemb.comp hlow, fun t ↦
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _), fun d hd ↦ ?_⟩
    have hsc : (I.admLayer A).toCellScheme.scope d ≠ univ := fun he ↦
      hYne (subset_antisymm (subset_univ _) (he ▸ hd.1))
    induction d using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hsc
    | left d =>
      induction d using Fin.addCases with
      | right i =>
        exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hsc
      | left a => exact ⟨a, rfl⟩
  refine h.cappedLift_of_isBountiful ?_ hX hY hXY le_rfl
  have hc : (I.admLayer A).rows.comap h.isLowerEmbedding = I.amalgam.rows := by
    change (((I.admLayer A).rows.comap hemb).comap hlow) = _
    rw [e1, e2]
  rw [hc]
  exact I.isBountiful

/-- **Legality below the full grade of the admitted layer**, from the two coatom lifts. -/
theorem isLegalBelowFullGrade_admLayer (hA0 : A fun _ ↦ ⊥)
    (hL : (I.admLayer A).rows.CappedLift (X := (univ.erase (Fin.last 2), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩)
    (hR : (I.admLayer A).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 2))
      (Y := ((univ : Finset (Fin 3)), 2)) ⟨erase_subset _ _, le_rfl⟩) :
    (I.admLayer A).IsLegalBelowFullGrade where
  isWellFormed := Scheme.isWellFormed_fieldLayerOn (hS := I.not_univ_two_le_lowerFieldLayer)
    I.isWellFormed_lowerFieldLayer two_pos (by omega)
  isCoded := Scheme.isCoded_admittedFieldLayer (Scheme.isCoded_fieldLayer I.amalgam.isCoded)
  isConsistent := Scheme.isConsistent_admittedFieldLayer I.isConsistent_lowerFieldLayer
  isBountiful := isBountiful_admLayer hL hR
  grade_lt d := by
    induction d using Fin.addCases with
    | left e =>
      exact (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_lt
        ((I.lowerFieldLayer_grade_le e).trans_lt (by omega))
    | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨C, j⟩ := X
    have hj0 : 0 < j := hX.2.1
    by_cases hC : C = univ
    · subst hC
      rcases (show j = 1 ∨ j = 2 by simp only at hX2; omega) with rfl | rfl
      · obtain ⟨i, -⟩ := Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
          (S := I.amalgam.toScheme) (k := 1) (p := fun _ ↦ ⊥)
          (CellScheme.Rows.isLawfulBelow_const_bot _))
        exact ⟨Fin.castAdd _ (Fin.natAdd _ i),
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
            (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)⟩
      · exact Scheme.exists_gradedIndex_eq_admittedFieldLayer hA0
    · obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq _ hX hC
      exact ⟨Fin.castAdd _ (Fin.castAdd _ d),
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ d).trans hd)⟩

/-! ### An admission of states, read on the copies -/

variable {Adm : (Fin I.left.card → Label.{u}) → (Fin I.right.card → Label.{u}) → Prop}

variable (I Adm) in
/-- **The admission on labellings of the lower layer**: the copies of the two coatom types. -/
def AdmL (e : Fin I.lowerFieldLayer.card → Label.{u}) : Prop :=
  Adm (fun z ↦ e (I.privCell z)) (fun z ↦ e (I.donCell z))

variable (I) in
/-- The labels of the two coatom types agree at the cells of the common face. -/
theorem label_rootL (x : Fin I.face.card) : I.left.label (rootL x) = I.right.label (rootR x) :=
  (StageType.label_faceCell I.restrictFace_face_left x).trans
    (StageType.label_faceCell I.restrictFace_face_right x).symm

/-- The copies of a cell of the common face are one cell of the lower layer. -/
theorem privCell_rootL (x : Fin I.face.card) : I.privCell (rootL x) = I.donCell (rootR x) :=
  congrArg (Fin.castAdd _) (faceCell_rootL x)

/-- **The admission passes to the orbit code.** -/
theorem admL_code
    (hS : IsStateAdmission (rootL (I := I)) rootR 2 I.left.rows.IsLawful I.right.rows.IsLawful
      Adm) {W : Fin I.lowerFieldLayer.card → Label.{u}} (hW : AdmL I Adm W) :
    AdmL I Adm (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsp : I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W = W :=
    funext fun d ↦ CellScheme.splice_of_le (I.lowerFieldLayer_grade_le d)
  rw [hsp]
  have hw := isWitness_orbitMap 2 W
  exact hS.comp hw.monotone hw.map_bot (fun x ↦ hw.visibilityReplace_comm x 2
    (by rw [stepSuppressor_of_le le_rfl]; exact le_top) 2 le_rfl) hW

section Provisions

variable (hS : IsStateAdmission (rootL (I := I)) rootR 2 I.left.rows.IsLawful
  I.right.rows.IsLawful Adm)
include hS

/-- **The provision at the cap `⊥` from the context coatom.** -/
theorem botProvisionL_leftH (hst : Adm I.left.label I.right.label)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      AdmL I Adm (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsT := isLawful_privOf hf
  obtain ⟨sD, hsD, hroot, -, hadm⟩ := hS.context (isSelfVisible_bot 2) I.left.isLawful
    I.right.isLawful (label_rootL I) hst hsT (fun _ ↦ by simp)
  obtain ⟨W, hW, hWT, hWD⟩ := exists_isLawful_lower_two hsT hsD
    (rootAgree_of fun x ↦ (hroot x).symm)
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, admL_code hS ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hWT z
  · change Adm (fun z ↦ W (I.privCell z)) (fun z ↦ W (I.donCell z))
    rw [funext hWT, funext hWD]
    exact hadm

/-- **The provision at the cap `⊥` from the donor coatom.** -/
theorem botProvisionL_rightH (hst : Adm I.left.label I.right.label)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d)) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      AdmL I Adm (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsD := isLawful_donOf hf
  obtain ⟨sT, hsT, hroot, -, hadm⟩ := hS.donor (isSelfVisible_bot 2) I.left.isLawful
    I.right.isLawful (label_rootL I) hst hsD (fun _ ↦ by simp)
  obtain ⟨W, hW, hWT, hWD⟩ := exists_isLawful_lower_two hsT hsD (rootAgree_of hroot)
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, admL_code hS ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
      (Coatom.univ_map_right (m := 1)) hd
    exact hWD z
  · change Adm (fun z ↦ W (I.privCell z)) (fun z ↦ W (I.donCell z))
    rw [funext hWT, funext hWD]
    exact hadm

/-- **The provision at a positive cap from the context coatom**, through the two-coatom lift. -/
theorem capProvisionL_leftH (htwo : I.HasTwoCoatomLift) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    (hbh : ⊥ < h) {a : Fin I.lowerFieldLayer.card → Label.{u}}
    (ha : I.lowerFieldLayer.rows.IsLawful a) (hA : AdmL I Adm a)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.last 2), 2), W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      AdmL I Adm (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsT := isLawful_privOf hf
  have hL := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hR := isLawful_donOf (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hy (x : Fin I.face.card) : a (I.privCell (rootL x)) = a (I.donCell (rootR x)) := by
    rw [privCell_rootL]
  have hagT (z : Fin I.left.card) : min (f (I.privCell z)) h = min (a (I.privCell z)) h :=
    hfa _ (privCell_mem_below z)
  obtain ⟨sD, hsD, hroot, hsDa, hadm⟩ := hS.context hh hL hR hy hA hsT hagT
  obtain ⟨W, hW, hWT, hWD, hWa⟩ := htwo h hh hbh _ sD hsT hsD
    (rootAgree_of fun x ↦ (hroot x).symm) a ha hagT hsDa
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hWa d, admL_code hS ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_left
      (Coatom.univ_map_left (m := 1)) hd
    exact hWT z
  · change Adm (fun z ↦ W (I.privCell z)) (fun z ↦ W (I.donCell z))
    rw [funext hWT, funext hWD]
    exact hadm

/-- **The provision at a positive cap from the donor coatom**, through the two-coatom lift. -/
theorem capProvisionL_rightH (htwo : I.HasTwoCoatomLift) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    (hbh : ⊥ < h) {a : Fin I.lowerFieldLayer.card → Label.{u}}
    (ha : I.lowerFieldLayer.rows.IsLawful a) (hA : AdmL I Adm a)
    {f : Fin I.lowerFieldLayer.card → Label.{u}}
    (hf : I.lowerFieldLayer.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      (fun d ↦ f d))
    (hfa : ∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
      min (f d) h = min (a d) h) :
    ∃ W : Fin I.lowerFieldLayer.card → Label.{u},
      I.lowerFieldLayer.rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ I.lowerFieldLayer.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2),
        W d = f d) ∧
      (∀ d, I.lowerFieldLayer.toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      AdmL I Adm (orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsD := isLawful_donOf hf
  have hL := isLawful_privOf (ha.isLawfulBelow (univ.erase (Fin.last 2), 2))
  have hR := isLawful_donOf (ha.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2))
  have hy (x : Fin I.face.card) : a (I.privCell (rootL x)) = a (I.donCell (rootR x)) := by
    rw [privCell_rootL]
  have hagD (z : Fin I.right.card) : min (f (I.donCell z)) h = min (a (I.donCell z)) h :=
    hfa _ (donCell_mem_below z)
  obtain ⟨sT, hsT, hroot, hsTa, hadm⟩ := hS.donor hh hL hR hy hA hsD hagD
  obtain ⟨W, hW, hWT, hWD, hWa⟩ := htwo h hh hbh sT _ hsT hsD (rootAgree_of hroot) a ha hsTa hagD
  refine ⟨W, hW.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ hWa d, admL_code hS ?_⟩
  · obtain ⟨z, rfl⟩ := exists_faceCell_of_mem_below I.restrictFace_right
      (Coatom.univ_map_right (m := 1)) hd
    exact hWD z
  · change Adm (fun z ↦ W (I.privCell z)) (fun z ↦ W (I.donCell z))
    rw [funext hWT, funext hWD]
    exact hadm

end Provisions

/-! ### The admitted completion -/

section Completion

variable (hS : IsStateAdmission (rootL (I := I)) rootR 2 I.left.rows.IsLawful
  I.right.rows.IsLawful Adm) (hst : Adm I.left.label I.right.label) (htwo : I.HasTwoCoatomLift)

include hS hst htwo in
/-- **Legality below the full grade of the admitted layer of an admission of states.** -/
theorem isLegalBelowFullGrade_admLayerL : (I.admLayer (AdmL I Adm)).IsLegalBelowFullGrade :=
  isLegalBelowFullGrade_admLayer hS.bot
    (Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isConsistent_lowerFieldLayer hS.bot (erase_ne_univH _) exists_gradedIndex_left_twoH
      (I.cappedLift_lowerFieldLayer hxyH hxH hyH) (fun _ hf ↦ botProvisionL_leftH hS hst hf)
      (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionL_leftH hS htwo hh hbh ha hA hf hfa))
    (Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := I.not_univ_two_le_lowerFieldLayer)
      I.isConsistent_lowerFieldLayer hS.bot (erase_ne_univH _) exists_gradedIndex_right_twoH
      (I.cappedLift_lowerFieldLayer hxyH.symm hyH hxH) (fun _ hf ↦ botProvisionL_rightH hS hst hf)
      (fun _ hh _ hbh _ ha hA _ hf hfa ↦ capProvisionL_rightH hS htwo hh hbh ha hA hf hfa))

/-- Every cell of the admitted layer lies below `(univ, 2)`. -/
theorem mem_below_admLayer (d : Fin (I.admLayer A).card) :
    d ∈ (I.admLayer A).toCellScheme.below ((univ : Finset (Fin 3)), 2) := by
  refine ⟨subset_univ _, ?_⟩
  induction d using Fin.addCases with
  | left e =>
    refine (Scheme.appendFullCellsScheme_grade_castAdd _ _ _ e).trans_le ?_
    exact I.lowerFieldLayer_grade_le e
  | right i => exact (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

include hS hst in
/-- **A lawful labelling of the admitted layer extending the glued labels.** -/
theorem exists_isLawful_admLayerL :
    ∃ q : Fin (I.admLayer (AdmL I Adm)).card → Label.{u},
      (I.admLayer (AdmL I Adm)).rows.IsLawful q ∧
      ∀ d, q (Fin.castAdd _ (Fin.castAdd _ d)) = I.amalgam.label d := by
  obtain ⟨r, hr, hrp⟩ := Scheme.exists_isLawful_fieldLayer (S := I.amalgam.toScheme) (k := 1)
    (hS := I.not_univ_le 1) I.amalgam.isLawful
  have hAr : AdmL I Adm r := by
    change Adm (fun z ↦ r (I.privCell z)) (fun z ↦ r (I.donCell z))
    have e1 : (fun z ↦ r (I.privCell z)) = I.left.label :=
      funext fun z ↦ (hrp _).trans (StageType.label_faceCell _ z)
    have e2 : (fun z ↦ r (I.donCell z)) = I.right.label :=
      funext fun z ↦ (hrp _).trans (StageType.label_faceCell _ z)
    rw [e1, e2]
    exact hst
  have hb : orbitCode 2 (I.lowerFieldLayer.toCellScheme.splice 2 (fun _ ↦ ⊥) r) ∈
      I.lowerFieldLayer.admittedCatalogue 2 (AdmL I Adm) :=
    Scheme.mem_admittedCatalogue.mpr ⟨Scheme.orbitCode_splice_bot_mem_catalogue
      (hr.isLawfulBelow _), admL_code hS hAr⟩
  obtain ⟨q, hq, hqp⟩ := Scheme.exists_isLawfulBelow_fieldLayerOn
    (hS := I.not_univ_two_le_lowerFieldLayer) Scheme.admittedCatalogue_subset hb
  refine ⟨fun d ↦ q ⟨d, mem_below_admLayer d⟩,
    CellScheme.Rows.isLawful_of_isLawfulBelow_of_forall (X := ((univ : Finset (Fin 3)), 2))
      hq mem_below_admLayer, fun d ↦ ?_⟩
  exact (hqp _ (I.lowerFieldLayer_grade_le _)).trans (hrp d)

theorem exists_old_eq_admLayer {d : Fin (I.admLayer A).card}
    (hd : (I.admLayer A).toCellScheme.scope d ≠ univ) :
    ∃ a, Fin.castAdd _ (Fin.castAdd _ a) = d := by
  induction d using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hd
  | left d =>
    induction d using Fin.addCases with
    | right i =>
      exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hd
    | left a => exact ⟨a, rfl⟩

/-- **The admitted completion of an admission of states.** -/
noncomputable def admCompletion : CompletionBelowFullGrade I where
  scheme := I.admLayer (AdmL I Adm)
  embed := (Fin.castAddOrderEmb _).trans (Fin.castAddOrderEmb _)
  isLowerEmbedding := (Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2 _
      (fun i ↦ I.lowerFieldLayer.fieldRowOn 2 _ (Scheme.entryOn _ i))
      I.not_univ_two_le_lowerFieldLayer).comp
    (Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1))
  scope_embed d := (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
    (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _)
  comap_rows := by
    have hle2 := Scheme.isLowerEmbedding_castAdd (S := I.lowerFieldLayer) 2 _
      (fun i ↦ I.lowerFieldLayer.fieldRowOn 2
        (I.lowerFieldLayer.admittedCatalogue 2 (AdmL I Adm)) (Scheme.entryOn _ i))
      I.not_univ_two_le_lowerFieldLayer
    have hle1 := Scheme.isLowerEmbedding_fieldLayer I.amalgam.toScheme 1 (I.not_univ_le 1)
    have e1 : (I.admLayer (AdmL I Adm)).rows.comap hle2 = I.lowerFieldLayer.rows :=
      Scheme.comap_rows_castAdd (S := I.lowerFieldLayer) (k := 2)
        (M := (I.lowerFieldLayer.admittedCatalogue 2 (AdmL I Adm)).card)
        (r := fun i ↦ I.lowerFieldLayer.fieldRowOn 2
          (I.lowerFieldLayer.admittedCatalogue 2 (AdmL I Adm)) (Scheme.entryOn _ i))
        (h := I.not_univ_two_le_lowerFieldLayer)
    have e2 : I.lowerFieldLayer.rows.comap hle1 = I.amalgam.rows := Scheme.comap_rows_fieldLayer
    change ((I.admLayer (AdmL I Adm)).rows.comap hle2).comap hle1 = _
    rw [e1, e2]
  mem_range_embed z hz := by
    obtain ⟨a, rfl⟩ := exists_old_eq_admLayer hz
    exact ⟨a, rfl⟩
  faces_eq := rfl
  isLegalBelowFullGrade := isLegalBelowFullGrade_admLayerL hS hst htwo
  label := Classical.choose (exists_isLawful_admLayerL hS hst)
  isLawful := (Classical.choose_spec (exists_isLawful_admLayerL hS hst)).1
  label_embed d := (Classical.choose_spec (exists_isLawful_admLayerL hS hst)).2 d

/-- **Recognition in the admitted completion**: in every lawful labelling with an old cell of
grade `2` of the context copy at `⊤`, the copies satisfy the admission. -/
theorem admL_of_isLawful {o : Fin I.left.card} (ho : I.left.toCellScheme.grade o = 2)
    {q : Fin (admCompletion hS hst htwo).scheme.card → Label.{u}}
    (hq : (admCompletion hS hst htwo).scheme.rows.IsLawful q)
    (hqo : q ((admCompletion hS hst htwo).embed (StageType.faceCell I.restrictFace_left o)) = ⊤) :
    Adm (fun z ↦ q ((admCompletion hS hst htwo).embed (StageType.faceCell I.restrictFace_left z)))
      (fun z ↦ q ((admCompletion hS hst htwo).embed
        (StageType.faceCell I.restrictFace_right z))) := by
  have hx₀ : I.lowerFieldLayer.toCellScheme.grade (I.privCell o) = 2 := by
    rw [Scheme.appendFullCellsScheme_grade_castAdd, StageType.grade_faceCell]
    exact ho
  obtain ⟨a, -, hAa, σ, hσ, hσ0, hc, hold⟩ :=
    Scheme.exists_admitted_image (hS := I.not_univ_two_le_lowerFieldLayer) (A := AdmL I Adm)
      hS.bot I.lowerFieldLayer_grade_le (hq.isLawfulBelow _) hx₀ hqo
  have h := hS.comp hσ hσ0 hc hAa
  have e1 : (fun z ↦ σ (a (I.privCell z))) =
      fun z ↦ q ((admCompletion hS hst htwo).embed (StageType.faceCell I.restrictFace_left z)) :=
    funext fun z ↦ (hold _).symm
  have e2 : (fun z ↦ σ (a (I.donCell z))) =
      fun z ↦ q ((admCompletion hS hst htwo).embed (StageType.faceCell I.restrictFace_right z)) :=
    funext fun z ↦ (hold _).symm
  change Adm (fun z ↦ σ (a (I.privCell z))) (fun z ↦ σ (a (I.donCell z))) at h
  rw [e1, e2] at h
  exact h

end Completion

end VaughtConjecture.Seed

end

-- VaughtConjecture.Continuation.TwoCoatomLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TwoFaceLift
-- import VaughtConjecture.Continuation.StableRecoveryDonorLive

/-!
# The two-coatom lift on the lower layer

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved.  **`Seed.hasTwoCoatomLift`: every seed on three points has the
two-coatom lift** (`Seed.HasTwoCoatomLift`), at every positive cap self-visible at `2`, with no
further hypothesis.

The proof is the two-face lift at the grade one (`Seed.twoFaceLift_one`, module
`VaughtConjecture.Extension.TwoFaceLift`) with its ambient a lawful labelling of the layer at the
grade `1` rather than a catalogue entry at the grade `2`: that proof uses of the catalogue entry
only its lawfulness, of the cap only `IsSelfVisible 1` and `⊥ < γ`, and of the prescription only
its lawfulness at the grade `1` below each coatom
(`Seed.twoFaceLift_one_of_isLawful`).  The boundary owner-capped lift is the one of that proof:

1. **The serving cell.**  If the ambient stays below the cap below `(univ, 1)` it is its own
   extension.  Otherwise availability gives a new cell `u` of graded index `(univ, 1)` with the
   ambient at least the cap there, and a witness bounded by the grade `1` carries the row `S` of
   `u` to the ambient capped at the cap.
2. **No owner is needed.**  The source cap `h₁` is the least value of `S` on the saturated cells;
   an old cell where the glued prescription exceeds the cap is saturated, so `S` is at least `h₁`
   there, since every value of a row of the layer at the grade `1` is self-visible at `1`.  This
   is the cell serving the glued labelling, kept above the cap.
3. **The aligned encoding** of the glued prescription relative to `S` at `h₁`, lawful below each
   coatom at the grade `1`; **the extension** along `S` (`Scheme.extendsFromBoundary_fieldLayer`);
   **the aligned decoding**, a witness bounded by the grade `1`.

The extension below `(univ, 1)` is then glued with the prescription over the coatoms at the grade
`2` (`CellScheme.Rows.IsLawfulBelow.glue₃`, as in `Seed.exists_isLawfulBelow_of_twoFaceLift`), and
on three points every cell of the lower layer lies below `(univ, 2)`.

So the admitted layer with a donor, both coatoms live at grade `1`, is legal below the full grade
under the raise and the capped exact lift alone (`Seed.isLegalBelowFullGrade_donorLayer_live'`),
and the h2 assembly at two points no longer rests on the two-coatom lift
(`H2.hasTwoCoatomLift_two`, module `VaughtConjecture.Continuation.H2Two`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Seed

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

/-- The rows of the new cells of the layer at the grade `1` are never `⊤`. -/
private theorem rowBelow_ne_top_one' {u : Fin (I.tower 1).card}
    (hu : (I.tower 1).toCellScheme.gradedIndex u = (univ, 1))
    (d : (I.tower 1).toCellScheme.below (univ, 1)) :
    (I.tower 1).rows.rowBelow u hu d ≠ ⊤ := by
  obtain ⟨i, rfl⟩ := Scheme.exists_natAdd_eq (S := I.tower 0) (k := 1)
    (hS := I.not_univ_succ_le_tower 0) hu
  exact (Scheme.isShort_ne_top_row_fieldLayer (hS := I.not_univ_succ_le_tower 0) i _).2

/-- **The two-face lift at the grade one along a lawful ambient.**  Along every lawful labelling
`a` of the layer at the grade `1`, at every cap `γ` self-visible at `1` with `⊥ < γ`, a labelling
`w` of the amalgam lawful below both coatoms at the grade `1` and agreeing with `a` capped at `γ`
on the old cells of grade `1` extends through the layer at the grade `1`, unchanged at the old
cells of grade `1`, to a labelling lawful below `(univ, 1)` agreeing with `a` capped at `γ`.  The
proof is that of `Seed.twoFaceLift_one`. -/
theorem twoFaceLift_one_of_isLawful {a : Fin (I.tower 1).card → Label.{u}}
    (haL : (I.tower 1).rows.IsLawful a) {γ : Label.{u}} (hγ1 : IsSelfVisible 1 γ)
    (hγbot : ⊥ < γ) (w : Fin I.amalgam.card → Label.{u})
    (hwx : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), 1) (fun d ↦ w d))
    (hwy : I.amalgam.rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), 1)
      (fun d ↦ w d))
    (hag1 : ∀ d, I.amalgam.toCellScheme.grade d ≤ 1 →
      min (w d) γ = min (a (I.towerEmbed 1 d)) γ) :
    ∃ r : (I.tower 1).toCellScheme.below (univ, 1) → Label.{u},
      (I.tower 1).rows.IsLawfulBelow (univ, 1) r ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ 1),
        r ⟨I.towerEmbed 1 d, I.towerEmbed_mem_below hd⟩ = w d) ∧
      ∀ e, min (r e) γ = min (a e) γ := by
  classical
  set q : (I.tower 1).toCellScheme.below (univ, 1) → Label.{u} := fun e ↦ a e with hq_def
  have hq : (I.tower 1).rows.IsLawfulBelow (univ, 1) q := haL.isLawfulBelow _
  have hwf := (I.isWellFormed_tower 1 (by omega)).isWellFormed
  have hgr1 (e : Fin (I.tower 1).card) (he : e ∈ (I.tower 1).toCellScheme.below (univ, 1)) :
      (I.tower 1).toCellScheme.grade e = 1 := le_antisymm he.2 (hwf.grade_pos e)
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
  obtain ⟨μ, hμ, hhμ⟩ := exists_isSuccPrelimit_lt (I.rowBelow_ne_top_one' hu' e₀)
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
      (hwX : I.amalgam.rows.IsLawfulBelow (univ.erase x, 1) fun d ↦ w d)
      (hcov : ∀ e, e ∈ (I.tower 1).toCellScheme.below (univ.erase x, 1) →
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 1) ∨
          e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 1)) :
      (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ f e := by
    have hsX : (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ S' e :=
      hS'law.mono (X := (univ.erase x, 1)) ⟨subset_univ _, le_rfl⟩
    have hpX : (I.tower 1).rows.IsLawfulBelow (univ.erase x, 1) fun e ↦ P e := by
      rw [I.isLawfulBelow_tower_iff (ne_univ_erase x)]
      simp only [hP]
      exact hwX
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

/-- **The two-coatom lift at the grade two along a lawful ambient.**  Along every lawful labelling
`a` of the layer at the grade `1`, at every cap `h` self-visible at `2` with `⊥ < h`, a labelling
`w` of that layer lawful below both coatoms at the grade `2` and agreeing with `a` capped at `h`
on their cells is, after a change at the new cells only, lawful below `(univ, 2)` and agrees with
`a` capped at `h` there.  As `Seed.exists_isLawfulBelow_of_twoFaceLift` at `j = 1`, through
`Seed.twoFaceLift_one_of_isLawful`. -/
theorem exists_isLawfulBelow_two_of_isLawful {a : Fin (I.tower 1).card → Label.{u}}
    (haL : (I.tower 1).rows.IsLawful a) {h : Label.{u}} (hh : IsSelfVisible 2 h) (hbot : ⊥ < h)
    {w : Fin (I.tower 1).card → Label.{u}}
    (hwx : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.last (m + 1)), 2) fun e ↦ w e)
    (hwy : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last m)), 2)
      fun e ↦ w e)
    (hag : ∀ e, e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 2) ∨
      e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 2) →
        min (w e) h = min (a e) h) :
    ∃ g : Fin (I.tower 1).card → Label.{u},
      (I.tower 1).rows.IsLawfulBelow (univ, 2) (fun e ↦ g e) ∧
      (∀ e, e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 2) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 2) →
          g e = w e) ∧
      ∀ e ∈ (I.tower 1).toCellScheme.below (univ, 2), min (g e) h = min (a e) h := by
  classical
  have hx : Fin.last (m + 1) ∈
      ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))) :=
    mem_insert_self _ _
  have hy : Fin.castSucc (Fin.last m) ∈
      ({Fin.last (m + 1), Fin.castSucc (Fin.last m)} : Finset (Fin (m + 2))) :=
    mem_insert_of_mem (mem_singleton_self _)
  have hxy : Fin.last (m + 1) ≠ Fin.castSucc (Fin.last m) := last_ne_castSucc
  have hwx₀ := (I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase _)).mp hwx
  have hwy₀ := (I.isLawfulBelow_tower_iff (g := w) (ne_univ_erase _)).mp hwy
  have hag₀ (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ 1) :
      min (w (I.towerEmbed 1 d)) h = min (a (I.towerEmbed 1 d)) h :=
    hag _ ((I.scope_subset_or hx hy hxy d).imp
      (fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, Nat.le_succ_of_le hd⟩)
      fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, Nat.le_succ_of_le hd⟩)
  obtain ⟨r, hr, hrw, hra⟩ := I.twoFaceLift_one_of_isLawful haL (hh.mono (by omega)) hbot
    (fun d ↦ w (I.towerEmbed 1 d))
    (by exact hwx₀.mono (X := (univ.erase _, 1)) ⟨subset_rfl, by omega⟩)
    (by exact hwy₀.mono (X := (univ.erase _, 1)) ⟨subset_rfl, by omega⟩) hag₀
  -- The glued labelling: the two-face lift below `(univ, 1)`, `w` elsewhere.
  obtain ⟨g, hgr, hgw⟩ : ∃ g : Fin (I.tower 1).card → Label.{u},
      (∀ e (he : e ∈ (I.tower 1).toCellScheme.below (univ, 1)), g e = r ⟨e, he⟩) ∧
      ∀ e, e ∉ (I.tower 1).toCellScheme.below (univ, 1) → g e = w e :=
    ⟨fun e ↦ if he : e ∈ (I.tower 1).toCellScheme.below (univ, 1) then r ⟨e, he⟩ else w e,
      fun e he ↦ dite_eq_left he, fun e he ↦ dite_eq_right he⟩
  have hgb (e : Fin (I.tower 1).card)
      (he : e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last (m + 1)), 2) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), 2)) :
      g e = w e := by
    by_cases hej : e ∈ (I.tower 1).toCellScheme.below (univ, 1)
    · rw [hgr e hej]
      have hsc : (I.tower 1).toCellScheme.scope e ≠ univ := fun hu ↦ he.elim
        (fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1)))
        fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1))
      obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsc
      exact hrw d ((I.grade_towerEmbed 1 d).symm.trans_le hej.2)
    · exact hgw e hej
  refine ⟨g, Rows.IsLawfulBelow.glue₃ (U := (univ.erase (Fin.last (m + 1)), 1 + 1))
    (V := (univ, 1)) (W := (univ.erase (Fin.castSucc (Fin.last m)), 1 + 1)) ?_ ?_ ?_
    (I.mem_below_cover_tower hx hy hxy), hgb, fun e he ↦ ?_⟩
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

end VaughtConjecture.Seed

namespace VaughtConjecture.Seed

open Finset Label CellScheme

variable {α : Ordinal.{u}}

/-- **The two-coatom lift holds for every seed on three points.**  At every positive cap `h`
self-visible at `2`, lawful labellings `sT` and `sD` of the two coatom types agreeing at the cells
of the common face, both agreeing capped at `h` with the copies of a lawful labelling `a` of the
lower layer, extend to a lawful labelling of the lower layer equal to `sT` and `sD` on the copies
and agreeing with `a` capped at `h` everywhere: glue `sT` and `sD` on the amalgam
(`Seed.exists_isLawful_glue₂`), carry the gluing to the old cells of the lower layer, and apply
`Seed.exists_isLawfulBelow_two_of_isLawful`; every cell of the lower layer lies below
`(univ, 2)`. -/
theorem hasTwoCoatomLift (I : Seed.{u} α 1) : I.HasTwoCoatomLift := by
  classical
  intro h hh hbot sT sD hsT hsD hroot a ha hT hD
  obtain ⟨w, hw, hwL, hwR⟩ := exists_isLawful_glue₂ hsT hsD hroot
  set W₀ : Fin (I.tower 1).card → Label.{u} :=
    Function.extend (I.towerEmbed 1) w (fun _ ↦ ⊥) with hW₀_def
  have hWe (d : Fin I.amalgam.card) : W₀ (I.towerEmbed 1 d) = w d :=
    (I.towerEmbed 1).injective.extend_apply _ _ _
  have hWx : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.last 2), 2) fun e ↦ W₀ e := by
    rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]
    simpa only [hWe] using hw.isLawfulBelow (univ.erase (Fin.last 2), 2)
  have hWy : (I.tower 1).rows.IsLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
      fun e ↦ W₀ e := by
    rw [I.isLawfulBelow_tower_iff (ne_univ_erase _)]
    simpa only [hWe] using hw.isLawfulBelow (univ.erase (Fin.castSucc (Fin.last 1)), 2)
  -- The old cells agree with the ambient capped at `h`: each is a copy of a cell of a coatom.
  have hold (d : Fin I.amalgam.card) : min (w d) h = min (a (I.towerEmbed 1 d)) h := by
    rcases I.mem_visibleCells_or d with hd | hd
    · obtain ⟨z, rfl⟩ := Scheme.exists_faceCell_eq
        (StageType.comap_toScheme_of_restrictFace I.restrictFace_left) hd
      change min (w (StageType.faceCell I.restrictFace_left z)) h = min (a (I.privCell z)) h
      rw [hwL, hT]
    · obtain ⟨z, rfl⟩ := Scheme.exists_faceCell_eq
        (StageType.comap_toScheme_of_restrictFace I.restrictFace_right) hd
      change min (w (StageType.faceCell I.restrictFace_right z)) h = min (a (I.donCell z)) h
      rw [hwR, hD]
  have hag (e : Fin (I.tower 1).card)
      (he : e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.last 2), 2) ∨
        e ∈ (I.tower 1).toCellScheme.below (univ.erase (Fin.castSucc (Fin.last 1)), 2)) :
      min (W₀ e) h = min (a e) h := by
    have hsc : (I.tower 1).toCellScheme.scope e ≠ univ := fun hu ↦ he.elim
      (fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1)))
      fun h' ↦ ne_univ_erase _ (univ_subset_iff.mp (hu.ge.trans h'.1))
    obtain ⟨d, rfl⟩ := I.mem_range_towerEmbed 1 e hsc
    rw [hWe]
    exact hold d
  obtain ⟨g, hg, hgw, hga⟩ := I.exists_isLawfulBelow_two_of_isLawful ha hh hbot hWx hWy hag
  have hall (e : Fin (I.tower 1).card) : e ∈ (I.tower 1).toCellScheme.below (univ, 2) :=
    ⟨subset_univ _, I.lowerFieldLayer_grade_le e⟩
  have hcopy (d : Fin I.amalgam.card) : g (I.towerEmbed 1 d) = w d := by
    rw [hgw _ ((I.scope_subset_or (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) last_ne_castSucc d).imp
      (fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, I.grade_le_two d⟩)
      fun hsc ↦ I.towerEmbed_mem_below_iff.mpr ⟨hsc, I.grade_le_two d⟩), hWe]
  exact ⟨g, hg.isLawful hall, fun z ↦ (hcopy _).trans (hwL z),
    fun z ↦ (hcopy _).trans (hwR z), fun e ↦ hga e (hall e)⟩

/-- **The admitted completion with a donor, both coatoms live at grade `1`**, with the two-coatom
lift discharged (`Seed.hasTwoCoatomLift`): `Seed.isLegalBelowFullGrade_donorLayer_live` under the
raise and the capped exact lift with root agreement only. -/
theorem isLegalBelowFullGrade_donorLayer_live' {I : Seed.{u} α 1} {c : I.DonorCap}
    (hT : I.left.IsLegal) (hD : I.right.IsLegal) (hb : I.left.toCellScheme.grade c.cap = 2)
    (hraise : c.HasRaiseFromLive) (hexact : c.HasExactLiftLive) :
    (I.donorLayer c).IsLegalBelowFullGrade :=
  isLegalBelowFullGrade_donorLayer_live hT hD hb hraise hexact I.hasTwoCoatomLift

end VaughtConjecture.Seed

end

-- VaughtConjecture.Continuation.H2Two
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2Collapse
-- import VaughtConjecture.Continuation.H2Engine
-- import VaughtConjecture.Continuation.TwoCoatomLift

/-!
# h2 at two points: the assembly

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).

`H2.exists_coface_two` gives coatom cutoff determination at one source-gap context on two points
from donor raising with the gap at the top grade `2` and the completion with the reading property
at the top grade `1`.  Donor raising with the gap is proved at lost point `1`
(`H2.donorRaising_two_one`) and whenever every root cell is low or a designated root top
(`H2.donorRaising_two_of_root`), from capped lifts and the band raise
(`H2.donorRaisingGap_of_cappedLift`).  The two-coatom lift `H2.hasTwoCoatomLift_two` is proved
(`Seed.hasTwoCoatomLift`).  The completion at the top grade `1` (`hone`) and donor raising at the
top grade `2` (`hDR`) are hypotheses of `H2.exists_coface_two`; donor raising at lost point `0`
with a root top, and so `H2.CoatomCutoffDeterminationTwo`, are not proved here.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-! ### The completion with the reading property -/

/-- The root cells of the coatom face carrying `⊤` and avoiding the lost point. -/
def rootTops {t' : StageType.{u} α 2} {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) (l : Fin 2) : Set (Fin p.card) :=
  {a | p.label a = ⊤ ∧ l ∉ t'.toCellScheme.scope (StageType.faceCell hp a)}

/-- **The state-level provisions at grade `2`**, from donor raising: the order law at the owner,
the frontier bound (`StageType.IsSourceGapContextAt.frontier_le`) and owner lowering
(`FieldAdmission.ownerLowering_of_isLegal`) come from the context. -/
theorem stateAdmission_two {t' : StageType.{u} α 2} (hleg : t'.IsLegal) {n : ℕ}
    {g : Fin n ↪ Fin 1} {l : Fin 2} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt 2 (g.trans Fin.castSuccEmb) l o r) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)}
    (hDR : DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
      tb.rows.IsLawful (rootTops hp l) Lo Tops) :
    IsStateAdmission (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
      tb.rows.IsLawful (SelfLowG o r 2 Lo Tops) := by
  refine selfLow_isStateAdmissionGap (rootTops hp l) (fun f hf ↦ ?_) (fun f hf a ha ↦ ?_) hDR
    (ownerLowering_of_isLegal hleg hp htbp hs.grade_owner Nat.one_pos (by omega) t'.grade_le)
  · have := hf.orderly o
    rwa [hs.grade_owner] at this
  · exact hs.frontier_le hf ((StageType.label_faceCell hp a).trans ha.1) ha.2

/-- **Donor raising with the gap at two points, from the root cells**: when every root cell is
low or a designated root top, from capped lifts into `tb` and the band raise
(`H2.donorRaisingGap_of_cappedLift`), every top cell of `tb` off the root and not determined by
the root being designated. -/
theorem donorRaising_two_of_root {t' : StageType.{u} α 2} {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p) {A : Set (Fin p.card)}
    {Lo Tops : Finset (Fin tb.card)} (hLo : ∀ x, tb.label x ≠ ⊤ → x ∈ Lo)
    (hTops : ∀ x, tb.label x = ⊤ → x ∉ tb.toScheme.visibleCells Fin.castSuccEmb →
      ¬ RootDet tb x → x ∈ Tops) (hroot : ∀ x, StageType.faceCell htbp x ∈ Lo ∨ x ∈ A) :
    DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
      tb.rows.IsLawful A Lo Tops := by
  have he := comap_toScheme_of_restrictFace htbp
  have hcls : ∀ d, d ∈ Lo ∨ d ∈ Tops ∨ (∃ x, StageType.faceCell htbp x = d) ∨
      IsRootDet (StageType.faceCell htbp) tb.rows.IsLawful d := by
    intro d
    by_cases hdt : tb.label d = ⊤
    swap
    · exact .inl (hLo d hdt)
    by_cases hdv : d ∈ tb.toScheme.visibleCells Fin.castSuccEmb
    · obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq he hdv
      exact .inr (.inr (.inl ⟨i, hi⟩))
    by_cases hdr : RootDet tb d
    · refine .inr (.inr (.inr fun W W' hW hW' hag ↦ hdr W W' hW hW' fun y hy ↦ ?_))
      obtain ⟨i, rfl⟩ := Scheme.exists_faceCell_eq he hy
      exact hag i
    · exact .inr (.inl (hTops d hdt hdv hdr))
  have hmap : ∀ {ν : Label.{u} → Label.{u}}, IsWitness (stepSuppressor 2) ν → (∀ x, x ≤ ν x) →
      ∀ {W : Fin tb.card → Label.{u}}, tb.rows.IsLawful W → tb.rows.IsLawful fun d ↦ ν (W d) :=
    fun hν hle _ hW ↦ hW.map_of_apply_eq_bot tb.grade_le hν fun d h0 ↦ le_bot_iff.mp (h0 ▸ hle _)
  exact @donorRaisingGap_of_cappedLift _ _ _ _ _ _ _ _ _ _ _
    (hasCappedLifts_of_isLegal hp htbleg htbp Nat.one_pos one_lt_two le_rfl tb.grade_le) hmap
    hroot hcls

/-- **Donor raising with the gap at two points, lost point `1`** (proved): every cell of the
coatom face avoids the lost point, so every root cell is low or a designated root top. -/
theorem donorRaising_two_one {t' : StageType.{u} α 2} {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {Lo Tops : Finset (Fin tb.card)} (hLo : ∀ x, tb.label x ≠ ⊤ → x ∈ Lo)
    (hTops : ∀ x, tb.label x = ⊤ → x ∉ tb.toScheme.visibleCells Fin.castSuccEmb →
      ¬ RootDet tb x → x ∈ Tops) :
    DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
      tb.rows.IsLawful (rootTops hp 1) Lo Tops := by
  refine donorRaising_two_of_root hp htbleg htbp hLo hTops fun x ↦ ?_
  by_cases hx : p.label x = ⊤
  · refine .inr ⟨hx, ?_⟩
    simp [StageType.scope_faceCell, Fin.ext_iff]
  · exact .inl (hLo _ (by rwa [StageType.label_faceCell]))

/-- **The two-coatom lift** on the canonical lower layer of the seed of two legal stage types on
two points with one common face (`Seed.HasTwoCoatomLift`; every seed on three points has it,
`Seed.hasTwoCoatomLift`). -/
theorem hasTwoCoatomLift_two {t' : StageType.{u} α 2} (hleg : t'.IsLegal) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p) :
    (Seed.ofCoatoms hleg htbleg hp htbp).HasTwoCoatomLift :=
  Seed.hasTwoCoatomLift _

/-- **The admitted completion at two points and grade `2`**, from the state-level provisions of
the clause and the two-coatom lift: the canonical layer at grade `1` of the amalgam, then the
admitted field layer at grade `2` on the states satisfying the clause (`Seed.admCompletion`). -/
theorem exists_completion_of_stateAdmission {t' : StageType.{u} α 2} (hleg : t'.IsLegal)
    {o r : Fin t'.card} (ho : t'.toCellScheme.grade o = 2) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {Lo Tops : Finset (Fin tb.card)} (hTops : ∀ x ∈ Tops, tb.label x = ⊤)
    (hA : IsStateAdmission (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
      tb.rows.IsLawful (SelfLowG o r 2 Lo Tops)) :
    ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
      RecProp F o r 2 Lo Tops := by
  have hst : SelfLowG o r 2 Lo Tops t'.label tb.label := fun t ht _ ↦ (hTops t ht).symm ▸ le_top
  exact ⟨Seed.admCompletion (I := Seed.ofCoatoms hleg htbleg hp htbp) hA hst
    (hasTwoCoatomLift_two hleg hp htbleg htbp), fun q hq hqo ↦
      Seed.admL_of_isLawful (I := Seed.ofCoatoms hleg htbleg hp htbp) hA hst
        (hasTwoCoatomLift_two hleg hp htbleg htbp) ho hq hqo⟩

/-- At lost point `1`, every root cell is low or a designated root top. -/
theorem root_one {p : StageType.{u} α 1} {tb : StageType.{u} α 2} {t' : StageType.{u} α 2}
    (hp : restrictFace Fin.castSuccEmb t' = some p)
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo : Finset (Fin tb.card)}
    (hLo : ∀ x, tb.label x ≠ ⊤ → x ∈ Lo) (x : Fin p.card) :
    StageType.faceCell htbp x ∈ Lo ∨ x ∈ rootTops hp 1 := by
  by_cases hx : p.label x = ⊤
  · refine .inr ⟨hx, ?_⟩
    simp [StageType.scope_faceCell, Fin.ext_iff]
  · exact .inl (hLo _ (by rwa [StageType.label_faceCell]))

/-- **The completion with the reading property**, from the case of top grade `1` (`hone`) and
donor raising with the gap at top grade `2` (`hDR`). -/
theorem exists_completion_recProp {t' : StageType.{u} α 2} (hleg : t'.IsLegal) {K n : ℕ}
    {g : Fin n ↪ Fin 1} {l : Fin 2} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) l o r) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {Lo Tops : Finset (Fin tb.card)}
    (hTops : ∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ K ∧
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb)
    (hTops' : ∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops)
    (hone : K = 1 → ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
      RecProp F o r K Lo Tops)
    (hDR : K = 2 → (∀ x, tb.label x = ⊤ → x ∉ tb.toScheme.visibleCells Fin.castSuccEmb →
      ¬ RootDet tb x → x ∈ Tops) →
      DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
        tb.rows.IsLawful (rootTops hp l) Lo Tops) :
    ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
      RecProp F o r K Lo Tops := by
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hK2 : K ≤ 2 := hs.grade_owner ▸ t'.grade_le o
  rcases (show K = 1 ∨ K = 2 by omega) with rfl | rfl
  · exact hone rfl
  · exact exists_completion_of_stateAdmission hleg hs.grade_owner hp htbleg htbp
      (fun x hx ↦ (hTops x hx).1) (stateAdmission_two hleg hs hp htbp
        (hDR rfl fun x h1 h3 h4 ↦ hTops' x h1 (tb.grade_le x) h3 h4))

/-! ### h2 at one context on two points -/

/-- **h2 at one source-gap context on two points**, given donor raising with the gap at the coatom
face for every legal coface (used at the top grade `2`). -/
theorem exists_coface_two {K n : ℕ} {t' : StageType.{u} α 2} {g : Fin n ↪ Fin 1}
    {p : StageType.{u} α 1} (hα : Order.IsSuccLimit α) (hleg : t'.IsLegal) {l : Fin 2}
    {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) l o r)
    (hp : restrictFace Fin.castSuccEmb t' = some p)
    (hDR : K = 2 → ∀ {tb : StageType.{u} α 2}, tb.IsLegal →
      ∀ htbp : restrictFace Fin.castSuccEmb tb = some p, ∀ {Lo Tops : Finset (Fin tb.card)},
      (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) → (∀ x, tb.label x = ⊤ →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops) →
      DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 2 t'.rows.IsLawful
        tb.rows.IsLawful (rootTops hp l) Lo Tops)
    (hone : K = 1 → ∀ {tb : StageType.{u} α 2} (htbleg : tb.IsLegal)
      (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x ∈ Lo, tb.label x ≠ ⊤) → (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ 1 ∧
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ 1 →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops) →
      ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
        RecProp F o r 1 Lo Tops)
    {tb : StageType.{u} α 2} (htbleg : tb.IsLegal)
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {d : StageType.{u} α (n + 1)}
    (hd : restrictFace (extendByLast g) tb = some d) (hdK : d.topGrade ≤ K) :
    ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
      ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
        IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d := by
  have hα' := hα.isSuccPrelimit
  set Lo : Finset (Fin tb.card) := univ.filter fun x ↦ tb.label x ≠ ⊤
  have := Classical.decPred (RootDet tb)
  set Tops : Finset (Fin tb.card) := ((univ.filter fun x ↦ tb.label x = ⊤ ∧
    tb.toCellScheme.grade x ≤ K) \ tb.toScheme.visibleCells Fin.castSuccEmb) \
      (univ.filter (RootDet tb))
  have hLo : ∀ x ∈ Lo, tb.label x ≠ ⊤ := fun x hx ↦ (mem_filter.mp hx).2
  have hTops : ∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ K ∧
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb := by
    intro x hx
    simp only [Tops, mem_sdiff, mem_filter, mem_univ, true_and] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩
  have hmem : ∀ x, tb.label x = ⊤ → x ∈ tb.toScheme.visibleCells (extendByLast g) →
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops := by
    intro x hxt hxv hxr hxd
    have hg : tb.toCellScheme.grade x ≤ K := by
      obtain ⟨i, rfl⟩ := Scheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hd) hxv
      have hdi : d.label i = ⊤ := (StageType.label_faceCell hd i).symm.trans hxt
      exact (StageType.grade_faceCell hd i).trans_le ((grade_le_topGrade hdi).trans hdK)
    simp [Tops, hxt, hg, hxr, hxd]
  obtain ⟨F, hF⟩ := exists_completion_recProp hleg hs hp htbleg htbp hTops
    (fun x h1 h2 h3 h4 ↦ by simp [Tops, h1, h2, h3, h4])
    (fun hK ↦ by
      subst hK
      exact hone rfl htbleg htbp hLo (fun x hx ↦ by simp [Lo, hx]) hTops
        fun x h1 h2 h3 h4 ↦ by simp [Tops, h1, h2, h3, h4])
    fun hK hT ↦ hDR hK htbleg htbp (fun x hx ↦ by simp [Lo, hx]) hT
  obtain ⟨c, δ, hc, hδlab, hδ, hcδ⟩ := exists_cutoff K hα tb
  have hR := F.restrictFace_right_completion hα'
  refine ⟨F.completion hα', ⟨F.isLegal_completion hα', F.restrictFace_left_completion hα'⟩, hR,
    δ, hδ, ?_⟩
  have hd' : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) (F.completion hα') = some d := by
    rw [← extendByLast_trans, ← restrictFace_trans _ _ _ hR]
    exact hd
  refine isDeterminedWithin_of_key (F.restrictFace_left_completion hα') hd'
    fun ℓ hℓ hleft hcap ↦ key_completion F hα' hs.label_owner hs.label_lost hF hc hδlab hcδ hLo
      hmem ℓ hℓ hleft hcap

/-! ### Lost point last -/

/-- **Coatom cutoff determination for source-gap contexts on two points with the lost point
last**: `H2.CoatomCutoffDeterminationTwo` for the contexts whose lost point is the point `1`, off
the coatom face.  This is the case of the castSucc coatom form
(`Realization.CoatomCutoffDetermination.exists_coface_castSucc`) with the lost point last. -/
def CoatomCutoffDeterminationTwoLast : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α 2) (g : Fin n ↪ Fin 1)
    (p : StageType.{u} α 1), Order.IsSuccLimit α → t'.IsLegal →
    (∃ o r, t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) 1 o r) →
    restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, ∀ d : StageType.{u} α (n + 1),
      restrictFace (extendByLast g) tb = some d → d.topGrade ≤ K →
        ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
          ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
            IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.H2General
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2Two

/-!
# h2 at every arity, with the lost point last

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; the three general-arity inputs below are hypotheses of the
implications.

**The target** (`H2.CoatomCutoffDeterminationLast`): the coatom form of cutoff determination
(`Realization.CoatomCutoffDetermination`) for source-gap contexts with the lost point
last (`StageType.IsSourceGapContextLast`), on `k + 1` points.

**The implication** (`H2.coatomCutoffDeterminationLast_of_hasRecCompletions`): the target follows
from completions with the reading property (`H2.HasRecCompletions`): for every legal source-gap
context `t'` with the lost point last and every legal coface `tb` of its coatom face, and every
designation (non-top cells low; top cells of grade at most `K` off the root and not determined by
the root designated), a completion below the full grade of the seed of `t'` and `tb` whose lawful
labellings with the owner at `⊤` satisfy the clause (`H2.RecProp`).  The rest (designation,
cutoff, the coface `F.completion`, the key step `H2.key_completion`) holds at every arity.

**The three general-arity inputs** (`H2.coatomCutoffDeterminationLast_of_inputs`, through
`H2.hasRecCompletions_of`), on the grade-`K` faces (`H2.LawfulAt`: lawful below `(univ, K)`, `⊥`
above): donor raising with the gap (`H2.DonorRaisingAt`), owner lowering (`H2.OwnerLoweringAt`),
and the engine (`H2.AdmittedCompletionsAt`: an admission of states between the grade-`K` faces
gives the completion).  The order law at the owner and the frontier bound there are compiled
(`H2.frontier_le_lawfulAt`, through the extension at the cap `⊥`, `H2.exists_ext_bot_at`).

**At two points** the completions are `H2.exists_completion_recProp` at the lost point `1`, given
the case of top grade `1` (its hypothesis `hone`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

/-! ### The grade-`K` faces -/

/-- The **grade-`K` faces** of a stage type: labellings lawful below `(univ, K)` and `⊥` above. -/
def LawfulAt {α : Ordinal.{u}} {m : ℕ} (t : StageType.{u} α m) (K : ℕ)
    (W : Fin t.card → Label.{u}) : Prop :=
  t.rows.IsLawfulBelow ((univ : Finset (Fin m)), K) (fun d ↦ W d) ∧
    ∀ d, ¬ t.toCellScheme.grade d ≤ K → W d = ⊥

/-- Truncating above `K` a labelling lawful below `(univ, j)`, `K ≤ j`, gives a grade-`K` face. -/
theorem lawfulAt_trunc {α : Ordinal.{u}} {n K j : ℕ} {t : StageType.{u} α n}
    {f : Fin t.card → Label.{u}}
    (hf : t.rows.IsLawfulBelow ((univ : Finset (Fin n)), j) (fun d ↦ f d)) (hKj : K ≤ j) :
    LawfulAt t K (fun d ↦ if t.toCellScheme.grade d ≤ K then f d else ⊥) := by
  refine ⟨?_, fun d hd ↦ ite_eq_right hd⟩
  have h := hf.mono (X := ((univ : Finset (Fin n)), K)) ⟨subset_rfl, hKj⟩
  exact (CellScheme.Rows.isLawfulBelow_congr fun d hd ↦ (ite_eq_left hd.2).symm).mp h

/-- A grade-`K` face extends at the cap `⊥` to a lawful labelling, unchanged at the grades at most
`K` (bountifulness from `(univ, K)` to `(univ, m)`). -/
theorem exists_ext_bot_at {α : Ordinal.{u}} {m K : ℕ} {t : StageType.{u} α m} (hleg : t.IsLegal)
    (hK0 : 0 < K) (hKm : K ≤ m) {W : Fin t.card → Label.{u}} (hW : LawfulAt t K W) :
    ∃ W', t.rows.IsLawful W' ∧ ∀ d, t.toCellScheme.grade d ≤ K → W' d = W d := by
  have hle : (((univ : Finset (Fin m)), K) : Finset (Fin m) × ℕ) ≤ ((univ : Finset (Fin m)), m) :=
    ⟨subset_rfl, hKm⟩
  obtain ⟨q', hq', -, hq'w⟩ := (CellScheme.Rows.cappedLift_iff_forall_exists hle).mp
    (hleg.isBountiful ⟨t.univ_mem_faces, hK0, by simpa using hKm⟩
      ⟨t.univ_mem_faces, hK0.trans_le hKm, by simp⟩ hle) ⊥ (isSelfVisible_bot m)
    (fun d ↦ W d) (fun _ ↦ ⊥) hW.1 (CellScheme.Rows.isLawfulBelow_const_bot _) (fun _ ↦ by simp)
  have hall (d : Fin t.card) : d ∈ t.toCellScheme.below ((univ : Finset (Fin m)), m) :=
    ⟨subset_univ _, t.grade_le d⟩
  exact ⟨fun d ↦ q' ⟨d, hall d⟩, hq'.isLawful hall, fun d hd ↦ hq'w ⟨d, subset_univ _, hd⟩⟩

/-- A cell **determined by the root on the grade-`K` faces**: two grade-`K` faces agreeing at
the root cells agree at it. -/
def RootDetAt {α : Ordinal.{u}} {m : ℕ} (t : StageType.{u} α (m + 1)) (K : ℕ)
    (x : Fin t.card) : Prop :=
  ∀ s s' : Fin t.card → Label.{u}, LawfulAt t K s → LawfulAt t K s' →
    (∀ y ∈ t.toScheme.visibleCells Fin.castSuccEmb, s y = s' y) → s x = s' x

/-- A cell of grade at most `K` determined by the root on the grade-`K` faces is determined by the
root (truncate lawful labellings above `K`). -/
theorem rootDet_of_rootDetAt {α : Ordinal.{u}} {m K : ℕ} {t : StageType.{u} α (m + 1)}
    {x : Fin t.card}
    (hx : t.toCellScheme.grade x ≤ K) (h : RootDetAt t K x) : RootDet t x := by
  classical
  intro s s' hs hs' hag
  have htr (q : Fin t.card → Label.{u}) (hq : t.rows.IsLawful q) :
      LawfulAt t K fun d ↦ if t.toCellScheme.grade d ≤ K then q d else ⊥ := by
    refine ⟨?_, fun d hd ↦ ite_eq_right hd⟩
    convert hq.isLawfulBelow ((univ : Finset (Fin (m + 1))), K) using 1
    exact funext fun d ↦ ite_eq_left d.2.2
  have := h _ _ (htr s hs) (htr s' hs') fun y hy ↦ by
    split_ifs
    · exact hag y hy
    · rfl
  simpa [hx] using this

/-! ### The target and its input -/

/-- **Coatom cutoff determination for source-gap contexts with the lost point last**, on `k + 1`
points (the clause of `Realization.CoatomCutoffDetermination` for
`StageType.IsSourceGapContextLast`). -/
def CoatomCutoffDeterminationLast : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α (k + 1)) (g : Fin n ↪ Fin k)
    (p : StageType.{u} α k), Order.IsSuccLimit α → t'.IsLegal →
    (∃ o r, t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r) →
    restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, ∀ d : StageType.{u} α (n + 1),
      restrictFace (extendByLast g) tb = some d → d.topGrade ≤ K →
        ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
          ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
            IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

/-- **Completions with the reading property** at a source-gap context `t'` on `k + 1` points with
the lost point last, for every legal coface `tb` of its coatom face and every designation. -/
def HasRecCompletions (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)) (hleg : t'.IsLegal)
    (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r →
    ∀ {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)} (htbleg : tb.IsLegal)
      (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x ∈ Lo, tb.label x ≠ ⊤) → (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ K ∧
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDetAt tb K x → x ∈ Tops) →
      ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
        RecProp F o r K Lo Tops

/-! ### The implication -/

/-- **h2 at one context with the lost point last**, from completions with the reading property at
its arity. -/
theorem exists_coface_last {α : Ordinal.{u}} {K n k : ℕ} (hrec : HasRecCompletions.{u} k)
    {t' : StageType.{u} α (k + 1)} {g : Fin n ↪ Fin k} {p : StageType.{u} α k}
    (hα : Order.IsSuccLimit α) (hleg : t'.IsLegal) {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r)
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α (k + 1)}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {d : StageType.{u} α (n + 1)} (hd : restrictFace (extendByLast g) tb = some d)
    (hdK : d.topGrade ≤ K) :
    ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
      ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
        IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d := by
  have hα' := hα.isSuccPrelimit
  set Lo : Finset (Fin tb.card) := univ.filter fun x ↦ tb.label x ≠ ⊤
  have := Classical.decPred (RootDetAt tb K)
  set Tops : Finset (Fin tb.card) := ((univ.filter fun x ↦ tb.label x = ⊤ ∧
    tb.toCellScheme.grade x ≤ K) \ tb.toScheme.visibleCells Fin.castSuccEmb) \
      (univ.filter (RootDetAt tb K))
  have hLo : ∀ x ∈ Lo, tb.label x ≠ ⊤ := fun x hx ↦ (mem_filter.mp hx).2
  have hTops : ∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ K ∧
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb := by
    intro x hx
    simp only [Tops, mem_sdiff, mem_filter, mem_univ, true_and] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩
  have hmem : ∀ x, tb.label x = ⊤ → x ∈ tb.toScheme.visibleCells (extendByLast g) →
      x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDet tb x → x ∈ Tops := by
    intro x hxt hxv hxr hxd
    have hg : tb.toCellScheme.grade x ≤ K := by
      obtain ⟨i, rfl⟩ := Scheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hd) hxv
      have hdi : d.label i = ⊤ := (StageType.label_faceCell hd i).symm.trans hxt
      exact (StageType.grade_faceCell hd i).trans_le ((grade_le_topGrade hdi).trans hdK)
    have hxd' : ¬ RootDetAt tb K x := fun h ↦ hxd (rootDet_of_rootDetAt hg h)
    simp [Tops, hxt, hg, hxr, hxd']
  obtain ⟨F, hF⟩ := hrec t' hleg g hs hp htbleg htbp hLo (fun x hx ↦ by simp [Lo, hx]) hTops
    (fun x h1 h2 h3 h4 ↦ by
      have h4' : ¬ RootDetAt tb K x := fun h ↦ h4 (rootDet_of_rootDetAt h2 h)
      simp [Tops, h1, h2, h3, h4'])
    fun x h1 h2 h3 h4 ↦ by simp [Tops, h1, h2, h3, h4]
  obtain ⟨c, δ, hc, hδlab, hδ, hcδ⟩ := exists_cutoff K hα tb
  have hR := F.restrictFace_right_completion hα'
  refine ⟨F.completion hα', ⟨F.isLegal_completion hα', F.restrictFace_left_completion hα'⟩, hR,
    δ, hδ, ?_⟩
  have hd' : restrictFace (extendByLast (g.trans Fin.castSuccEmb)) (F.completion hα') = some d := by
    rw [← extendByLast_trans, ← restrictFace_trans _ _ _ hR]
    exact hd
  exact isDeterminedWithin_of_key (F.restrictFace_left_completion hα') hd'
    fun ℓ hℓ hleft hcap ↦ key_completion F hα' hs.label_owner hs.label_lost hF hc hδlab hcδ hLo
      hmem ℓ hℓ hleft hcap

/-- **h2 with the lost point last, from completions with the reading property** at every
arity. -/
theorem coatomCutoffDeterminationLast_of_hasRecCompletions
    (hrec : ∀ k, HasRecCompletions.{u} k) : CoatomCutoffDeterminationLast.{u} := by
  intro α K n k t' g p hα hleg ⟨o, r, hs⟩ hp tb ⟨htbleg, htbp⟩ d hd hdK
  exact exists_coface_last (hrec k) hα hleg hs hp htbleg htbp hd hdK

/-- The root cells of the coatom face carrying `⊤` (on `k + 1` points with the lost point last,
every root cell avoids the lost point). -/
def rootTops' {α : Ordinal.{u}} {k : ℕ} {t' : StageType.{u} α (k + 1)} {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) : Set (Fin p.card) :=
  {a | p.label a = ⊤ ∧ Fin.last k ∉ t'.toCellScheme.scope (StageType.faceCell hp a)}

/-- **The order law at the owner and the frontier bound on the grade-`K` faces** of a legal
source-gap context of grade `K`. -/
theorem frontier_le_lawfulAt {α : Ordinal.{u}} {K m n : ℕ} {t' : StageType.{u} α m}
    (hleg : t'.IsLegal) {h : Fin n ↪ Fin m} {l : Fin m} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K h l o r) {f : Fin t'.card → Label.{u}}
    (hf : LawfulAt t' K f) :
    IsSelfVisible K (f o) ∧ ∀ a, t'.label a = ⊤ → l ∉ t'.toCellScheme.scope a →
      frontierAt o r K f ≤ f a := by
  have ho : t'.toCellScheme.grade o ≤ K := hs.grade_owner.le
  have hr : t'.toCellScheme.grade r ≤ K := hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hKm : K ≤ m := hs.grade_owner ▸ t'.grade_le o
  refine ⟨?_, fun a ha hla ↦ ?_⟩
  · have := (CellScheme.Rows.isLawfulBelow_iff_forall.mp hf.1).1 o ⟨subset_univ _, ho⟩
    rwa [hs.grade_owner] at this
  obtain ⟨f', hf', hf'f⟩ := exists_ext_bot_at hleg hK0 hKm hf
  have hag : t'.toCellScheme.grade a ≤ K := hs.topGrade_eq ▸ grade_le_topGrade ha
  have := hs.frontier_le hf' ha hla
  unfold frontierAt
  rwa [hf'f o ho, hf'f r hr, hf'f _ hag] at this

/-! ### The general-arity inputs -/

/-- **Donor raising with the gap on the grade-`K` faces** at a source-gap context on `k + 1`
points with the lost point last (generalizing `H2.donorRaisingGap_oneFace` and
`H2.donorRaising_two_of_root`). -/
def DonorRaisingAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)), t'.IsLegal →
    ∀ (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r →
    ∀ {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)}, tb.IsLegal →
      ∀ (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDetAt tb K x → x ∈ Tops) →
      DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) K (LawfulAt t' K)
        (LawfulAt tb K) (rootTops' hp) (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops

/-- **Owner lowering on the grade-`K` faces** at a source-gap context on `k + 1` points with the
lost point last. -/
def OwnerLoweringAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)), t'.IsLegal →
    ∀ (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r →
    ∀ {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)}, tb.IsLegal →
      ∀ (htbp : restrictFace Fin.castSuccEmb tb = some p),
      OwnerLowering (StageType.faceCell hp) (StageType.faceCell htbp) o r K (LawfulAt t' K)
        (LawfulAt tb K)

/-- **The admitted completion on the grade-`K` faces** (the engine: the LOW row family at the
grades at least `max K` and the donor top grade): an admission of states between the grade-`K`
faces gives a completion below the full grade with the reading property. -/
def AdmittedCompletionsAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)) (hleg : t'.IsLegal)
    (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r →
    ∀ {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)} (htbleg : tb.IsLegal)
      (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x ∈ Lo, tb.label x ≠ ⊤) →
      (∀ x ∈ Tops, tb.label x = ⊤ ∧ tb.toCellScheme.grade x ≤ K ∧
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb) →
      IsStateAdmission (StageType.faceCell hp) (StageType.faceCell htbp) K (LawfulAt t' K)
        (LawfulAt tb K) (SelfLowG o r K (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops) →
      ∃ F : CompletionBelowFullGrade (Seed.ofCoatoms hleg htbleg hp htbp),
        RecProp F o r K Lo Tops

/-- **Completions with the reading property from the three general-arity inputs**: donor raising
and owner lowering on the grade-`K` faces give the admission of states of the clause there
(`H2.selfLow_isStateAdmissionGap`, with the order law and the frontier bound of
`H2.frontier_le_lawfulAt`), and the engine gives the completion. -/
theorem hasRecCompletions_of {k : ℕ} (hDR : DonorRaisingAt.{u} k) (hOL : OwnerLoweringAt.{u} k)
    (hEN : AdmittedCompletionsAt.{u} k) : HasRecCompletions.{u} k := by
  intro α K n t' hleg g o r hs p hp tb htbleg htbp Lo Tops hLo hLo' hTops _ hTops'
  refine hEN t' hleg g hs hp htbleg htbp hLo hTops ?_
  refine selfLow_isStateAdmissionGap (rootTops' hp) (fun _ hf ↦ (frontier_le_lawfulAt hleg hs hf).1)
    (fun _ hf a ha ↦ ?_) (hDR t' hleg g hs hp htbleg htbp hLo' hTops')
    (hOL t' hleg g hs hp htbleg htbp)
  exact (frontier_le_lawfulAt hleg hs hf).2 _ ((StageType.label_faceCell hp a).trans ha.1) ha.2

/-- **h2 with the lost point last from the three general-arity inputs** at every arity. -/
theorem coatomCutoffDeterminationLast_of_inputs (hDR : ∀ k, DonorRaisingAt.{u} k)
    (hOL : ∀ k, OwnerLoweringAt.{u} k) (hEN : ∀ k, AdmittedCompletionsAt.{u} k) :
    CoatomCutoffDeterminationLast.{u} :=
  coatomCutoffDeterminationLast_of_hasRecCompletions fun k ↦
    hasRecCompletions_of (hDR k) (hOL k) (hEN k)

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.H2GeneralRaise
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2General

/-!
# h2 at every arity: donor raising on the grade-`K` faces

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved, with no hypothesis beyond the designation.

**Donor raising with the gap on the grade-`K` faces** (`H2.donorRaisingAt`, the input
`H2.DonorRaisingAt` at every arity), generalizing `H2.donorRaisingGap_oneFace` (two points, grade
`1`) and `H2.donorRaising_two_of_root` (two points, grade `2`):
* the capped lift from the root (`H2.hasCappedLifts_lawfulAt`): bountifulness of the donor from
  the root face at the grade `min k K` to `(univ, K)`, the root cells of grade above `K` being `⊥`
  on both faces;
* witnesses bounded by `K` above the identity keep the grade-`K` faces (`H2.lawfulAt_map`);
* every cell of the donor is low, designated, a root cell, or determined by the root on the
  grade-`K` faces (`H2.RootDetAt`; cells of grade above `K` are `⊥` there);
* the band raise (`H2.donorRaisingGap_of_cappedLift`), with the low cells unfiltered, and then
  filtered at the grades at most `K` (the cells above are `⊥`: `H2.donorRaisingGap_congr_sup`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-- Donor raising with the gap passes between low sets with the same maxima on the served faces. -/
theorem donorRaisingGap_congr_sup {ιC ιD ιR : Type*} {rc : ιR → ιC} {rd : ιR → ιD} {K : ℕ}
    {C : (ιC → Label.{u}) → Prop} {D : (ιD → Label.{u}) → Prop} {A : Set ιR}
    {Lo Lo' Tops : Finset ιD} (hsup : ∀ W, D W → Lo.sup W = Lo'.sup W)
    (hDR : DonorRaisingGap rc rd K C D A Lo Tops) : DonorRaisingGap rc rd K C D A Lo' Tops := by
  intro h c hh hc R f hR hf hagr hA hgap
  obtain ⟨W, hW, hWr, hWR, hWt⟩ := hDR hh hc hR hf hagr hA fun t ht hlt ↦
    hgap t ht (by rwa [← hsup R hR])
  exact ⟨W, hW, hWr, hWR, fun t ht hRt ↦ by rw [← hsup W hW]; exact hWt t ht hRt⟩

/-- **Witnesses bounded by the grade `K` keep the grade-`K` faces.** -/
theorem lawfulAt_map {m K : ℕ} {t : StageType.{u} α m} {ν : Label.{u} → Label.{u}}
    (hν : IsWitness (stepSuppressor K) ν) (hle : ∀ x, x ≤ ν x) {W : Fin t.card → Label.{u}}
    (hW : LawfulAt t K W) : LawfulAt t K (fun d ↦ ν (W d)) := by
  refine ⟨?_, fun d hd ↦ (congrArg ν (hW.2 d hd)).trans hν.map_bot⟩
  exact hW.1.map_of_apply_eq_bot (fun d ↦ d.2.2) hν fun d h0 ↦ le_bot_iff.mp (h0 ▸ hle _)

/-- **The capped lift from the root into the grade-`K` faces** (bountifulness of the donor from
the root face at the grade `min k K`). -/
theorem hasCappedLifts_lawfulAt {k K : ℕ} (hk : 0 < k) (hK0 : 0 < K) (hKk : K ≤ k + 1)
    {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α (k + 1)}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p) :
    HasCappedLifts (StageType.faceCell hp) (StageType.faceCell htbp) K (LawfulAt t' K)
      (LawfulAt tb K) := by
  classical
  intro h hh R f hR hf hagr
  obtain ⟨f', hf', hf'f⟩ := exists_ext_bot_at hleg hK0 hKk hf
  have hy := StageType.isLawful_comp_faceCell hp hf'
  obtain ⟨hfm, -⟩ := (StageType.restrictFace_eq_some_iff (t := tb) (f := Fin.castSuccEmb)).mp htbp
  have he := StageType.comap_toScheme_of_restrictFace htbp
  have hinj : Function.Injective (StageType.faceCell htbp) := by
    intro i j hij
    have := (tb.toScheme.cellMap Fin.castSuccEmb).injective hij
    exact Fin.cast_injective _ this
  set j := min k K with hj
  have hj0 : 0 < j := lt_min hk hK0
  set x : Fin tb.card → Label.{u} := Function.extend (StageType.faceCell htbp)
    (fun i ↦ f' (StageType.faceCell hp i)) (fun _ ↦ ⊥)
  have hx (i : Fin p.card) : x (StageType.faceCell htbp i) = f' (StageType.faceCell hp i) :=
    hinj.extend_apply _ _ i
  have hpX : tb.rows.IsLawfulBelow
      (Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), j)) (fun d ↦ x d) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ x).mp ?_
    convert hy.isLawfulBelow ((univ : Finset (Fin k)), j) using 2 with i
    exact hx i.1
  have hXY : Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), j) ≤
      ((univ : Finset (Fin (k + 1))), K) := ⟨subset_univ _, min_le_right _ _⟩
  have hX : Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), j) ∈
      tb.toCellScheme.gradedFaces := ⟨hfm, hj0, by simp [hj]⟩
  have hY : ((univ : Finset (Fin (k + 1))), K) ∈ tb.toCellScheme.gradedFaces :=
    ⟨tb.univ_mem_faces, hK0, by simpa using hKk⟩
  have hgr (i : Fin p.card) (hi : tb.toCellScheme.grade (StageType.faceCell htbp i) ≤ K) :
      tb.toCellScheme.grade (StageType.faceCell htbp i) ≤ j := by
    refine le_min ?_ hi
    rw [StageType.grade_faceCell]
    exact p.grade_le i
  have hlift := (CellScheme.Rows.cappedLift_iff_forall_exists hXY).mp
    (htbleg.isBountiful hX hY hXY) h hh (fun d ↦ x d) (fun d ↦ R d) hpX hR.1 (fun d ↦ ?_)
  rotate_left
  · have hvis : d.1 ∈ tb.toScheme.visibleCells Fin.castSuccEmb := by
      refine Scheme.mem_visibleCells.mpr fun y hy ↦ ?_
      have hy' : y ∈ (univ : Finset (Fin k)).map Fin.castSuccEmb := d.2.1 (mem_coe.mp hy)
      obtain ⟨i, -, hi⟩ := mem_map.mp hy'
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq he hvis
    have hdg : tb.toCellScheme.grade d.1 ≤ K := d.2.2.trans (min_le_right _ _)
    change min (R d.1) h = min (x d.1) h
    rw [← hi] at hdg ⊢
    change min (R (StageType.faceCell htbp i)) h = min (x (StageType.faceCell htbp i)) h
    have hg' : tb.toCellScheme.grade (StageType.faceCell htbp i) ≤ K := hdg
    have hgi : t'.toCellScheme.grade (StageType.faceCell hp i) ≤ K := by
      rw [StageType.grade_faceCell]
      rw [StageType.grade_faceCell] at hg'
      exact hg'
    rw [hx, hf'f _ hgi]
    exact (hagr i).symm
  obtain ⟨q', hq', hq'R, hq'p⟩ := hlift
  refine ⟨fun d ↦ if hd : d ∈ tb.toCellScheme.below ((univ : Finset (Fin (k + 1))), K) then
    q' ⟨d, hd⟩ else ⊥, ⟨?_, fun d hd ↦ dite_eq_right fun h' ↦ hd h'.2⟩, fun i ↦ ?_, fun d ↦ ?_⟩
  · convert hq' using 1
    exact funext fun d ↦ dite_eq_left d.2
  · by_cases hiK : tb.toCellScheme.grade (StageType.faceCell htbp i) ≤ K
    · have hvX : StageType.faceCell htbp i ∈ tb.toCellScheme.below
          (Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), j)) :=
        (CellScheme.mem_below _).mpr
          ⟨show tb.toCellScheme.scope (StageType.faceCell htbp i) ⊆
              (univ : Finset (Fin k)).map Fin.castSuccEmb by
            rw [StageType.scope_faceCell]; exact map_subset_map.mpr (subset_univ _),
          hgr i hiK⟩
      have := hq'p ⟨_, hvX⟩
      refine (dite_eq_left (Set.inclusion (tb.toCellScheme.below_mono hXY) ⟨_, hvX⟩).2).trans ?_
      refine this.trans ((hx i).trans (hf'f _ ?_))
      rw [StageType.grade_faceCell] at hiK ⊢
      exact hiK
    · refine (dite_eq_right fun h' ↦ hiK h'.2).trans (hf.2 _ ?_).symm
      rw [StageType.grade_faceCell] at hiK ⊢
      exact hiK
  · by_cases hd : d ∈ tb.toCellScheme.below ((univ : Finset (Fin (k + 1))), K)
    · exact (congrArg (min · h) (dite_eq_left hd)).trans (hq'R ⟨d, hd⟩)
    · refine (congrArg (min · h) (dite_eq_right hd)).trans ?_
      rw [hR.2 d fun h' ↦ hd ⟨subset_univ _, h'⟩]

/-- A stage type on no points has no cells. -/
theorem isEmpty_card_zero (p : StageType.{u} α 0) : IsEmpty (Fin p.card) := by
  refine ⟨fun i ↦ ?_⟩
  have h1 := p.isWellFormed.isWellFormed.grade_pos i
  have h2 := p.grade_le i
  omega

/-- **The capped lift from the root into the grade-`K` faces** at every arity (no root cells on
`0` points). -/
theorem hasCappedLifts_lawfulAt' {k K : ℕ} (hK0 : 0 < K) (hKk : K ≤ k + 1)
    {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α (k + 1)}
    (htbleg : tb.IsLegal) (htbp : restrictFace Fin.castSuccEmb tb = some p) :
    HasCappedLifts (StageType.faceCell hp) (StageType.faceCell htbp) K (LawfulAt t' K)
      (LawfulAt tb K) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := isEmpty_card_zero p
    intro h hh R f hR hf hagr
    exact ⟨R, hR, fun x ↦ isEmptyElim x, fun _ ↦ rfl⟩
  · exact hasCappedLifts_lawfulAt hk hK0 hKk hleg hp htbleg htbp

/-- **Donor raising with the gap on the grade-`K` faces** at a source-gap context on `k + 1`
points with the lost point last, at every arity (the input `H2.DonorRaisingAt`). -/
theorem donorRaisingAt (k : ℕ) : DonorRaisingAt.{u} k := by
  intro α K n t' hleg g o r hs p hp tb htbleg htbp Lo Tops hLo hTops
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hKk : K ≤ k + 1 := hs.grade_owner ▸ t'.grade_le o
  have he := StageType.comap_toScheme_of_restrictFace htbp
  -- every root cell is low or a root top
  have hroot (x : Fin p.card) : StageType.faceCell htbp x ∈ Lo ∨ x ∈ rootTops' hp := by
    by_cases hx : p.label x = ⊤
    · refine .inr ⟨hx, ?_⟩
      simp [StageType.scope_faceCell, Fin.ext_iff]
      omega
    · exact .inl (hLo _ (by rwa [StageType.label_faceCell]))
  have hcls : ∀ d, d ∈ Lo ∨ d ∈ Tops ∨ (∃ x, StageType.faceCell htbp x = d) ∨
      IsRootDet (StageType.faceCell htbp) (LawfulAt tb K) d := by
    intro d
    by_cases hdg : tb.toCellScheme.grade d ≤ K
    swap
    · exact .inr (.inr (.inr fun W W' hW hW' _ ↦ (hW.2 d hdg).trans (hW'.2 d hdg).symm))
    by_cases hdt : tb.label d = ⊤
    swap
    · exact .inl (hLo d hdt)
    by_cases hdv : d ∈ tb.toScheme.visibleCells Fin.castSuccEmb
    · obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq he hdv
      exact .inr (.inr (.inl ⟨i, hi⟩))
    by_cases hdr : RootDetAt tb K d
    · refine .inr (.inr (.inr fun W W' hW hW' hag ↦ hdr W W' hW hW' fun y hy ↦ ?_))
      obtain ⟨i, rfl⟩ := Scheme.exists_faceCell_eq he hy
      exact hag i
    · exact .inr (.inl (hTops d hdt hdg hdv hdr))
  have hDR := @donorRaisingGap_of_cappedLift _ _ _ _ _ _ _ _ _ _ _
    (hasCappedLifts_lawfulAt' hK0 hKk hleg hp htbleg htbp)
    (fun hν hle _ hW ↦ lawfulAt_map hν hle hW) hroot hcls
  have hsup : ∀ W, LawfulAt tb K W →
      Lo.sup W = (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K).sup W := by
    intro W hW
    refine le_antisymm (Finset.sup_le fun d hd ↦ ?_) (Finset.sup_mono (filter_subset _ _))
    by_cases hdg : tb.toCellScheme.grade d ≤ K
    · exact Finset.le_sup (f := W) (mem_filter.mpr ⟨hd, hdg⟩)
    · rw [hW.2 d hdg]
      exact bot_le
  exact @donorRaisingGap_congr_sup _ _ _ _ _ _ _ _ _ _ _ _ hsup hDR

/-- **h2 with the lost point last at every arity from owner lowering and the engine** on the
grade-`K` faces (donor raising is `H2.donorRaisingAt`). -/
theorem coatomCutoffDeterminationLast_of_ownerLowering_engine (hOL : ∀ k, OwnerLoweringAt.{u} k)
    (hEN : ∀ k, AdmittedCompletionsAt.{u} k) : CoatomCutoffDeterminationLast.{u} :=
  coatomCutoffDeterminationLast_of_inputs donorRaisingAt hOL hEN

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.LowGapRaise
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplay
-- import VaughtConjecture.Continuation.H2GeneralRaise
-- import VaughtConjecture.Extension.CappedDecoder

/-!
# The raise of the donor tops below a gap

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the donor face of the LOW
step from the private coatom); semantic contract, items 3, 4 and 8.

The donor face asked by the LOW step from the private coatom (literal on the root, agreeing with
the ambient donor face capped at the cap, reading every donor top off the root at least at the
prescribed private frontier) is built at every LOW family, with no tie premise.  A LOW family
bounds the top grade of the donor by the grade `K` (`StageType.IsLowFamily.topGrade_donor`); that
bound is used here.

**The donor-side source gap** (`StageType.visibilityReplace_rowAt_lt_of_top`).  The row of a cell
`Z` labelled `⊤` reads every top below `Z` above the replacements, at the grade of `Z`, of its
readings of the proper cells below `Z`.  A top of grade `j` gives a top cell of graded index
`(univ, j)` (`StageType.exists_top_cell_univ`, by completeness and availability).

**The raise map** (`Label.raiseMap`, `Label.isWitness_raiseMap`).  For a map `θ` fixing `⊥`,
monotone, commuting with visibility replacement at every threshold `k ≤ K` unconditionally and
keeping its bottom under every replacement, a threshold `θ_b` and a cap `c`, both self-visible at
`K`, the map `ρ` equal to `θ` at and below `θ_b`, to `max (θ v) c` above, and `⊥` where `θ` is
`⊥`, is a witness bounded by `K`.

**The raise through a top cell** (`StageType.exists_raised_at_top`).  For `W₁` lawful at `K` with
`W₁ Z ≠ ⊥` at a top cell `Z` of graded index `(univ, K)`, the raise map of the capped decoder of
`W₁` at `Z`, above the largest replaced reading of a proper cell, applied to the row of `Z`, reads
every proper cell `d` as `min (W₁ d) (W₁ Z)` and every other top `d` as
`max (min (W₁ d) (W₁ Z)) c`.

**Raising below a gap** (`H2.lawfulAt_raise_below`).  Let `R` be lawful at `K`, `j ≤ K`, and `h`
a label with every cell of grade in `(j, K]` read by `R` below `h`.  A labelling `W` lawful at
`j`, equal to `R` at the cells of grade at most `j` that `R` reads below `h`, and at least `h` at
those `R` reads at least at `h`, spliced with `R` above `j`, is lawful at `K`.

**The raise of the tops** (`StageType.exists_raised_tops`).  In a legal stage type of top grade at
most `K`, let `R` be lawful at `K` with a gap at a positive label `h`: every top read at least at
`h`, every proper cell of grade at most `K` below `h`.  For every `c` self-visible at `K`, some `W`
lawful at `K` equals `R` at every proper cell and reads every top at least at `c`: without tops
`W = R`; otherwise, with `j` the largest grade of a top, `R` truncated above `j` is raised through a
top cell of graded index `(univ, j)` and spliced with `R` above `j`.

**The donor face at every LOW family** (`StageType.IsLowFamily.exists_raised_of_gap`).  The
ambient donor face `R` has the gap at the cap `h` (the root tops are at least `h` through the
private face, which reads them at least at the frontier `c > h`).  Its raise at `c` agrees with
`R` capped at `h` and with the private face on the root capped at `c`, and the capped lift at `c`
from the root of the private face with this ambient (bountifulness of the donor) is literal on the
root, agrees with `R` capped at `h` at every donor cell, and reads every donor top off the root at
least at `c`.  The tie premise of `StageType.LowStepTie`, the self-visibility of the cap and a top
cell of graded index `(univ, K)` are not used; `StageType.IsLowFamily.exists_raised` (in
`VaughtConjecture.Continuation.LowStep`) and `StageType.lowStepTie_of_top` (in
`VaughtConjecture.Continuation.LowStepTie`) are this theorem.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

variable {K : ℕ}

open Classical in
/-- The **raise map**: `⊥` where `θ` is `⊥`, `θ` at and below the threshold `θb`, and `max (θ v) c`
above it. -/
noncomputable def raiseMap (θ : Label.{u} → Label.{u}) (θb c : Label.{u}) (v : Label.{u}) :
    Label.{u} :=
  if θ v = ⊥ then ⊥ else if v ≤ θb then θ v else max (θ v) c

variable {θ : Label.{u} → Label.{u}} {θb c : Label.{u}}

theorem raiseMap_of_bot {v : Label.{u}} (h : θ v = ⊥) : raiseMap θ θb c v = ⊥ := by
  simp [raiseMap, h]

theorem raiseMap_of_le {v : Label.{u}} (h0 : θ v ≠ ⊥) (h : v ≤ θb) : raiseMap θ θb c v = θ v := by
  simp [raiseMap, h0, h]

theorem raiseMap_of_lt {v : Label.{u}} (h0 : θ v ≠ ⊥) (h : θb < v) :
    raiseMap θ θb c v = max (θ v) c := by
  simp [raiseMap, h0, not_le.mpr h]

theorem le_raiseMap (v : Label.{u}) : θ v ≤ raiseMap θ θb c v := by
  by_cases h0 : θ v = ⊥
  · rw [h0]; exact bot_le
  by_cases h : v ≤ θb
  · rw [raiseMap_of_le h0 h]
  · rw [raiseMap_of_lt h0 (not_le.mp h)]; exact le_max_left _ _

theorem raiseMap_eq_bot_iff {v : Label.{u}} : raiseMap θ θb c v = ⊥ ↔ θ v = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (h ▸ le_raiseMap v), raiseMap_of_bot⟩

/-- **The raise map is a witness bounded by `K`.** -/
theorem isWitness_raiseMap (hθm : Monotone θ) (hθ0 : θ ⊥ = ⊥)
    (hθc : ∀ k ≤ K, ∀ i ≤ k, ∀ x, θ (visibilityReplace k i x) = visibilityReplace k i (θ x))
    (hθb0 : ∀ x, θ x = ⊥ → ∀ k i, i ≤ k → θ (visibilityReplace k i x) = ⊥)
    (hb : IsSelfVisible K θb) (hc : IsSelfVisible K c) :
    IsWitness (stepSuppressor K) (raiseMap θ θb c) where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := raiseMap_of_bot hθ0
  monotone x y hxy := by
    by_cases hx0 : θ x = ⊥
    · rw [raiseMap_of_bot hx0]; exact bot_le
    have hy0 : θ y ≠ ⊥ := fun h ↦ hx0 (le_bot_iff.mp (h ▸ hθm hxy))
    by_cases hy : y ≤ θb
    · rw [raiseMap_of_le hx0 (hxy.trans hy), raiseMap_of_le hy0 hy]; exact hθm hxy
    · rw [raiseMap_of_lt hy0 (not_le.mp hy)]
      by_cases hx : x ≤ θb
      · rw [raiseMap_of_le hx0 hx]; exact (hθm hxy).trans (le_max_left _ _)
      · rw [raiseMap_of_lt hx0 (not_le.mp hx)]; exact max_le_max (hθm hxy) le_rfl
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ K
    · by_cases hx0 : θ x = ⊥
      · rw [raiseMap_of_bot hx0, raiseMap_of_bot (hθb0 x hx0 k i hi), visibilityReplace_bot]
      have hR0 : θ (visibilityReplace k i x) ≠ ⊥ := by
        rw [hθc k hk i hi x, Ne, visibilityReplace_eq_bot_iff]; exact hx0
      by_cases hxb : x ≤ θb
      · have hRb : visibilityReplace k i x ≤ θb :=
          (monotone_visibilityReplace hi hxb).trans_eq ((hb.mono hk).visibilityReplace_eq i)
        rw [raiseMap_of_le hR0 hRb, raiseMap_of_le hx0 hxb, hθc k hk i hi x]
      · have hlt := not_le.mp hxb
        rw [raiseMap_of_lt hR0 (lt_visibilityReplace_of_lt hi (hb.mono hk) hlt),
          raiseMap_of_lt hx0 hlt, hθc k hk i hi x,
          (monotone_visibilityReplace hi).map_max, (hc.mono hk).visibilityReplace_eq i]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff, raiseMap_eq_bot_iff] at hx
      rw [raiseMap_of_bot (hθb0 x hx k i hi), raiseMap_of_bot hx, visibilityReplace_bot]

end VaughtConjecture.Label

/-! ### The donor-side source gap and a top cell of full scope -/

namespace VaughtConjecture.StageType

open Finset Label

variable {α : Ordinal.{u}} {n : ℕ}

/-- **The source gap at a top cell**: in a stage type `t`, the row of a cell `Z` labelled `⊤`
reads every cell `x` below `Z` labelled `⊤` strictly above the replacement, at the grade of `Z`,
of its reading of every cell `y` below `Z` with a proper label.  The labels below `Z` are the
images of the row of `Z` under the witness of the locality of the labels at `Z`, which commutes
with the replacement; a proper label has a proper replacement.  At a top cell of the donor of
graded index `(univ, K)` this is the source gap through which a raising of the donor tops at the
tie can read them apart from the proper donor cells. -/
theorem visibilityReplace_rowAt_lt_of_top {t : StageType.{u} α n} {Z : Fin t.card}
    (hZ : t.label Z = ⊤) {x y : Fin t.card}
    (hx : x ∈ t.toCellScheme.below (t.toCellScheme.gradedIndex Z))
    (hy : y ∈ t.toCellScheme.below (t.toCellScheme.gradedIndex Z)) (hxt : t.label x = ⊤)
    (hyt : t.label y ≠ ⊤) :
    visibilityReplace (t.toCellScheme.grade Z) (t.toCellScheme.grade Z) (t.rowAt Z y) <
      t.rowAt Z x := by
  obtain ⟨g, σ, hσ, heq⟩ := t.isLawful.locality Z
  have hread (d : Fin t.card) (hd : d ∈ t.toCellScheme.below (t.toCellScheme.gradedIndex Z)) :
      min (t.label d) (t.label Z) = min (σ (t.rowAt Z d)) (g (t.toCellScheme.grade d)) := by
    rw [Scheme.rowAt_of_mem hd]
    exact heq ⟨d, hd⟩
  have hgZ : g (t.toCellScheme.grade Z) = ⊤ := by
    have h := (hread Z (t.toCellScheme.mem_below_gradedIndex Z)).symm
    rw [hZ, min_self] at h
    exact (_root_.min_eq_top.mp h).2
  have hlab (d : Fin t.card) (hd : d ∈ t.toCellScheme.below (t.toCellScheme.gradedIndex Z)) :
      t.label d = σ (t.rowAt Z d) := by
    have h := hread d hd
    have hgd : g (t.toCellScheme.grade d) = ⊤ :=
      top_le_iff.mp (hgZ ▸ hσ.antitone (show t.toCellScheme.grade d ≤ t.toCellScheme.grade Z
        from hd.2))
    rwa [hZ, min_top_right, hgd, min_top_right] at h
  refine lt_of_not_ge fun hle ↦ hyt ?_
  have h1 : σ (t.rowAt Z x) ≤ σ (visibilityReplace (t.toCellScheme.grade Z)
      (t.toCellScheme.grade Z) (t.rowAt Z y)) := hσ.monotone hle
  rw [← hlab x hx, hxt, hσ.visibilityReplace_comm _ _ (by rw [hgZ]; exact le_top) _ le_rfl,
    ← hlab y hy, top_le_iff, visibilityReplace_eq_top_iff] at h1
  exact h1

/-- **A top of grade `K` gives a top cell of graded index `(univ, K)`**, in a legal stage type:
completeness gives a cell of that graded index, and availability of the labels one labelled `⊤`. -/
theorem exists_top_cell_univ {t : StageType.{u} α n} (ht : t.IsLegal) {x : Fin t.card}
    (hx : t.label x = ⊤) :
    ∃ Z, t.label Z = ⊤ ∧ t.toCellScheme.gradedIndex Z = (univ, t.toCellScheme.grade x) := by
  have hg : t.toCellScheme.grade x ≤ #(univ : Finset (Fin n)) := by
    rw [card_univ, Fintype.card_fin]
    exact t.grade_le x
  obtain ⟨u₀, hu₀⟩ := (isLegal_iff.mp ht).2.2 (univ, t.toCellScheme.grade x)
    ⟨t.univ_mem_faces, t.isWellFormed.isWellFormed.grade_pos x, hg⟩
  have hsc : t.toCellScheme.scope x ⊆ t.toCellScheme.scope u₀ := by
    rw [show t.toCellScheme.scope u₀ = univ from congrArg Prod.fst hu₀]
    exact subset_univ _
  obtain ⟨Z, hZ, hxZ⟩ := t.isLawful.availability x u₀ hsc (congrArg Prod.snd hu₀).symm
  rw [hx, top_le_iff] at hxZ
  exact ⟨Z, hxZ, hZ.trans hu₀⟩

end VaughtConjecture.StageType

/-! ### The raise through a top cell -/

namespace VaughtConjecture.StageType

open Finset Label H2

variable {α : Ordinal.{u}} {n K : ℕ}

/-- **The raise through the template, capped at the top cell.**  As
`StageType.exists_raised_of_dominated`, without domination but with `W₁ Z ≠ ⊥`: the raised face
reads every proper cell `d` as `min (W₁ d) (W₁ Z)`, every cell `W₁` reads as `⊥` as `⊥`, and every
other top `d` as `max (min (W₁ d) (W₁ Z)) c`. -/
theorem exists_raised_at_top {tb : StageType.{u} α n} (htb : tb.IsLegal) (hK0 : 0 < K)
    (hKn : K ≤ n) {Z : Fin tb.card} (hZ : tb.label Z = ⊤)
    (hZi : tb.toCellScheme.gradedIndex Z = (univ, K)) {W₁ : Fin tb.card → Label.{u}}
    (hW₁ : LawfulAt tb K W₁) (hZ0 : W₁ Z ≠ ⊥) {c : Label.{u}} (hc : IsSelfVisible K c) :
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧
      (∀ d, tb.toCellScheme.grade d ≤ K → tb.label d ≠ ⊤ → W d = min (W₁ d) (W₁ Z)) ∧
      (∀ d, tb.toCellScheme.grade d ≤ K → W₁ d = ⊥ → W d = ⊥) ∧
      ∀ d, tb.toCellScheme.grade d ≤ K → tb.label d = ⊤ → W₁ d ≠ ⊥ →
        W d = max (min (W₁ d) (W₁ Z)) c := by
  classical
  obtain ⟨W', hW', hW'W⟩ := exists_ext_bot_at htb hK0 hKn hW₁
  have hgZ : tb.toCellScheme.grade Z = K := congrArg Prod.snd hZi
  obtain ⟨θ, hθm, hθ0, -, hθc, hθb0, hθrow⟩ :=
    Scheme.exists_cappedDecoder (S := tb.toScheme) hW' hgZ
  have hbelow (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      d ∈ tb.toCellScheme.below (tb.toCellScheme.gradedIndex Z) := by
    rw [hZi]; exact ⟨subset_univ _, hd⟩
  have hθV (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      θ (tb.rowAt Z d) = min (W₁ d) (W₁ Z) := by
    rw [hθrow d (hbelow d hd), hW'W d hd, hW'W Z hgZ.le]
  have hθV0 (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      θ (tb.rowAt Z d) = ⊥ ↔ W₁ d = ⊥ := by
    rw [hθV d hd, min_eq_bot]
    exact ⟨fun h ↦ h.resolve_right hZ0, .inl⟩
  set Lo := univ.filter fun y ↦ tb.label y ≠ ⊤ ∧ tb.toCellScheme.grade y ≤ K with hLo
  set θb := Lo.sup fun y ↦ visibilityReplace K K (tb.rowAt Z y) with hθb_def
  have hθb : IsSelfVisible K θb := by
    refine Finset.sup_induction (p := IsSelfVisible K) (isSelfVisible_bot K) ?_ ?_
    · intro a ha b hb
      rcases max_choice a b with h1 | h1
      · rw [h1]; exact ha
      · rw [h1]; exact hb
    · intro y _
      exact visibilityReplace_self_visibilityReplace le_rfl _
  have hprop (y : Fin tb.card) (hy : tb.toCellScheme.grade y ≤ K) (hyt : tb.label y ≠ ⊤) :
      tb.rowAt Z y ≤ θb :=
    (le_visibilityReplace (by omega) _).trans
      (Finset.le_sup (f := fun y ↦ visibilityReplace K K (tb.rowAt Z y))
        (mem_filter.mpr ⟨mem_univ _, hyt, hy⟩))
  have htop (x : Fin tb.card) (hx : tb.toCellScheme.grade x ≤ K) (hxt : tb.label x = ⊤)
      (hx0 : tb.rowAt Z x ≠ ⊥) : θb < tb.rowAt Z x := by
    refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hx0)).mpr fun y hy ↦ ?_
    obtain ⟨-, hyt, hyK⟩ := mem_filter.mp hy
    have := visibilityReplace_rowAt_lt_of_top hZ (hbelow x hx) (hbelow y hyK) hxt hyt
    rwa [hgZ] at this
  have hρ : IsWitness (stepSuppressor K) (raiseMap θ θb c) :=
    isWitness_raiseMap hθm hθ0 hθc hθb0 hθb hc
  have hlawρ : tb.rows.IsLawfulBelow ((univ : Finset (Fin n)), K)
      (raiseMap θ θb c ∘ fun e ↦ tb.rowAt Z e.1) :=
    (Scheme.isLawfulBelow_rowAt htb.isConsistent hZi).map_of_bot_iff hW₁.1 (fun d ↦ d.2.2) hρ
      fun d ↦ by
        rw [raiseMap_eq_bot_iff, hθV0 d.1 d.2.2]
  set W : Fin tb.card → Label.{u} :=
    tb.toCellScheme.splice K (fun _ ↦ ⊥) fun d ↦ raiseMap θ θb c (tb.rowAt Z d) with hW
  have hWle (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      W d = raiseMap θ θb c (tb.rowAt Z d) :=
    CellScheme.splice_of_le hd
  refine ⟨W, ⟨(CellScheme.Rows.isLawfulBelow_congr (R := tb.rows)
      (X := ((univ : Finset (Fin n)), K)) (w := fun d ↦ raiseMap θ θb c (tb.rowAt Z d))
      (w' := W) fun d hd ↦
        (hWle d (show tb.toCellScheme.grade d ≤ K from hd.2)).symm).mp hlawρ,
      fun d hd ↦ CellScheme.splice_of_lt (not_le.mp hd)⟩,
    fun d hd hdt ↦ ?_, fun d hd h0 ↦ ?_, fun d hd hdt h0 ↦ ?_⟩
  · rw [hWle d hd]
    by_cases h0 : θ (tb.rowAt Z d) = ⊥
    · rw [raiseMap_of_bot h0, ← hθV d hd, h0]
    · rw [raiseMap_of_le h0 (hprop d hd hdt), hθV d hd]
  · rw [hWle d hd]
    exact raiseMap_of_bot ((hθV0 d hd).mpr h0)
  · rw [hWle d hd]
    have hθ0' : θ (tb.rowAt Z d) ≠ ⊥ := fun h ↦ h0 ((hθV0 d hd).mp h)
    have hV0 : tb.rowAt Z d ≠ ⊥ := fun h ↦ hθ0' (by rw [h, hθ0])
    rw [raiseMap_of_lt hθ0' (htop d hd hdt hV0), hθV d hd]

end VaughtConjecture.StageType

/-! ### Raising below a gap, and the donor face at every LOW family -/

namespace VaughtConjecture.H2

open Finset Label StageType

variable {α : Ordinal.{u}} {n : ℕ}

/-- **Raising below a gap.**  Let `R` be lawful at `K`, `j ≤ K`, and `h` a label such that `R`
reads every cell of grade in `(j, K]` below `h` (`hmid`).  If `W` is lawful at `j`, equals `R` at
every cell of grade at most `j` read by `R` below `h` (`hlo`), and is at least `h` at every cell of
grade at most `j` read by `R` at least at `h` (`hhi`), then `V`, equal to `W` at the cells of grade
at most `j` and to `R` at the others, is lawful at `K`.

*Which cells change.*  `V` differs from `R` only at cells of grade at most `j` that `R` reads at
least at `h` (by `hlo`), and there `V` is at least `h` (by `hhi`).  Above `K`, `V = R = ⊥`.

*The three laws* (checked pointwise, `CellScheme.Rows.isLawfulBelow_iff_forall`).  Order: at a cell
of grade at most `j` it is the order law of `W`, at the others that of `R`.  Availability: the
cells compared have equal grades, so both lie at most `j` (availability of `W`, the cell found has
the same grade) or both above (availability of `R`).  Locality at a cell `s`: if the grade of `s`
is at most `j`, so is that of every cell below `s`, and the target `d ↦ min (V d) (V s)` is
`d ↦ min (W d) (W s)` (locality of `W`).  If the grade of `s` is in `(j, K]`, then `V s = R s < h`
by `hmid`, and the target is `d ↦ min (R d) (R s)` (locality of `R`): at a cell `d` with `R d < h`,
`V d = R d`; at a cell `d` with `R d ≥ h`, both `V d` and `R d` are at least `h > R s`, so both
minima are `R s`.  The capping by the label `R s < h` of the reader erases the change.  This is the
only place `hmid` is used. -/
theorem lawfulAt_raise_below {t : StageType.{u} α n} {j K : ℕ} (hjK : j ≤ K) {h : Label.{u}}
    {R W : Fin t.card → Label.{u}} (hR : LawfulAt t K R) (hW : LawfulAt t j W)
    (hmid : ∀ d, j < t.toCellScheme.grade d → t.toCellScheme.grade d ≤ K → R d < h)
    (hlo : ∀ d, t.toCellScheme.grade d ≤ j → R d < h → W d = R d)
    (hhi : ∀ d, t.toCellScheme.grade d ≤ j → h ≤ R d → h ≤ W d) :
    LawfulAt t K fun d ↦ if t.toCellScheme.grade d ≤ j then W d else R d := by
  classical
  obtain ⟨hRo, hRl, hRa⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hR.1
  obtain ⟨hWo, hWl, hWa⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hW.1
  refine ⟨(CellScheme.Rows.isLawfulBelow_iff_forall
    (w := fun d ↦ if t.toCellScheme.grade d ≤ j then W d else R d)).mpr
    ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s u hu hsu hg ↦ ?_⟩, fun d hd ↦ ?_⟩
  · -- order
    split_ifs with hdj
    · exact hWo d ⟨subset_univ _, hdj⟩
    · exact hRo d hd
  · -- locality
    by_cases hsj : t.toCellScheme.grade s ≤ j
    · have he : (fun d : t.toCellScheme.below (t.toCellScheme.gradedIndex s) ↦
          min (if t.toCellScheme.grade d.1 ≤ j then W d.1 else R d.1)
            (if t.toCellScheme.grade s ≤ j then W s else R s)) =
          fun d ↦ min (W d.1) (W s) := by
        funext d
        have hdj : t.toCellScheme.grade d.1 ≤ j := d.2.2.trans hsj
        rw [ite_eq_left hdj, ite_eq_left hsj]
      rw [he]
      exact hWl s ⟨subset_univ _, hsj⟩
    · have hRs : R s < h := hmid s (not_le.mp hsj) hs.2
      have he : (fun d : t.toCellScheme.below (t.toCellScheme.gradedIndex s) ↦
          min (if t.toCellScheme.grade d.1 ≤ j then W d.1 else R d.1)
            (if t.toCellScheme.grade s ≤ j then W s else R s)) =
          fun d ↦ min (R d.1) (R s) := by
        funext d
        rw [ite_eq_right hsj]
        split_ifs with hdj
        · rcases lt_or_ge (R d.1) h with hd | hd
          · rw [hlo d.1 hdj hd]
          · rw [min_eq_right (hRs.le.trans (hhi d.1 hdj hd)), min_eq_right (hRs.le.trans hd)]
        · rfl
      rw [he]
      exact hRl s hs
  · -- availability
    have hgu (v : Fin t.card) (hv : t.toCellScheme.gradedIndex v = t.toCellScheme.gradedIndex u) :
        t.toCellScheme.grade v = t.toCellScheme.grade u := congrArg Prod.snd hv
    by_cases huj : t.toCellScheme.grade u ≤ j
    · obtain ⟨v, hv, hle⟩ := hWa s u ⟨subset_univ _, huj⟩ hsu hg
      refine ⟨v, hv, ?_⟩
      rw [ite_eq_left (hg ▸ huj), ite_eq_left ((hgu v hv).trans_le huj)]
      exact hle
    · obtain ⟨v, hv, hle⟩ := hRa s u hu hsu hg
      refine ⟨v, hv, ?_⟩
      rw [ite_eq_right (hg ▸ huj), ite_eq_right (by rw [hgu v hv]; exact huj)]
      exact hle
  · -- above `K`
    exact (ite_eq_right fun (h' : t.toCellScheme.grade d ≤ j) ↦ hd (h'.trans hjK)).trans
      (hR.2 d hd)

end VaughtConjecture.H2

namespace VaughtConjecture.StageType

open Finset Label H2

variable {α : Ordinal.{u}} {n : ℕ}

/-- **The raise of the tops.**  In a legal stage type `tb` on `n` points of top grade at most
`K ≤ n` (`htg`), let `R` be lawful at `K` with a gap at a positive label `h`: every cell labelled
`⊤` read at least at `h` (`htop`), every other cell of grade at most `K` below `h` (`hlow`).  For
every `c` self-visible at `K`, some `W` lawful at `K` equals `R` at every cell not labelled `⊤`
and reads every cell labelled `⊤` at least at `c`.

*Construction.*  Without tops, `W = R`.  Otherwise `j` is the largest grade of a top (so every top
has grade at most `j`, and `j ≤ K` by `htg`), `Z` a cell labelled `⊤` of graded index `(univ, j)`
(`StageType.exists_top_cell_univ`).  `W'` is the raise of `R` truncated above `j` through the row
of `Z` at the grade `j` (`StageType.exists_raised_at_top`, with `c` self-visible at `j ≤ K`): it
reads a proper cell `d` of grade at most `j` as `min (R d) (R Z)`, which is `R d` since
`R d < h ≤ R Z` (`hlow` and `htop` at `Z`), and every top `d` as `max (min (R d) (R Z)) c ≥ c`
(`R d ≠ ⊥` by `htop` and `⊥ < h`).  Then `W` is `W'` at the cells of grade at most `j` and `R`
above (`H2.lawfulAt_raise_below`).

*Which cells change.*  Only the tops, all of grade at most `j`: every proper cell keeps `R`.

*Hypotheses of the splice.*  `hmid`: a cell of grade in `(j, K]` is not a top (maximality of `j`),
so `R` reads it below `h` by `hlow`.  `hlo`: a cell of grade at most `j` read below `h` is not a
top (`htop`), so it keeps `R`.  `hhi`: a cell of grade at most `j` read at least at `h` is a top
(`hlow`), read by `W'` at least at `min (R d) (R Z) ≥ h`.

Capped agreement with `R` at `h` and literalness on a root are not claimed here; they are
established in `StageType.IsLowFamily.lowStepTie`. -/
theorem exists_raised_tops {tb : StageType.{u} α n} (htb : tb.IsLegal) {K : ℕ} (hKn : K ≤ n)
    (htg : tb.topGrade ≤ K) {R : Fin tb.card → Label.{u}} (hR : LawfulAt tb K R)
    {h c : Label.{u}} (hb : ⊥ < h) (hc : IsSelfVisible K c)
    (htop : ∀ d, tb.label d = ⊤ → h ≤ R d)
    (hlow : ∀ d, tb.label d ≠ ⊤ → tb.toCellScheme.grade d ≤ K → R d < h) :
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧ (∀ d, tb.label d ≠ ⊤ → W d = R d) ∧
      ∀ d, tb.label d = ⊤ → c ≤ W d := by
  classical
  by_cases hT : (univ.filter fun x : Fin tb.card ↦ tb.label x = ⊤).Nonempty
  swap
  · refine ⟨R, hR, fun _ _ ↦ rfl, fun d hd ↦ absurd ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩ hT⟩
  obtain ⟨x, hxT, hxmax⟩ := Finset.exists_max_image _ tb.toCellScheme.grade hT
  have hx : tb.label x = ⊤ := (mem_filter.mp hxT).2
  set j := tb.toCellScheme.grade x with hj
  have hmax (y : Fin tb.card) (hy : tb.label y = ⊤) : tb.toCellScheme.grade y ≤ j :=
    hxmax y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  have hj0 : 0 < j := tb.isWellFormed.isWellFormed.grade_pos x
  have hjK : j ≤ K := topGrade_le_iff.mp htg x hx
  obtain ⟨Z, hZ, hZi⟩ := exists_top_cell_univ htb hx
  have hgZ : tb.toCellScheme.grade Z = j := congrArg Prod.snd hZi
  set W₁ : Fin tb.card → Label.{u} := fun d ↦ if tb.toCellScheme.grade d ≤ j then R d else ⊥
    with hW₁_def
  have hW₁ : LawfulAt tb j W₁ := lawfulAt_trunc hR.1 hjK
  have hW₁le (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ j) : W₁ d = R d :=
    ite_eq_left hd
  have hRZ : h ≤ R Z := htop Z hZ
  have hZ0 : W₁ Z ≠ ⊥ := by rw [hW₁le Z hgZ.le]; exact ne_bot_of_gt (hb.trans_le hRZ)
  obtain ⟨W', hW', hW'p, -, hW't⟩ :=
    exists_raised_at_top htb hj0 (hjK.trans hKn) hZ hZi hW₁ hZ0 (hc.mono hjK)
  -- the raise keeps every proper cell of grade at most `j`
  have hp' (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ j) (hdt : tb.label d ≠ ⊤) :
      W' d = R d := by
    rw [hW'p d hd hdt, hW₁le d hd, hW₁le Z hgZ.le]
    exact min_eq_left ((hlow d hdt (hd.trans hjK)).le.trans hRZ)
  -- and reads every top at least at `c`
  have ht' (d : Fin tb.card) (hdt : tb.label d = ⊤) : c ≤ W' d := by
    have hd := hmax d hdt
    have h0 : W₁ d ≠ ⊥ := by rw [hW₁le d hd]; exact ne_bot_of_gt (hb.trans_le (htop d hdt))
    rw [hW't d hd hdt h0]
    exact le_max_right _ _
  have hmid (d : Fin tb.card) (hjd : j < tb.toCellScheme.grade d)
      (hdK : tb.toCellScheme.grade d ≤ K) : R d < h :=
    hlow d (fun hdt ↦ absurd (hmax d hdt) (not_le.mpr hjd)) hdK
  have hlo (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ j) (hRd : R d < h) : W' d = R d :=
    hp' d hd fun hdt ↦ absurd (htop d hdt) (not_le.mpr hRd)
  have hhi (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ j) (hRd : h ≤ R d) : h ≤ W' d := by
    by_cases hdt : tb.label d = ⊤
    · rw [hW't d hd hdt (by rw [hW₁le d hd]; exact ne_bot_of_gt (hb.trans_le hRd)),
        hW₁le d hd, hW₁le Z hgZ.le]
      exact (le_min hRd hRZ).trans (le_max_left _ _)
    · exact absurd (hlow d hdt (hd.trans hjK)) (not_lt.mpr hRd)
  refine ⟨_, lawfulAt_raise_below hjK hR hW' hmid hlo hhi, fun d hdt ↦ ?_, fun d hdt ↦ ?_⟩
  · split_ifs with hd
    · exact hp' d hd hdt
    · rfl
  · rw [ite_eq_left (hmax d hdt)]
    exact ht' d hdt

variable {k K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The donor face from the private coatom, at every LOW family, with no tie premise.**  For a
private face `f` and a donor face `R`, lawful at `K`, agreeing on the root capped at a label
`⊥ < h` below the frontier `c` of `f`, with every donor top off the root read by `R` at least at
`h` and every proper donor cell of grade at most `K` read below `h`, some donor face lawful at `K`,
literal on the root and agreeing with `R` capped at `h`, reads every donor top off the root at least
at `c`.  This is the conclusion of `StageType.IsLowFamily.exists_raised` without its premises
`StageType.LowStepTie` and `IsSelfVisible K h`, and the conclusion of `StageType.LowStepTie`
without its premise that the cap is the replaced low maximum of `R` or that some donor top off the
root is determined by the root, nor its self-visibility of the cap: none of these is used (the
frontier `c`, not the cap, is the label the capped lift needs self-visible).

*The gap.*  Every top `d` of the donor has `h ≤ R d`: off the root by `htop`, on the root because
the private face reads its copy at least at the frontier `c > h` (strict source gaps,
`H2.frontier_le_lawfulAt`) and agrees there with `R` capped at `h`.  Every proper cell of grade at
most `K` has `R d < h` (`hlow`).  So `StageType.exists_raised_tops`
gives `W'` lawful at `K`, equal to `R` at every proper cell, at least `c` at every top.

*Capped agreement at `h`* (`W'` with `R`): at proper cells `W' = R`; at tops both are at least `h`
(`W' ≥ c > h`).

*Agreement on the root capped at `c`* (`W'` with the private face `f`): at a root top both are at
least `c`; at a proper root cell of grade at most `K`, `R < h` and `f` agrees with `R` capped at
`h`, so `f = R = W'`; above `K` both are `⊥`.

*Literal root.*  The capped lift at `c` from the root of `f` with the ambient `W'`
(`H2.hasCappedLifts_lawfulAt'`, bountifulness of the donor) gives `W` lawful at `K`, equal to `f`
at every root cell, and agreeing with `W'` capped at `c`.  The root cells that `W'` moved are the
root tops (to at least `c`), and `W` puts them back to `f` exactly; no other root cell moved.
From the capped agreement at `c`: `W` agrees with `R` capped at `h` (since `h < c`), and reads
every top off the root at least at `c`. -/
theorem IsLowFamily.exists_raised_of_gap (hF : IsLowFamily K t' tb p o r) {h c : Label.{u}}
    (hb : ⊥ < h) (hhc : h < c) {R : Fin tb.card → Label.{u}}
    {f : Fin t'.card → Label.{u}} (hR : LawfulAt tb K R) (hf : LawfulAt t' K f)
    (hag : ∀ x, min (f (faceCell hF.face_private x)) h = min (R (faceCell hF.face_donor x)) h)
    (hlow : ∀ x, tb.label x ≠ ⊤ → tb.toCellScheme.grade x ≤ K → R x < h)
    (hc : c = min (f o) (visibilityReplace K K (f r)))
    (htop : ∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
      t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → h ≤ R t) :
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧
      (∀ x, W (faceCell hF.face_donor x) = f (faceCell hF.face_private x)) ∧
      (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
        t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → c ≤ W t := by
  classical
  have hs := hF.isSourceGapContextAt
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hKk : K ≤ k + 1 := hs.grade_owner ▸ t'.grade_le o
  have hfo := frontier_le_lawfulAt hF.isLegal_private hs hf
  have hcv : IsSelfVisible K c := by
    rw [hc]
    rcases min_choice (f o) (visibilityReplace K K (f r)) with h1 | h1 <;> rw [h1]
    · exact hfo.1
    · exact visibilityReplace_self_visibilityReplace le_rfl _
  -- the root tops of `f` are at least `c`
  have hroot_top (x : Fin p.card) (hx : tb.label (faceCell hF.face_donor x) = ⊤) :
      c ≤ f (faceCell hF.face_private x) := by
    rw [hc]
    refine hfo.2 _ ?_ (last_notMem_scope_faceCell hF.face_private x)
    rw [label_faceCell, ← label_faceCell hF.face_donor x]
    exact hx
  -- every top of `R` is at least `h`
  have hRh (d : Fin tb.card) (hd : tb.label d = ⊤) : h ≤ R d := by
    by_cases hv : d ∈ tb.toScheme.visibleCells Fin.castSuccEmb
    · obtain ⟨x, rfl⟩ := exists_faceCell_eq hF.face_donor hv
      have h1 := hag x
      have h2 : h ≤ f (faceCell hF.face_private x) := hhc.le.trans (hroot_top x hd)
      rw [min_eq_right h2] at h1
      exact min_eq_right_iff.mp h1.symm
    · exact htop d hd (hF.grade_le hd) hv
  obtain ⟨W', hW', hW'p, hW't⟩ :=
    exists_raised_tops hF.isLegal_donor hKk hF.topGrade_donor hR hb hcv hRh hlow
  -- `W'` agrees with `R` capped at `h`
  have hW'R (d : Fin tb.card) : min (W' d) h = min (R d) h := by
    by_cases hdt : tb.label d = ⊤
    · rw [min_eq_right (hhc.le.trans (hW't d hdt)), min_eq_right (hRh d hdt)]
    · rw [hW'p d hdt]
  -- the root of `f` agrees with `W'` capped at `c`
  have hagc (x : Fin p.card) :
      min (f (faceCell hF.face_private x)) c = min (W' (faceCell hF.face_donor x)) c := by
    set d := faceCell hF.face_donor x
    have hgd : tb.toCellScheme.grade d = t'.toCellScheme.grade (faceCell hF.face_private x) := by
      rw [grade_faceCell, grade_faceCell]
    by_cases hdt : tb.label d = ⊤
    · rw [min_eq_right (hroot_top x hdt), min_eq_right (hW't d hdt)]
    · rw [hW'p d hdt]
      by_cases hdK : tb.toCellScheme.grade d ≤ K
      · have hRd := hlow d hdt hdK
        have hfx : f (faceCell hF.face_private x) = R d := eq_of_min_eq_of_lt (hag x).symm hRd
        rw [hfx]
      · rw [hR.2 d hdK, hf.2 _ (hgd ▸ hdK)]
  obtain ⟨W, hW, hWr, hWc⟩ := hasCappedLifts_lawfulAt' hK0 hKk hF.isLegal_private
    hF.face_private hF.isLegal_donor hF.face_donor hcv hW' hf hagc
  refine ⟨W, hW, hWr, fun d ↦ ?_, fun d hd _ _ ↦ ?_⟩
  · calc min (W d) h = min (min (W d) c) h := by rw [min_assoc, min_eq_right hhc.le]
      _ = min (min (W' d) c) h := by rw [hWc d]
      _ = min (W' d) h := by rw [min_assoc, min_eq_right hhc.le]
      _ = min (R d) h := hW'R d
  · have h2 := hWc d
    rw [min_eq_right (hW't d hd)] at h2
    exact min_eq_right_iff.mp h2

end VaughtConjecture.StageType

end

-- VaughtConjecture.Continuation.LowLowering
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapContext
-- import VaughtConjecture.Extension.AlignedEncoding
-- import VaughtConjecture.Extension.SectionTheorem

/-!
# Lowering the lost top below a cap

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the private
installation); semantic contract, items 4 and 8.

In a LOW lift the private side must be chosen so that the frontier `min (v o) (R_K (v r))` of the
private section `v` is at most the cap `c`: the owner `o` cannot be lowered (availability keeps it
at least the root tops of its grade), so the **lost top** `r` is lowered to the cap.  The strict
source gaps of the context make this possible: the owner's row reads `r` at or below the
threshold `θ = R_K (row_o r)`, and the owner and every top avoiding the lost point strictly above
it.

**The lowering map** (`Label.lowerMap θ c`): `⊥` at `⊥`, the cap `c` on `(⊥, θ]`, `⊤` above `θ`.
For `θ` and `c` self-visible at `K` and `c ≠ ⊥` it is a witness bounded by grade `K` that sends
only `⊥` to `⊥` (`Label.isWitness_lowerMap`): visibility replacement at a threshold `k ≤ K` keeps
`(⊥, θ]` and its complement (`Label.lt_visibilityReplace_of_lt`, in
`VaughtConjecture.Label.Visibility`).  So the lowering map of a
lawful row is lawful (`CellScheme.Rows.IsLawful.map_of_bot_reflecting`).

**The lowering** (`StageType.IsSourceGapContextAt.exists_lowering`, compiled in this repository).
Let `t'` be a legal source-gap context of grade `K` with owner `o` and lost top `r`, `u` lawful
below `(univ, K)`, `c` self-visible at `K` with `⊥ < c ≤ u o`, and `u` **dominated by the owner
where the owner reads high** (`u d ≤ u o` at the cells of grade at most `K` that the owner reads
above `θ`).  Then `v = min u (lowerMap θ c ∘ row_o)` is lawful
below `(univ, K)`, agrees with `u` capped at `c`, reads the lost top at most `c`, and equals `u`
at every cell the owner reads above `θ` (the owner and every top of `t'` avoiding the lost point,
by the strict source gaps) and at every cell where `u` is at most `c`.  Locality of `v` is the
minimum of two localities (`Label.TransformsTo.inf`); availability passes through the owner's
row: capped at `u o`, `u` is a witness image of that row, and below the threshold the lowered
section is at most `c ≤ u o`, while above it domination applies.

**The private installation** (`StageType.IsSourceGapContextAt.exists_installation`, compiled in
this repository).  With the root prescribed by `u` (the root cells of `t'` avoid the lost point),
the lowering keeps the root literally when every root cell that is not a top of `t'` is
prescribed at most `c`: in the LOW construction these are proper donor fields, below the donor
maximum and so below the cap.  The remaining condition is on the lift: a section lawful below
`(univ, K)`, equal to the root prescription and agreeing with the given private section capped at
`c`, at most its owner's label at every cell the owner reads above `R_K (row_o r)`.  A capped lift
of the prescription (bountifulness of `t'`) gives the first two.  Capping the lift at its owner
gives the domination and keeps the root when no root cell is prescribed above the owner's label
(`StageType.IsSourceGapContextAt.exists_installation_of_le_owner`); the root tops are read above
the threshold (`gap_retained`), so a root top prescribed above the owner's label is the remaining
case, open here.

**After donor raising** (`Label.le_or_eq_of_raise`, `Label.max_le_of_raise`,
`Label.le_of_raise_of_lt`): a designated donor top at least the cap `h` that donor raising with the
gap leaves at least the frontier `c` or at most `R_K M` (`M` the donor maximum) is at least `c`
unless `h = R_K M` (the tie, at the cutoff cut of the donor), where it is exactly `h`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset

namespace Label

variable {k i K : ℕ} {θ c x : Label.{u}}

/-- The **lowering map**: `⊥` at `⊥`, `c` on `(⊥, θ]`, and `⊤` above `θ`. -/
noncomputable def lowerMap (θ c : Label.{u}) (x : Label.{u}) : Label.{u} :=
  if x = ⊥ then ⊥ else if x ≤ θ then c else ⊤

theorem lowerMap_bot : lowerMap θ c ⊥ = ⊥ := by simp [lowerMap]

theorem lowerMap_of_le (hx : x ≠ ⊥) (h : x ≤ θ) : lowerMap θ c x = c := by
  simp [lowerMap, hx, h]

theorem lowerMap_of_lt (h : θ < x) : lowerMap θ c x = ⊤ := by
  simp [lowerMap, ne_bot_of_gt h, not_le.mpr h]

theorem lowerMap_le (h : x ≤ θ) : lowerMap θ c x ≤ c := by
  by_cases hx : x = ⊥
  · rw [hx, lowerMap_bot]; exact bot_le
  · rw [lowerMap_of_le hx h]

theorem lowerMap_eq_bot_iff (hc : ⊥ < c) : lowerMap θ c x = ⊥ ↔ x = ⊥ := by
  constructor
  · intro h
    by_contra hx
    by_cases hxθ : x ≤ θ
    · rw [lowerMap_of_le hx hxθ] at h; exact hc.ne' h
    · rw [lowerMap_of_lt (not_le.mp hxθ)] at h; exact top_ne_bot h
  · rintro rfl; exact lowerMap_bot

theorem monotone_lowerMap : Monotone (lowerMap θ c) := by
  intro x y hxy
  by_cases hx : x = ⊥
  · rw [hx, lowerMap_bot]; exact bot_le
  have hy : y ≠ ⊥ := fun hy ↦ hx (le_bot_iff.mp (hy ▸ hxy))
  by_cases hyθ : y ≤ θ
  · rw [lowerMap_of_le hx (hxy.trans hyθ), lowerMap_of_le hy hyθ]
  · rw [lowerMap_of_lt (not_le.mp hyθ)]; exact le_top

/-- **The lowering map is a witness bounded by grade `K`.** -/
theorem isWitness_lowerMap (hθ : IsSelfVisible K θ) (hcv : IsSelfVisible K c) (hc : ⊥ < c) :
    IsWitness (stepSuppressor.{u} K) (lowerMap θ c) where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := lowerMap_bot
  monotone := monotone_lowerMap
  visibilityReplace_comm x k hx i hi := by
    by_cases hk : k ≤ K
    · have hθk := hθ.mono hk
      by_cases hx0 : x = ⊥
      · rw [hx0, visibilityReplace_bot, lowerMap_bot, visibilityReplace_bot]
      have hv0 : visibilityReplace k i x ≠ ⊥ := fun h ↦ hx0 (visibilityReplace_eq_bot_iff.mp h)
      by_cases hxθ : x ≤ θ
      · have hvθ : visibilityReplace k i x ≤ θ :=
          (monotone_visibilityReplace hi hxθ).trans_eq (hθk.visibilityReplace_eq i)
        rw [lowerMap_of_le hv0 hvθ, lowerMap_of_le hx0 hxθ, (hcv.mono hk).visibilityReplace_eq]
      · have hlt := not_le.mp hxθ
        rw [lowerMap_of_lt (lt_visibilityReplace_of_lt hi hθk hlt), lowerMap_of_lt hlt,
          visibilityReplace_top]
    · rw [stepSuppressor_of_lt (not_le.mp hk), le_bot_iff, lowerMap_eq_bot_iff hc] at hx
      rw [hx, visibilityReplace_bot, lowerMap_bot, visibilityReplace_bot]

/-- **A raised donor top above the cap**: if a donor top `W` is at least the cap `h` (self-visible
at `K`, above the donor maximum `M`), and donor raising with the gap leaves it at least `c` or at
most `R_K M`, then it is at least `c` or exactly `h`.  So the LOW clause at cutoff `h` and frontier
`c` holds at it exactly when `c ≤ W` or `c ≤ h`. -/
theorem le_or_eq_of_raise {M h c W : Label.{u}} (hh : IsSelfVisible K h) (hM : M < h)
    (hW : h ≤ W) (hraise : c ≤ W ∨ W ≤ visibilityReplace K K M) : c ≤ W ∨ W = h := by
  rcases hraise with h1 | h1
  · exact .inl h1
  · exact .inr (le_antisymm (h1.trans (visibilityReplace_le_of_le le_rfl hh hM.le)) hW)

/-- **The LOW clause after raising**: under `Label.le_or_eq_of_raise`, `max h c ≤ W` whenever
`c ≤ h` or the raise lands at `c`. -/
theorem max_le_of_raise {M h c W : Label.{u}} (hh : IsSelfVisible K h) (hM : M < h)
    (hW : h ≤ W) (hraise : c ≤ W ∨ W ≤ visibilityReplace K K M) (hc : c ≤ h ∨ c ≤ W) :
    max h c ≤ W := by
  rcases le_or_eq_of_raise hh hM hW hraise with h1 | h1
  · exact max_le hW h1
  · rcases hc with h2 | h2
    · exact max_le hW (h2.trans hW)
    · exact max_le hW h2

/-- **No tie, no cap outcome**: if the replacement at `K` of the donor maximum `M` is strictly
below the cap `h`, a donor top at least `h` that donor raising with the gap leaves at least `c` or
at most `R_K M` is at least `c`.  So the second outcome of donor raising occurs only at the tie
`h = R_K M`, the cutoff cut of the donor (`Label.le_or_eq_of_raise`). -/
theorem le_of_raise_of_lt {M h c W : Label.{u}} (hlt : visibilityReplace K K M < h)
    (hW : h ≤ W) (hraise : c ≤ W ∨ W ≤ visibilityReplace K K M) : c ≤ W :=
  hraise.resolve_right fun h1 ↦ (h1.trans_lt hlt).not_ge hW

end Label

namespace StageType

open Label

variable {α : Ordinal.{u}} {n k K : ℕ} {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
  {l : Fin k} {o r : Fin t'.card}

/-- The row of the owner, read at every cell, is lawful below `(univ, K)` in a legal source-gap
context of grade `K`: consistency at the owner, whose graded index is `(univ, K)`. -/
theorem IsSourceGapContextAt.isLawfulBelow_rowAt (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) :
    t'.rows.IsLawfulBelow (univ, K) fun d ↦ t'.rowAt o d := by
  have hgi : t'.toCellScheme.gradedIndex o = (univ, K) :=
    Prod.ext hs.scope_owner hs.grade_owner
  have h' : t'.rows.IsLawfulBelow (t'.toCellScheme.gradedIndex o) fun d ↦ t'.rowAt o d := by
    convert ht'.isConsistent o using 1
    funext d
    rw [Scheme.rowAt_of_mem d.2]
  rw [hgi] at h'
  exact h'

/-- **The lowering below a cap** in a legal source-gap context of grade `K`: a section `u`
lawful below `(univ, K)`, a cap `c` self-visible at `K` with `⊥ < c ≤ u o`, and the serving
premise (`hserve`: for cells `s`, `t` of equal grades at most `K` with the scope of `s` inside that
of `t`, if the owner reads `s` above `R_K (row_o r)` and `u` reads `s` above `u o`, some cell `w`
of the graded index of `t` with `u s ≤ u w` is read by the owner above `R_K (row_o r)`), give a
section
`v` lawful below `(univ, K)` agreeing with `u` capped at `c`, reading the lost top at most `c`,
and equal to `u` at every cell the owner reads above `R_K (row_o r)` and at every cell where `u`
is at most `c`.  Domination by the owner where the owner reads high gives the serving premise
(`IsSourceGapContextAt.serve_of_dom`, `IsSourceGapContextAt.exists_lowering`). -/
theorem IsSourceGapContextAt.exists_lowering' (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    {c : Label.{u}} (hcv : IsSelfVisible K c) (hc : ⊥ < c) (hco : c ≤ u o)
    (hserve : ∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
      t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
      ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧ v r ≤ c ∧
      ∀ d, t'.toCellScheme.grade d ≤ K →
        (visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d ∨ u d ≤ c) → v d = u d := by
  set θ := visibilityReplace K K (t'.rowAt o r) with hθdef
  have hθ : IsSelfVisible K θ := visibilityReplace_self_visibilityReplace le_rfl _
  set E : Fin t'.card → Label.{u} := fun d ↦ t'.rowAt o d with hE
  have hEl := hs.isLawfulBelow_rowAt ht'
  set lam : Fin t'.card → Label.{u} := fun d ↦ lowerMap θ c (E d) with hlam
  -- the lowered row is lawful below `(univ, K)`
  have hlaml : t'.rows.IsLawfulBelow (univ, K) fun d ↦ lam d :=
    hEl.map_of_bot_reflecting (K := K) (fun d ↦ d.2.2) (isWitness_lowerMap hθ hcv hc)
      fun _ ↦ (lowerMap_eq_bot_iff hc).mp
  -- `u` is a witness image of the owner's row, by domination
  have hgi : t'.toCellScheme.gradedIndex o = (univ, K) :=
    Prod.ext hs.scope_owner hs.grade_owner
  have hob : o ∈ t'.toCellScheme.below (univ, K) := hgi.le
  obtain ⟨-, hloc, -⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hu
  obtain ⟨g, σ, hσ, heq⟩ := hloc o hob
  have hmem (d : Fin t'.card) (hd : d ∈ t'.toCellScheme.below (univ, K)) :
      d ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex o) := by rw [hgi]; exact hd
  -- capped at its owner, `u` is a witness image of the owner's row
  have hgK : u o ≤ g K := by
    have := heq ⟨o, hmem o hob⟩
    simp only [min_self] at this
    rw [this, show t'.toCellScheme.grade o = K from hs.grade_owner]
    exact min_le_right _ _
  have hrep (d : Fin t'.card) (hd : d ∈ t'.toCellScheme.below (univ, K)) :
      min (u d) (u o) = min (σ (E d)) (u o) := by
    have h1 := heq ⟨d, hmem d hd⟩
    simp only at h1
    have hgd : u o ≤ g (t'.toCellScheme.grade d) := hgK.trans (hσ.antitone hd.2)
    have h2 := congrArg (fun x ↦ min x (u o)) h1
    simp only [min_assoc, min_self] at h2
    rw [h2, min_eq_right hgd]
    simp only [hE]
    rw [Scheme.rowAt_of_mem (hmem d hd)]
  have hU : ⊥ < u o := hc.trans_le hco
  set v : Fin t'.card → Label.{u} := fun d ↦ min (u d) (lam d) with hv
  have hbel (d : Fin t'.card) (hd : t'.toCellScheme.grade d ≤ K) :
      d ∈ t'.toCellScheme.below (univ, K) := ⟨subset_univ _, hd⟩
  have hbot (d : Fin t'.card) (hd : t'.toCellScheme.grade d ≤ K) (hE0 : E d = ⊥) :
      u d = ⊥ ∧ lam d = ⊥ := by
    refine ⟨?_, by simp only [hlam, hE0, lowerMap_bot]⟩
    have h1 := hrep d (hbel d hd)
    rw [hE0, hσ.map_bot, min_bot_left] at h1
    rcases min_eq_bot.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hU.ne'
  have hlc (d : Fin t'.card) (hE0 : E d ≠ ⊥) : c ≤ lam d := by
    by_cases hEθ : E d ≤ θ
    · simp only [hlam]; rw [lowerMap_of_le hE0 hEθ]
    · simp only [hlam]; rw [lowerMap_of_lt (not_le.mp hEθ)]; exact le_top
  refine ⟨v, ?_, fun d hdK ↦ ?_, ?_, fun d hdK hd ↦ ?_⟩
  · -- lawfulness: orderly and locality by minima, availability through the owner's row
    obtain ⟨huo, hul, -⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hu
    obtain ⟨hlo, hll, -⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hlaml
    obtain ⟨-, -, hEa⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hEl
    obtain ⟨-, -, hua⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hu
    refine CellScheme.Rows.isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ (huo d hd).min (hlo d hd),
      fun s hs' ↦ ?_, fun s t ht hst hg ↦ ?_⟩
    · convert (hul s hs').inf (hll s hs') using 1
      funext d
      simp only [Pi.inf_apply, hv]
      exact min_min_min_comm _ _ _ _
    · have hsb : s ∈ t'.toCellScheme.below (univ, K) := ⟨subset_univ _, hg.trans_le ht.2⟩
      by_cases hcase : E s ≤ θ ∨ u s ≤ u o
      swap
      · -- a cell read above the threshold and above the owner: served by a cell read above the
        -- threshold
        obtain ⟨hEθ, hso⟩ := not_or.mp hcase
        obtain ⟨w, hw, huw, hEw⟩ := hserve s t hst hg ht.2 (not_le.mp hEθ) (not_le.mp hso)
        refine ⟨w, hw, min_le_min huw ?_⟩
        simp only [hlam]
        rw [lowerMap_of_lt hEw]
        exact le_top
      obtain ⟨w, hw, hEw⟩ := hEa s t ht hst hg
      have hwb : w ∈ t'.toCellScheme.below (univ, K) := by
        rw [CellScheme.mem_below, hw]; exact ht
      have hgw : t'.toCellScheme.grade w = t'.toCellScheme.grade s :=
        (congrArg Prod.snd hw).trans hg.symm
      refine ⟨w, hw, le_min ?_ ((min_le_right _ _).trans (monotone_lowerMap hEw))⟩
      have hsU : min (u s) (lam s) ≤ min (u s) (u o) := by
        rcases hcase with hEθ | hso
        · exact min_le_min le_rfl ((lowerMap_le hEθ).trans hco)
        · exact (min_le_left _ _).trans (le_min le_rfl hso)
      refine hsU.trans ?_
      rw [hrep s hsb]
      refine (min_le_min (hσ.monotone hEw) le_rfl).trans ?_
      rw [← hrep w hwb]
      exact min_le_left _ _
  · -- agreement capped at `c`
    simp only [hv]
    by_cases hE0 : E d = ⊥
    · obtain ⟨hu0, hl0⟩ := hbot d hdK hE0
      rw [hu0, hl0, min_bot_left]
    · rw [min_assoc, min_eq_right (hlc d hE0)]
  · -- the lost top is read at most `c`
    exact (min_le_right _ _).trans (lowerMap_le (le_visibilityReplace (by omega) _))
  · -- cells read above `θ`, or with `u` at most `c`, are kept
    simp only [hv]
    rcases hd with hd | hd
    · simp only [hlam, hE]; rw [lowerMap_of_lt hd, min_top_right]
    · by_cases hE0 : E d = ⊥
      · obtain ⟨hu0, hl0⟩ := hbot d hdK hE0
        rw [hu0, hl0, min_self]
      · exact min_eq_left (hd.trans (hlc d hE0))

/-- **Availability above the owner is served above the threshold** when the replaced lost top is
below the owner: in a legal source-gap context of grade `K`, for `u` lawful below `(univ, K)` with
`R_K (u r) < u o`, a cell `s` read by the owner above the threshold `θ = R_K (row_o r)` and by `u`
above the owner has, at every graded index `t` it is available to, a cell read by `u` at least as
`s` and by the owner above `θ`.  The cell serving `s` for `u` will do: the witness `σ` of the
locality of `u` at the owner sends its row value to at least `u o`, while it sends `θ` to
`R_K (u r) < u o`. -/
theorem IsSourceGapContextAt.serve_of_lt (hs : t'.IsSourceGapContextAt K h l o r)
    {u : Fin t'.card → Label.{u}} (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    (hlt : visibilityReplace K K (u r) < u o) :
    ∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
      t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
      ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w := by
  intro s t hst hg htK _ hso
  set θ := visibilityReplace K K (t'.rowAt o r) with hθdef
  set E : Fin t'.card → Label.{u} := fun d ↦ t'.rowAt o d with hE
  have hgi : t'.toCellScheme.gradedIndex o = (univ, K) :=
    Prod.ext hs.scope_owner hs.grade_owner
  have hob : o ∈ t'.toCellScheme.below (univ, K) := hgi.le
  obtain ⟨-, hloc, hua⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hu
  obtain ⟨g, σ, hσ, heq⟩ := hloc o hob
  have hmem (d : Fin t'.card) (hd : d ∈ t'.toCellScheme.below (univ, K)) :
      d ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex o) := by rw [hgi]; exact hd
  have hgK : u o ≤ g K := by
    have := heq ⟨o, hmem o hob⟩
    simp only [min_self] at this
    rw [this, show t'.toCellScheme.grade o = K from hs.grade_owner]
    exact min_le_right _ _
  have hrep (d : Fin t'.card) (hd : d ∈ t'.toCellScheme.below (univ, K)) :
      min (u d) (u o) = min (σ (E d)) (u o) := by
    have h1 := heq ⟨d, hmem d hd⟩
    simp only at h1
    have hgd : u o ≤ g (t'.toCellScheme.grade d) := hgK.trans (hσ.antitone hd.2)
    have h2 := congrArg (fun x ↦ min x (u o)) h1
    simp only [min_assoc, min_self] at h2
    rw [h2, min_eq_right hgd]
    simp only [hE]
    rw [Scheme.rowAt_of_mem (hmem d hd)]
  have htb : t ∈ t'.toCellScheme.below (univ, K) := ⟨subset_univ _, htK⟩
  obtain ⟨w, hw, huw⟩ := hua s t htb hst hg
  have hwb : w ∈ t'.toCellScheme.below (univ, K) := by
    rw [CellScheme.mem_below, hw]; exact htb
  have hrb : r ∈ t'.toCellScheme.below (univ, K) :=
    ⟨subset_univ _, hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost⟩
  have hur : u r < u o := (le_visibilityReplace (by omega) _).trans_lt hlt
  refine ⟨w, hw, huw, lt_of_not_ge fun hle ↦ ?_⟩
  have h1 : u o ≤ σ (E w) := by
    have h' := hrep w hwb
    rw [min_eq_right (hso.le.trans huw)] at h'
    rw [h']
    exact min_le_left _ _
  have h2 : σ (E r) = u r := by
    have h' := hrep r hrb
    rw [min_eq_left hur.le] at h'
    rcases le_total (σ (E r)) (u o) with h3 | h3
    · rw [min_eq_left h3] at h'; exact h'.symm
    · rw [min_eq_right h3] at h'; exact absurd h' hur.ne
  have h3 : σ θ = visibilityReplace K K (u r) := by
    rw [hθdef, hσ.visibilityReplace_comm _ K (by rw [h2]; exact hur.le.trans hgK) K le_rfl, h2]
  exact (h1.trans (hσ.monotone hle)).not_gt (h3 ▸ hlt)

/-- **A section dominated by its owner where the owner reads high is served**: no cell read above
the threshold is read above the owner, so the serving hypothesis of
`IsSourceGapContextAt.exists_lowering'` holds vacuously.  So the unserved case
(`StageType.LowStepUnserved`) arises only for lifts not dominated at the owner, the private-side
counterpart of `StageType.DonorDomination`. -/
theorem IsSourceGapContextAt.serve_of_dom {u : Fin t'.card → Label.{u}}
    (hdom : ∀ d, t'.toCellScheme.grade d ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d → u d ≤ u o) :
    ∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
      t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
      ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w :=
  fun s _ _ hg ht hEs hso ↦ absurd (hdom s (hg ▸ ht) hEs) (not_le.mpr hso)

/-- **The lowering below a cap** in a legal source-gap context of grade `K`, for a section `u`
dominated by its owner where the owner reads high (`IsSourceGapContextAt.exists_lowering'`). -/
theorem IsSourceGapContextAt.exists_lowering (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    {c : Label.{u}} (hcv : IsSelfVisible K c) (hc : ⊥ < c) (hco : c ≤ u o)
    (hdom : ∀ d, t'.toCellScheme.grade d ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d → u d ≤ u o) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧ v r ≤ c ∧
      ∀ d, t'.toCellScheme.grade d ≤ K →
        (visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d ∨ u d ≤ c) → v d = u d :=
  hs.exists_lowering' ht' hu hcv hc hco fun s _ _ hg ht hEs hso ↦
    absurd (hdom s (hg ▸ ht) hEs) (not_le.mpr hso)

/-- **The lowering below a cap without domination**, when the replaced lost top is below the
owner, `R_K (u r) < u o`.  Availability at a cell `s` that the owner reads above the threshold and
that `u` reads above the owner is served by the cell `w` serving it for `u`, which the owner reads
above the threshold too: otherwise the witness of the locality at the owner would send the row at
`w`, at most the threshold, to at least `u o`, while it sends the threshold to `R_K (u r)`. -/
theorem IsSourceGapContextAt.exists_lowering_of_lt (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    {c : Label.{u}} (hcv : IsSelfVisible K c) (hc : ⊥ < c) (hco : c ≤ u o)
    (hlt : visibilityReplace K K (u r) < u o) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧ v r ≤ c ∧
      ∀ d, t'.toCellScheme.grade d ≤ K →
        (visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d ∨ u d ≤ c) → v d = u d :=
  hs.exists_lowering' ht' hu hcv hc hco (hs.serve_of_lt hu hlt)

/-- **The private installation from a lift dominated by the owner where the owner reads high.**
In a legal source-gap context of grade `K` with lost point `l`, owner `o` and lost top `r`, let `u`
be lawful below `(univ, K)`, `c` self-visible at `K` with `⊥ < c ≤ u o`, and `u` at most `u o` at
every cell of grade at most `K` that the owner reads above `R_K (row_o r)`.  If `u` is at
most `c` at every cell of grade at most `K` avoiding `l` that is not a top of `t'` (in the LOW
construction: the proper root cells, proper donor fields below the cap), then some `v` lawful
below `(univ, K)` agrees with `u` capped at `c`, reads the lost top at most `c`, and equals `u`
at the owner and at every cell of grade at most `K` avoiding `l` (the root, kept literally).  The
tops avoiding `l` are read by the owner above the threshold (`gap_retained`), and the owner too
(`gap_owner`). -/
theorem IsSourceGapContextAt.exists_installation (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    {c : Label.{u}} (hcv : IsSelfVisible K c) (hc : ⊥ < c) (hco : c ≤ u o)
    (hdom : ∀ d, t'.toCellScheme.grade d ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o d → u d ≤ u o)
    (hroot : ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → t'.label d ≠ ⊤ →
      u d ≤ c) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧ v r ≤ c ∧ v o = u o ∧
      ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → v d = u d := by
  obtain ⟨v, hv, hcap, hr, hkeep⟩ := hs.exists_lowering ht' hu hcv hc hco hdom
  refine ⟨v, hv, hcap, hr, hkeep o hs.grade_owner.le (.inl hs.gap_owner), fun d hd hl ↦ ?_⟩
  refine hkeep d hd ?_
  by_cases htop : t'.label d = ⊤
  · exact .inl (hs.gap_retained d htop hl)
  · exact .inr (hroot d hd hl htop)

/-- **The private installation from a lift capped at its owner.**  In a legal source-gap context
of grade `K` with lost point `l`, owner `o` and lost top `r`, let `u` be lawful below `(univ, K)`
(for instance a capped lift of the root prescription, by bountifulness), `c` self-visible at `K`
with `⊥ < c ≤ u o`.  If every cell of grade at most `K` avoiding `l` is at most `u o` (the
**residual condition**: no root cell is prescribed above the owner), and every such cell that is
not a top of `t'` is at most `c`, then some `v` lawful below `(univ, K)` agrees with `u` capped at
`c`, reads the lost top at most `c`, and equals `u` at the owner and at every cell of grade at
most `K` avoiding `l`.  The lift is first capped at its owner's label (lawful, dominated by the
owner, unchanged on the root by the residual condition, unchanged at `c` since `c ≤ u o`), then
lowered (`StageType.IsSourceGapContextAt.exists_installation`). -/
theorem IsSourceGapContextAt.exists_installation_of_le_owner (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d) {c : Label.{u}}
    (hcv : IsSelfVisible K c) (hc : ⊥ < c) (hco : c ≤ u o)
    (hres : ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → u d ≤ u o)
    (hroot : ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → t'.label d ≠ ⊤ →
      u d ≤ c) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧ v r ≤ c ∧ v o = u o ∧
      ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → v d = u d := by
  -- the owner's label is self-visible at `K`
  have hgo : t'.toCellScheme.grade o = K := hs.grade_owner
  have hob : o ∈ t'.toCellScheme.below (univ, K) := ⟨subset_univ _, hgo.le⟩
  have hUv : IsSelfVisible K (u o) := by
    have := (CellScheme.Rows.isLawfulBelow_iff_forall.mp hu).1 o hob
    rwa [hgo] at this
  -- cap the lift at its owner
  set u₁ : Fin t'.card → Label.{u} := fun d ↦ min (u d) (u o) with hu₁
  have hu₁l : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u₁ d :=
    hu.min_const_of_isSelfVisible (c := u o) hUv
  have hu₁o : u₁ o = u o := min_self _
  obtain ⟨v, hv, hcap, hr, hvo, hroot'⟩ := hs.exists_installation ht' hu₁l hcv hc
    (by rw [hu₁o]; exact hco) (fun d _ _ ↦ by rw [hu₁o]; exact min_le_right _ _)
    (fun d hd hl ht ↦ (min_le_left _ _).trans (hroot d hd hl ht))
  refine ⟨v, hv, fun d hd ↦ ?_, hr, hvo.trans hu₁o, fun d hd hl ↦ ?_⟩
  · rw [hcap d hd, hu₁, min_assoc, min_eq_right hco]
  · rw [hroot' d hd hl, hu₁]
    exact min_eq_left (hres d hd hl)

/-- **The private frontier at most the cap.**  In a legal source-gap context of grade `K` with lost
point `l`, owner `o` and lost top `r`, let `u` be lawful below `(univ, K)` and `h` self-visible at
`K` with `⊥ < h`, every cell of grade at most `K` avoiding `l` that is not a top of `t'` read by `u`
at most `h` (in a LOW lift with an active serving profile: the proper root cells, below the donor
maximum).  Suppose the frontier `min (u o) (R_K (u r))` is already at most `h`, or availability at
the cells read above the threshold and above the owner is served above the threshold (for
instance when `R_K (u r) < u o`, `IsSourceGapContextAt.serve_of_lt`).  Then some `v` lawful below
`(univ, K)` agrees with `u` capped at `h`, equals `u` at every cell of grade at most `K` avoiding
`l` (the root, kept literally), and has frontier at most `h`.  The remaining case is
`h < u o ≤ R_K (u r)` with a cell read above the threshold and above the owner served only by
cells read at most the threshold. -/
theorem IsSourceGapContextAt.exists_frontier_le (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) {u : Fin t'.card → Label.{u}}
    (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d) {c : Label.{u}}
    (hcv : IsSelfVisible K c) (hc : ⊥ < c)
    (hroot : ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → t'.label d ≠ ⊤ →
      u d ≤ c)
    (hres : min (u o) (visibilityReplace K K (u r)) ≤ c ∨
      ∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
        t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
        ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
          visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → v d = u d) ∧
      min (v o) (visibilityReplace K K (v r)) ≤ c := by
  by_cases hfr : min (u o) (visibilityReplace K K (u r)) ≤ c
  · exact ⟨u, hu, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hfr⟩
  have hco : c ≤ u o := (not_le.mp hfr).le.trans (min_le_left _ _)
  obtain ⟨v, hv, hcap, hr, hkeep⟩ := hs.exists_lowering' ht' hu hcv hc hco (hres.resolve_left hfr)
  refine ⟨v, hv, hcap, fun d hd hl ↦ hkeep d hd ?_, ?_⟩
  · by_cases htop : t'.label d = ⊤
    · exact .inl (hs.gap_retained d htop hl)
    · exact .inr (hroot d hd hl htop)
  · exact (min_le_right _ _).trans
      ((monotone_visibilityReplace le_rfl hr).trans_eq (hcv.visibilityReplace_eq K))

/-- **Serving is necessary for a lowering**: if `v` is lawful below `(univ, K)`, at most `u`, at
most `c` at every cell the owner reads at most the threshold `θ = R_K (row_o r)`, and keeps a cell
`s` with `c < u s`, then at every graded index `t` that `s` is available to some cell is read by
`u` at least as `s` and by the owner above `θ`.  So the serving hypothesis of
`IsSourceGapContextAt.exists_lowering'` is exact for the lowerings that keep the cells read above
`θ`. -/
theorem IsSourceGapContextAt.serve_of_lowered {u v : Fin t'.card → Label.{u}}
    (hv : t'.rows.IsLawfulBelow (univ, K) fun d ↦ v d) (hvu : ∀ d, v d ≤ u d) {c : Label.{u}}
    (hlow : ∀ d, t'.toCellScheme.grade d ≤ K →
      t'.rowAt o d ≤ visibilityReplace K K (t'.rowAt o r) → v d ≤ c)
    {s t : Fin t'.card} (hst : t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t)
    (hg : t'.toCellScheme.grade s = t'.toCellScheme.grade t) (htK : t'.toCellScheme.grade t ≤ K)
    (hvs : v s = u s) (hcs : c < u s) :
    ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w := by
  obtain ⟨-, -, hva⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hv
  have htb : t ∈ t'.toCellScheme.below (univ, K) := ⟨subset_univ _, htK⟩
  obtain ⟨w, hw, hsw⟩ := hva s t htb hst hg
  have hwK : t'.toCellScheme.grade w ≤ K := by
    rw [show t'.toCellScheme.grade w = t'.toCellScheme.grade t from congrArg Prod.snd hw]
    exact htK
  refine ⟨w, hw, hvs ▸ hsw.trans (hvu w), lt_of_not_ge fun hle ↦ ?_⟩
  exact (hcs.trans_le (hvs ▸ hsw)).not_ge (hlow w hwK hle)

variable (t' K l o r) in
/-- **The unserved case of the private frontier** (proved with the lost point last,
`StageType.lowStepUnserved`, in `VaughtConjecture.Continuation.LowStepTie`, and below
the full grade `StageType.lowStepUnserved_of_le`): in a legal source-gap context of grade `K`
with lost point `l`, owner `o` and lost top `r`, every section `u` lawful below `(univ, K)` with the
proper cells avoiding `l` at most a cap `c` (self-visible at `K`, `⊥ < c`), with
`c < u o ≤ R_K (u r)`, and with a cell read by the owner above the threshold and by `u` above the
owner that is served only by cells read at most the threshold, has a section `v` lawful below
`(univ, K)` agreeing with `u` capped at `c`, equal to `u` at the cells of grade at most `K`
avoiding `l`, with frontier at most `c`. -/
def LowStepUnserved : Prop :=
  ∀ u : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ u d) →
    ∀ c : Label.{u}, IsSelfVisible K c → ⊥ < c →
    (∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → t'.label d ≠ ⊤ →
      u d ≤ c) →
    c < u o → u o ≤ visibilityReplace K K (u r) →
    ¬ (∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
        t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
        ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
          visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w) →
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → v d = u d) ∧
      min (v o) (visibilityReplace K K (v r)) ≤ c

/-- **The private frontier at most the cap, from the unserved case**: the conclusion of
`IsSourceGapContextAt.exists_frontier_le` for every section, given `LowStepUnserved`: a frontier
above the cap with `R_K (u r) < u o` is served (`IsSourceGapContextAt.serve_of_lt`). -/
theorem IsSourceGapContextAt.exists_frontier_le_of_unserved (ht' : t'.IsLegal)
    (hs : t'.IsSourceGapContextAt K h l o r) (hU : LowStepUnserved K t' l o r)
    {u : Fin t'.card → Label.{u}} (hu : t'.rows.IsLawfulBelow (univ, K) fun d ↦ u d)
    {c : Label.{u}} (hcv : IsSelfVisible K c) (hc : ⊥ < c)
    (hroot : ∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → t'.label d ≠ ⊤ →
      u d ≤ c) :
    ∃ v : Fin t'.card → Label.{u}, t'.rows.IsLawfulBelow (univ, K) (fun d ↦ v d) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → min (v d) c = min (u d) c) ∧
      (∀ d, t'.toCellScheme.grade d ≤ K → l ∉ t'.toCellScheme.scope d → v d = u d) ∧
      min (v o) (visibilityReplace K K (v r)) ≤ c := by
  by_cases hfr : min (u o) (visibilityReplace K K (u r)) ≤ c
  · exact hs.exists_frontier_le ht' hu hcv hc hroot (.inl hfr)
  by_cases hserve : ∀ s t, t'.toCellScheme.scope s ⊆ t'.toCellScheme.scope t →
      t'.toCellScheme.grade s = t'.toCellScheme.grade t → t'.toCellScheme.grade t ≤ K →
      visibilityReplace K K (t'.rowAt o r) < t'.rowAt o s → u o < u s →
      ∃ w, t'.toCellScheme.gradedIndex w = t'.toCellScheme.gradedIndex t ∧ u s ≤ u w ∧
        visibilityReplace K K (t'.rowAt o r) < t'.rowAt o w
  · exact hs.exists_frontier_le ht' hu hcv hc hroot (.inr hserve)
  have hco : c < u o := (not_le.mp hfr).trans_le (min_le_left _ _)
  have hor : u o ≤ visibilityReplace K K (u r) := not_lt.mp fun hlt ↦ hserve (hs.serve_of_lt hu hlt)
  exact hU u hu c hcv hc hroot hco hor hserve

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.LowStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowTower
-- import VaughtConjecture.Continuation.LowExtension
-- import VaughtConjecture.Continuation.LowGapRaise
-- import VaughtConjecture.Continuation.LowLowering

/-!
# Pieces of the LOW step

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the LOW step on the
amalgam); semantic contract, items 3, 4 and 8.

The capped lift from a coatom into the LOW layer over a good level of the profile tower needs only
the LOW step at the positive caps (`ProfileTower.Lvl.LowStep`,
`ProfileTower.Lvl.Good.cappedLift_lowS_of_lowStep`).  This file proves three of its pieces.

**Capping commutes with the frontier** (`Label.min_visibilityReplace_eq`,
`Label.min_frontier_eq`).  At a cap `h` self-visible at `K`, labels agreeing capped at `h` have
visibility replacements at `K` agreeing capped at `h`; so the frontiers of two profiles agreeing
capped at `h` at the owner and the lost top agree capped at `h`.

**The gap premise of donor raising from an active serving profile**
(`Label.min_frontier_le_of_isLowAt`, compiled in this repository).  If the serving profile `P` is
LOW and active, every donor top of `P` is at least `min c h`, where `c` is the frontier of any
labelling agreeing with `P` capped at `h` at the owner and the lost top (in the lift from the
private coatom, the prescribed private face): `min c h` is the frontier of `P` capped at `h`.  This
is the gap hypothesis of `StageType.IsLowFamily.donorRaisingGap` for the donor face of `P`, at
every designated top.  When `P` is not active nothing is to be raised: a coded profile with the
cutoff of `P` capped at `h` and the same proper donor fields is not active either
(`Label.not_lt_of_min_eq`).

**The faces of a profile lawful on the cut** (`ProfileTower.lawfulAt_left`,
`ProfileTower.lawfulAt_right`, compiled in this repository).  An amalgam profile lawful below the
two coatoms at the grade `K`, read on the cells of the private context (the left face of the seed)
or of the donor (the right face) and spliced with `⊥` above `K`, is lawful at `K` on that face in
the sense of donor raising (`H2.LawfulAt`).

**The coded cutoff** (`ProfileTower.exists_codedCutoff`, compiled in this repository).  For an
entry `P` of the LOW catalogue, a cap `h` self-visible and short at the grade, and an amalgam
profile `W` agreeing with the amalgam part of `P` capped at `h` and satisfying the frontier
condition when its donor maximum is below `min (P β) h`, the cutoff `min (P β) h` lies in the code
grid and makes the orbit code of `W` with that cutoff LOW.  A cap at most a value of the code grid
is in the code grid when it is self-visible and short (`Label.mem_codeGrid_of_le`).

**The LOW step, assembled** (`ProfileTower.Lvl.Good.lowStep_donor`,
`ProfileTower.Lvl.Good.lowStep_private`, `ProfileTower.Lvl.Good.cappedLift_lowS_of_unserved_tie`,
compiled in this repository).  For the LOW designations (owner and lost top the copies of those of
the private context, donor tops the copies of the tops of the donor, proper donor fields the
copies of the proper cells of the donor of grade at most `K`, all below the donor coatom), the
LOW step from either coatom, hence the capped lift into the LOW layer at the grade `K`, follows
from exactly two named cases, open in this file and proved later (the unserved case with the lost
point last, `StageType.lowStepUnserved`, in `VaughtConjecture.Continuation.LowStepTie`;
the tie case at every LOW family, `StageType.IsLowFamily.lowStepTie`, in
`VaughtConjecture.Continuation.LowStepLow`):

* `StageType.LowStepUnserved` (from the donor coatom): a lifted private face with
  `h < u o ≤ R_K (u r)` and a cell read by the owner above the threshold and by the lift above the
  owner, served only by cells read at most the threshold.  Otherwise the lift through the common
  face (bountifulness of the amalgam), the lowering of the lost top
  (`StageType.IsSourceGapContextAt.exists_frontier_le_of_unserved`), the gluing on the amalgam
  and the coded cutoff give the step.
* `StageType.LowStepTie` (from the private coatom): a donor face reading every donor top off the
  root at least at the prescribed private frontier `c > h`, at the tie `h = R_K M` or when a donor
  top is determined by the root.  The donor face (`StageType.IsLowFamily.exists_raised`, the raise
  of the donor tops below a gap, which uses no tie premise), the root tops (at least `c` by the
  strict source gaps), the gluing and the coded cutoff give the step; when `c ≤ h` the capped
  agreement with the serving profile suffices.  The tie case itself follows from donor
  domination, a capped lift dominated at a top cell of the donor
  (`StageType.lowStepTie_of_donorDomination`, in `VaughtConjecture.Continuation.LowStepTie`).

From the private coatom the private face, the owner and the lost top included, is prescribed,
and so are the serving profile and the cap, which come from the ambient section; so neither the
lowering of the private frontier nor a choice of anchor avoiding the tie is available.  A witness
fixing the donor maximum `M` fixes `R_K M`, so no witness image of a capped lift raises a top at
the tie.  A raising has to read the tops through a row separating them from the proper donor cells:
the row of a top cell `Z` of the donor reads every top below `Z` above the replaced readings of the
proper cells (`StageType.visibilityReplace_rowAt_lt_of_top`); the raising through it, literal on
the root and agreeing with the ambient capped at the cap, is
`StageType.IsLowFamily.exists_raised_of_gap`, in `VaughtConjecture.Continuation.LowGapRaise`.

Both cases are statements about one face: the unserved case about the private context
alone, the tie case about the donor alone given the prescribed private frontier.  The gluing of
the two faces on the amalgam and the layers below are compiled above; so the two cases do not come
from the two-coatom geometry, and they reappear when the donor is attached along a smaller root
(the tie case as a relative lift of the donor from that root, with the frontier read from the
context section).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

open Ordinal

variable {K : ℕ}

/-- **Capping commutes with visibility replacement** at a cap self-visible at `K`. -/
theorem min_visibilityReplace_eq {x y h : Label.{u}} (hh : IsSelfVisible K h)
    (hxy : min x h = min y h) :
    min (visibilityReplace K K x) h = min (visibilityReplace K K y) h := by
  rcases lt_or_ge x h with hx | hx
  · rw [eq_of_min_eq_of_lt hxy hx]
  · have hy : h ≤ y := by
      have := hxy ▸ (min_eq_right hx).symm
      exact min_eq_right_iff.mp this.symm
    have hRx : h ≤ visibilityReplace K K x :=
      (hh.visibilityReplace_eq K).symm.le.trans (monotone_visibilityReplace le_rfl hx)
    have hRy : h ≤ visibilityReplace K K y :=
      (hh.visibilityReplace_eq K).symm.le.trans (monotone_visibilityReplace le_rfl hy)
    rw [min_eq_right hRx, min_eq_right hRy]

variable {X : Type*} {N : Finset X} {T : Set X} {o r β : X}

/-- **Capping commutes with the frontier**: profiles agreeing capped at `h` (self-visible at `K`)
at the owner and the lost top have frontiers agreeing capped at `h`. -/
theorem min_frontier_eq {a b : X → Label.{u}} {h : Label.{u}} (hh : IsSelfVisible K h)
    (ho : min (a o) h = min (b o) h) (hr : min (a r) h = min (b r) h) :
    min (frontier K o r a) h = min (frontier K o r b) h := by
  unfold frontier
  rw [min_assoc, ← min_self h, ← min_assoc (visibilityReplace K K (a r)), min_comm _ h,
    ← min_assoc, ho, min_visibilityReplace_eq hh hr, min_assoc (b o), min_comm h,
    min_assoc, min_self, ← min_assoc]

/-- **The gap premise from an active serving profile**: if `P` is LOW and active, every donor top
of `P` is at least `min c h`, for `c` the frontier of a labelling `f` agreeing with `P` capped at
`h` at the owner and the lost top. -/
theorem min_frontier_le_of_isLowAt {P f : X → Label.{u}} {h : Label.{u}}
    (hP : IsLowAt K N T o r β P) (hact : donorMax N P < P β) (hh : IsSelfVisible K h)
    (ho : min (f o) h = min (P o) h) (hr : min (f r) h = min (P r) h) :
    ∀ x ∈ T, min (frontier K o r f) h ≤ P x := fun x hx ↦ by
  rw [min_frontier_eq hh ho hr]
  exact (min_le_left _ _).trans ((le_max_right _ _).trans (hP hact x hx))

/-- **An inactive serving profile gives an inactive profile**: a profile agreeing with `P` capped
at `h` on the proper donor fields, with cutoff at most `min (P β) h`, is not active when `P` is
not. -/
theorem not_lt_of_min_eq {P u : X → Label.{u}} {h : Label.{u}}
    (hag : ∀ f ∈ N, min (u f) h = min (P f) h) (hβ : u β ≤ min (P β) h)
    (hin : ¬ donorMax N P < P β) : ¬ donorMax N u < u β := by
  intro hact
  have hMu : donorMax N u < h := hact.trans_le (hβ.trans (min_le_right _ _))
  rw [donorMax_eq_of_min_eq hag hMu] at hact
  exact hin (hact.trans_le (hβ.trans (min_le_left _ _)))

/-- **A self-visible short cap at most a value of the code grid lies in the code grid.** -/
theorem mem_codeGrid_of_le {k B : ℕ} {h y : Label.{u}} (hh : IsSelfVisible k h)
    (hs : IsShort k h) (hy : y ∈ codeGrid k B) (hhy : h ≤ y) : h ∈ codeGrid k B := by
  rcases mem_codeGrid.mp hy with rfl | ⟨b, hb, f, hf, rfl⟩
  · rw [le_bot_iff.mp hhy]; exact Finset.mem_insert_self _ _
  induction h using WithBot.recBotCoe with
  | bot => exact Finset.mem_insert_self _ _
  | coe h =>
    induction h using WithTop.recTopCoe with
    | top => exact absurd (WithBot.coe_le_coe.mp hhy) (not_le.mpr (WithTop.coe_lt_top _))
    | coe o =>
      have hok : (k : Ordinal.{u}) ≤ o % ω := isSelfVisible_coe.mp hh
      have hos : o % ω ≤ k := isShort_coe.mp hs
      have hle : o ≤ ω * (b : Ordinal.{u}) + f := by exact_mod_cast hhy
      have hlt : o < ω * ((b : Ordinal.{u}) + 1) := by
        rw [mul_add, mul_one]
        exact hle.trans_lt ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 f))
      have hdiv : o / ω < (b : Ordinal.{u}) + 1 := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp hlt
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hdiv.trans (by
        exact_mod_cast natCast_lt_omega0 (b + 1)))
      have hnb : n ≤ b := by
        rw [hn] at hdiv
        exact_mod_cast Order.lt_add_one_iff.mp hdiv
      have hmod : o % ω = k := le_antisymm hos hok
      refine mem_codeGrid.mpr (.inr ⟨n, hnb.trans hb, k, le_rfl, ?_⟩)
      have := Ordinal.div_add_mod o ω
      rw [hn, hmod] at this
      exact congrArg _ (congrArg _ this.symm)

end VaughtConjecture.Label

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The private face of a profile lawful below the first coatom**, spliced with `⊥` above `K`,
is lawful at `K` on the private context (the left face of the seed). -/
theorem lawfulAt_left {K : ℕ} {W : Prof I}
    (hW : I.amalgam.rows.IsLawfulBelow (coatC, K) fun d ↦ W d) :
    H2.LawfulAt I.left K (I.left.toCellScheme.splice K (fun _ ↦ ⊥)
      fun i ↦ W (StageType.faceCell I.restrictFace_left i)) := by
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_left
  have h1 : I.left.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), K)
      (fun i ↦ W (StageType.faceCell I.restrictFace_left i)) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mpr ?_
    have hX : Prod.map (Finset.map (Coatom.left m)) id ((univ : Finset (Fin (m + 1))), K) =
        (coatC, K) := by
      rw [Prod.map_apply, Coatom.univ_map_left]; rfl
    rw [hX]
    exact hW
  exact ⟨(Rows.isLawfulBelow_congr fun d hd ↦ (CellScheme.splice_of_le hd.2).symm).mp h1,
    fun d hd ↦ CellScheme.splice_of_lt (not_le.mp hd)⟩

/-- **The donor face of a profile lawful below the second coatom**, spliced with `⊥` above `K`,
is lawful at `K` on the donor (the right face of the seed). -/
theorem lawfulAt_right {K : ℕ} {W : Prof I}
    (hW : I.amalgam.rows.IsLawfulBelow (coatD, K) fun d ↦ W d) :
    H2.LawfulAt I.right K (I.right.toCellScheme.splice K (fun _ ↦ ⊥)
      fun i ↦ W (StageType.faceCell I.restrictFace_right i)) := by
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_right
  have h1 : I.right.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), K)
      (fun i ↦ W (StageType.faceCell I.restrictFace_right i)) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mpr ?_
    have hX : Prod.map (Finset.map (Coatom.right m)) id ((univ : Finset (Fin (m + 1))), K) =
        (coatD, K) := by
      rw [Prod.map_apply, Coatom.univ_map_right]; rfl
    rw [hX]
    exact hW
  exact ⟨(Rows.isLawfulBelow_congr fun d hd ↦ (CellScheme.splice_of_le hd.2).symm).mp h1,
    fun d hd ↦ CellScheme.splice_of_lt (not_le.mp hd)⟩

variable {k : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o r : Fin I.amalgam.card}

/-- **The coded cutoff.**  Let `P` be an entry of the LOW catalogue at `k`, `h` self-visible and
short at `k`, and `W` an amalgam profile agreeing with the amalgam part of `P` capped at `h` that
satisfies the frontier condition when its donor maximum is below `min (P β) h` (the cutoff not
being a proper donor field nor a donor top).  Then the cutoff `min (P β) h` lies in the code grid,
agrees with that of `P` capped at `h`, and makes the orbit code of `W` with it LOW: activity of
the coded profile gives activity of `W` (the proper donor fields are below the cap, where the
coding is literal), and the orbit map, a witness bounded by `k`, carries the frontier condition. -/
theorem exists_codedCutoff {P : LProf I} (hP : P ∈ lowCat I k N T o r) {h : Label.{u}}
    (hh : IsSelfVisible k h) (hs : IsShort k h) {W : Prof I}
    (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h) (hN : Sum.inr () ∉ N) (hT : Sum.inr () ∉ T)
    (hfr : donorMax N (withCutoff W ⊥) < min (P (Sum.inr ())) h →
      ∀ x ∈ T, frontier k (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ withCutoff W ⊥ x) :
    ∃ β ∈ codeGrid k (bound I), min β h = min (P (Sum.inr ())) h ∧
      IsLowAt k N T (Sum.inl o) (Sum.inl r) (Sum.inr ()) (withCutoff (orbitCode k W) β) := by
  obtain ⟨hPB, -, hPo, hPlow⟩ := mem_lowCat.mp hP
  set β := min (P (Sum.inr ())) h with hβ
  have hβB : β ∈ codeGrid k (bound I) := by
    rcases le_total (P (Sum.inr ())) h with hle | hle
    · rw [hβ, min_eq_left hle]; exact hPB _
    · rw [hβ, min_eq_right hle]; exact mem_codeGrid_of_le hh hs (hPB _) hle
  have hββ : min β h = min (P (Sum.inr ())) h := by rw [hβ, min_assoc, min_self]
  refine ⟨β, hβB, hββ, ?_⟩
  set u : LProf I := withCutoff (orbitCode k W) β with hu
  set V : LProf I := withCutoff W ⊥ with hV
  have hag : ∀ f, min (u f) h = min (P f) h := by
    rintro (d | z)
    · exact min_orbitCode_eq hh hs hPo hWP d
    · exact hββ
  refine isLowAt_of_min_eq hPlow hag (min_le_right _ _) fun hact x hx ↦ ?_
  have hMu : donorMax N u < h := hact.trans_le (min_le_right _ _)
  -- the coded profile and `W` agree on the proper donor fields, below the cap
  have hVu : ∀ f ∈ N, u f = V f := by
    rintro (d | z) hf
    · have hud : u (Sum.inl d) < h := (le_donorMax hf).trans_lt hMu
      have h1 : P (Sum.inl d) = u (Sum.inl d) := eq_of_min_eq_of_lt (hag _) hud
      have h2 : W d = P (Sum.inl d) := eq_of_min_eq_of_lt (hWP d).symm (h1 ▸ hud)
      exact h1.symm.trans h2.symm
    · cases z; exact absurd hf hN
  have hfV := hfr (by rw [← donorMax_congr hVu]; exact hact) x hx
  obtain ⟨x', rfl⟩ : ∃ x', x = Sum.inl x' := by
    rcases x with x' | z
    · exact ⟨x', rfl⟩
    · cases z; exact absurd hx hT
  have hσ := isWitness_orbitMap k W
  have hcomm : visibilityReplace k k (orbitMap k W (W r)) =
      orbitMap k W (visibilityReplace k k (W r)) :=
    (hσ.visibilityReplace_comm (W r) k (by rw [stepSuppressor_of_le le_rfl]; exact le_top) k
      le_rfl).symm
  unfold Label.frontier at hfV ⊢
  change min (orbitMap k W (W o)) (visibilityReplace k k (orbitMap k W (W r))) ≤
    orbitMap k W (W x')
  rw [hcomm, ← hσ.monotone.map_min]
  exact hσ.monotone hfV

/-! ### The LOW step from the donor coatom -/

variable {g : ℕ} {L : Lvl I g}

local notation "𝒞" => lowCat I (g + 1) N T o r

/-- **The LOW step from the donor coatom, except in the unserved case.**  Let the private context
(the left face of the seed) be a source-gap context of grade `g + 1` with the lost point last,
owner `o'` and lost top `r'`, whose amalgam copies are the owner `o` and the lost top `r` of the
LOW catalogue, let the proper donor fields and the donor tops be cells below the donor coatom, and
let the proper root cells (avoiding the lost point, not tops) be proper donor fields.  Given the
unserved case of the private frontier (`StageType.LowStepUnserved`), the LOW step holds from the
donor coatom.  The trace of the prescription on the common face is lifted into the private coatom
capped at the cap (bountifulness of the amalgam); when the serving profile is active, the private
face is replaced by a section with frontier at most the cap and the same root
(`StageType.IsSourceGapContextAt.exists_frontier_le_of_unserved`); the frontier condition then
holds at every donor top, at most the cap or, below the cap, by the LOW clause of the serving
profile (capping commutes with the frontier); the cutoff is coded by `exists_codedCutoff`. -/
theorem Lvl.Good.lowStep_donor (hL : L.Good) (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (hU : StageType.LowStepUnserved (g + 1) I.left (Fin.last m) o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N) :
    L.LowStep N T o r (Fin.castSucc (Fin.last m)) := by
  classical
  intro P hP h hh hsh hb w hw hwP
  obtain ⟨hPB, ⟨hPC, hPD⟩, hPo, hPlow⟩ := mem_lowCat.mp hP
  have hNinr : Sum.inr () ∉ N := fun hf ↦ by obtain ⟨d, hd, -⟩ := hNQ _ hf; cases hd
  have hTinr : Sum.inr () ∉ T := fun hf ↦ by obtain ⟨d, hd, -⟩ := hTQ _ hf; cases hd
  have hxP : Fin.castSucc (Fin.last m) ∈ (Pts : Finset (Fin (m + 2))) := by simp
  have hyP : Fin.last (m + 1) ∈ (Pts : Finset (Fin (m + 2))) := by simp
  have hxy : Fin.castSucc (Fin.last m) ≠ Fin.last (m + 1) := Seed.last_ne_castSucc.symm
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hxP hyP hxy
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  -- the prescription, on the amalgam
  set a : Prof I := fun d ↦ w (Fin.castAdd _ (L.embed d)) with ha_def
  have ha : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ a d := by
    have h1 := (L.isLawfulBelow_lowS_iff (C := 𝒞) (fun h' ↦ Seed.ne_univ_erase _
      (univ_subset_iff.mp h'.1))).mp hw
    exact (hL.isLawfulBelow_old_iff (X := (coatD, g + 1)) (Seed.ne_univ_erase _)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
  have haP (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)) :
      min (a d) h = min (P (Sum.inl d)) h := hwP d hd.2 hd.1
  -- lift the trace on the common face into the private coatom, capped at `h` along `P`
  set O : Finset (Fin (m + 2)) × ℕ := (coatD ∩ coatC, g + 1) with hO
  have hOV : O ≤ (coatC, g + 1) := ⟨inter_subset_right, le_rfl⟩
  have hOU : O ≤ (coatD, g + 1) := ⟨inter_subset_left, le_rfl⟩
  have hlift : I.amalgam.rows.CappedLift hOV := I.isBountiful
    ⟨hOf, Nat.succ_pos g, show g + 1 ≤ #(coatD ∩ coatC) by rw [hOcard]; omega⟩
    ⟨I.erase_mem_faces hyP, Nat.succ_pos g, show g + 1 ≤ #(coatC) by rw [hcard]; omega⟩ hOV
  obtain ⟨q', hq', hq'P, hq'a⟩ := (Rows.cappedLift_iff_forall_exists hOV).mp hlift h hh
    (fun d ↦ a d) (fun d ↦ P (Sum.inl d)) (ha.mono hOU) hPC
    fun d ↦ (haP d (I.amalgam.toCellScheme.below_mono hOU d.2)).symm
  -- the glued amalgam profile
  set A : Prof I := fun d ↦
    if hd : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) then a d
    else if hd' : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1) then q' ⟨d, hd'⟩
    else P (Sum.inl d) with hA
  have hAD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)) :
      A d = a d := dite_eq_left hd
  have hAC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)) :
      A d = q' ⟨d, hd⟩ := by
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)
    · rw [hAD d hdD]
      exact (hq'a ⟨d, ⟨subset_inter hdD.1 hd.1, hdD.2⟩⟩).symm
    · exact (dite_eq_right hdD).trans (dite_eq_left hd)
  have hAP (d : Fin I.amalgam.card) : min (A d) h = min (P (Sum.inl d)) h := by
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)
    · rw [hAD d hdD]; exact haP d hdD
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)
    · rw [hAC d hdC]; exact hq'P ⟨d, hdC⟩
    · have hAd : A d = P (Sum.inl d) := (dite_eq_right hdD).trans (dite_eq_right hdC)
      rw [hAd]
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ A d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hAD d hd).symm).mp ha
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ A d := by
    convert hq' using 1
    funext d
    exact hAC d.1 d.2
  -- the agreement and the coded cutoff, for a profile equal to `A` below the donor coatom
  have hfinish (W : Prof I) (hWC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ W d)
      (hWD : ∀ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : donorMax N (withCutoff W ⊥) < min (P (Sum.inr ())) h →
        ∀ x ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ withCutoff W ⊥ x) :
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.castSucc (Fin.last m)) →
            W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        IsLowAt (g + 1) N T (Sum.inl o) (Sum.inl r) (Sum.inr ())
          (withCutoff (orbitCode (g + 1) W) β) := by
    obtain ⟨β, hβB, hβ, hlow⟩ := exists_codedCutoff hP hh hsh hWP hNinr hTinr hfr
    exact ⟨W, β, ⟨hWC, (Rows.isLawfulBelow_congr fun d hd ↦ hWD d hd).mpr hAlD⟩,
      fun d hd hds ↦ (hWD d ⟨hds, hd⟩).trans (hAD d ⟨hds, hd⟩), hWP, hβB, hβ, hlow⟩
  by_cases hact : donorMax N (withCutoff A ⊥) < min (P (Sum.inr ())) h
  swap
  · exact hfinish A hAlC (fun _ _ ↦ rfl) hAP fun h' ↦ absurd h' hact
  -- the private face, lowered
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_left
  have hX : Prod.map (Finset.map (Coatom.left m)) id ((univ : Finset (Fin (m + 1))), g + 1) =
      (coatC, g + 1) := by
    rw [Prod.map_apply, Coatom.univ_map_left]; rfl
  set fc : Fin I.left.card → Fin I.amalgam.card := StageType.faceCell I.restrictFace_left with hfc
  set ut : Fin I.left.card → Label.{u} := fun i ↦ A (fc i) with hut_def
  have hut : I.left.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), g + 1)
      (fun i ↦ ut i) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ A).mpr ?_
    rw [hX]
    exact hAlC
  have hMh : donorMax N (withCutoff A ⊥) < h := hact.trans_le (min_le_right _ _)
  have hroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ → ut i ≤ h := fun i hi hl ht ↦
    ((le_donorMax (a := withCutoff A ⊥) (hNroot i hi hl ht)).trans hMh.le)
  obtain ⟨vt, hvt, hvcap, hvroot, hvfr⟩ :=
    hs.exists_frontier_le_of_unserved I.isLegal_left hU hut hh hb hroot
  have hinj : Function.Injective fc := Scheme.faceCell_injective he
  set vt' : Fin I.left.card → Label.{u} := fun i ↦
    if I.left.toCellScheme.grade i ≤ g + 1 then vt i else ut i with hvt'
  set W : Prof I := Function.extend fc vt' A with hW
  have hWf (i : Fin I.left.card) : W (fc i) = vt' i := hinj.extend_apply _ _ i
  have hWle (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i ≤ g + 1) :
      W (fc i) = vt i := (hWf i).trans (ite_eq_left hi)
  have hWgt (i : Fin I.left.card) (hi : ¬ I.left.toCellScheme.grade i ≤ g + 1) :
      W (fc i) = ut i := (hWf i).trans (ite_eq_right hi)
  have hWD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)) :
      W d = A d := by
    by_cases hex : ∃ i, fc i = d
    · obtain ⟨i, rfl⟩ := hex
      have hgi : I.left.toCellScheme.grade i ≤ g + 1 := by
        have := hd.2
        rwa [CellScheme.gradedIndex_snd, StageType.grade_faceCell] at this
      have hli : Fin.last m ∉ I.left.toCellScheme.scope i := by
        intro hm
        have h1 : Fin.castSucc (Fin.last m) ∈ I.amalgam.toCellScheme.scope (fc i) := by
          rw [hfc, StageType.scope_faceCell]
          exact mem_map_of_mem _ hm
        have h2 := hd.1 h1
        simp at h2
      rw [hWle i hgi]
      exact hvroot i hgi hli
    · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hex ⟨i, hi⟩
  have hWC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ W d := by
    rw [← hX]
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mp ?_
    exact (Rows.isLawfulBelow_congr (R := I.left.rows) (X := ((univ : Finset (Fin (m + 1))), g + 1))
      (w := fun i ↦ vt i) (w' := fun i ↦ W (fc i))
      fun i hi ↦ (hWle i (show I.left.toCellScheme.grade i ≤ g + 1 from hi.2)).symm).mp hvt
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P (Sum.inl d)) h := by
    by_cases hex : ∃ i, fc i = d
    · obtain ⟨i, rfl⟩ := hex
      by_cases hgi : I.left.toCellScheme.grade i ≤ g + 1
      · rw [hWle i hgi, hvcap i hgi]; exact hAP _
      · rw [hWgt i hgi]; exact hAP _
    · have hWd : W d = A d := Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hex ⟨i, hi⟩
      rw [hWd]; exact hAP d
  refine hfinish W hWC hWD hWP fun _ x hx ↦ ?_
  -- the frontier condition
  obtain ⟨d, rfl, hdD⟩ := hTQ x hx
  have hgo : I.left.toCellScheme.grade o' ≤ g + 1 := hs.grade_owner.le
  have hgr : I.left.toCellScheme.grade r' ≤ g + 1 :=
    hs.topGrade_eq ▸ StageType.grade_le_topGrade hs.label_lost
  have hfrW : frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ h := by
    unfold Label.frontier
    change min (W o) (visibilityReplace (g + 1) (g + 1) (W r)) ≤ h
    rw [ho, hr, hWle o' hgo, hWle r' hgr]
    exact hvfr
  change frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ W d
  rw [hWD d hdD]
  rcases le_or_gt h (A d) with hhA | hAh
  · exact hfrW.trans hhA
  -- below the cap: the serving profile is active and reads the donor top
  have hAPd : P (Sum.inl d) = A d := eq_of_min_eq_of_lt (hAP d) hAh
  have hNP : ∀ f ∈ N, P f = withCutoff A ⊥ f := by
    intro f hf
    obtain ⟨e, rfl, -⟩ := hNQ f hf
    exact eq_of_min_eq_of_lt (hAP e) ((le_donorMax (a := withCutoff A ⊥) hf).trans_lt hMh)
  have hPact : donorMax N P < P (Sum.inr ()) := by
    rw [donorMax_congr hNP]
    exact hact.trans_le (min_le_left _ _)
  have hPx := (le_max_right _ _).trans (hPlow hPact _ hx)
  have hmin := min_frontier_eq (K := g + 1) (o := Sum.inl o) (r := Sum.inl r)
    (a := withCutoff W ⊥) (b := P) hh (hWP o) (hWP r)
  have hfP : frontier (g + 1) (Sum.inl o) (Sum.inl r) P < h := hPx.trans_lt (hAPd ▸ hAh)
  have h2 : min (frontier (g + 1) (Sum.inl o) (Sum.inl r) P) h =
      min (frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥)) h := hmin.symm
  have hfW : frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) =
      frontier (g + 1) (Sum.inl o) (Sum.inl r) P := eq_of_min_eq_of_lt h2 hfP
  rw [hfW, ← hAPd]
  exact hPx

end VaughtConjecture.ProfileTower

/-! ### The LOW step from the private coatom: the donor face -/

namespace VaughtConjecture.StageType

open Finset Label H2 FieldAdmission

variable {α : Ordinal.{u}} {k : ℕ}

variable (K : ℕ) (t' tb : StageType.{u} α (k + 1)) {p : StageType.{u} α k}
  (hp : restrictFace Fin.castSuccEmb t' = some p) (hpb : restrictFace Fin.castSuccEmb tb = some p)
  (o r : Fin t'.card) in
/-- **The tie case of the donor face** (proved at every LOW family,
`StageType.IsLowFamily.lowStepTie`, in `VaughtConjecture.Continuation.LowStepLow`): for a private
face `f` and a donor face `R`, lawful
at `K`, agreeing on the root capped at a positive cap `h` below the frontier `c` of `f`, with
every donor top off the root read by `R` at least at `h` and every proper donor cell below `h`,
if the cap is the replaced low maximum
of `R` (the tie) or some donor top off the root is determined by the root, some donor face lawful
at `K`, literal on the root and agreeing with `R` capped at `h`, reads every donor top off the root
at least at `c`. -/
def LowStepTie : Prop :=
  ∀ {h c : Label.{u}}, IsSelfVisible K h → ⊥ < h → h < c → ∀ {R : Fin tb.card → Label.{u}}
    {f : Fin t'.card → Label.{u}}, LawfulAt tb K R → LawfulAt t' K f →
    (∀ x, min (f (faceCell hp x)) h = min (R (faceCell hpb x)) h) →
    c = min (f o) (visibilityReplace K K (f r)) →
    (∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
      t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → h ≤ R t) →
    (∀ x, tb.label x ≠ ⊤ → tb.toCellScheme.grade x ≤ K → R x < h) →
    (h = visibilityReplace K K
        (((univ.filter fun x ↦ tb.label x ≠ ⊤).filter fun x ↦ tb.toCellScheme.grade x ≤ K).sup R) ∨
      ∃ t, tb.label t = ⊤ ∧ tb.toCellScheme.grade t ≤ K ∧
        t ∉ tb.toScheme.visibleCells Fin.castSuccEmb ∧ RootDetAt tb K t) →
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧
      (∀ x, W (faceCell hpb x) = f (faceCell hp x)) ∧ (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
        t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → c ≤ W t

variable {K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The donor face from the private coatom.**  At a LOW family, for a private face `f` and a
donor face `R` lawful at `K` agreeing on the root capped at `h`, with the frontier `c` of `f` above
`h`, every donor top off the root read by `R` at least at `h` and every proper donor cell of grade
at most `K` read below `h`, some donor face lawful at `K`, literal on the root and agreeing with `R`
capped at `h`, reads every donor top off the root at least at `c`:
`StageType.IsLowFamily.exists_raised_of_gap`, which uses neither the tie case `hT` nor the
self-visibility of the cap. -/
theorem IsLowFamily.exists_raised (hF : IsLowFamily K t' tb p o r)
    (hT : LowStepTie K t' tb hF.face_private hF.face_donor o r) {h c : Label.{u}}
    (hh : IsSelfVisible K h) (hb : ⊥ < h) (hhc : h < c) {R : Fin tb.card → Label.{u}}
    {f : Fin t'.card → Label.{u}} (hR : LawfulAt tb K R) (hf : LawfulAt t' K f)
    (hag : ∀ x, min (f (faceCell hF.face_private x)) h = min (R (faceCell hF.face_donor x)) h)
    (hlow : ∀ x, tb.label x ≠ ⊤ → tb.toCellScheme.grade x ≤ K → R x < h)
    (hc : c = min (f o) (visibilityReplace K K (f r)))
    (htop : ∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
      t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → h ≤ R t) :
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧
      (∀ x, W (faceCell hF.face_donor x) = f (faceCell hF.face_private x)) ∧
      (∀ d, min (W d) h = min (R d) h) ∧
      ∀ t, tb.label t = ⊤ → tb.toCellScheme.grade t ≤ K →
        t ∉ tb.toScheme.visibleCells Fin.castSuccEmb → c ≤ W t :=
  have _ := @hT
  have _ := hh
  hF.exists_raised_of_gap hb hhc hR hf hag hlow hc htop

end VaughtConjecture.StageType

/-! ### The LOW step from the private coatom -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
  {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {g : ℕ} {L : Lvl I g}

local notation "𝒞" => lowCat I (g + 1) N T o r

/-- **The LOW step from the private coatom, except in the tie case.**  Let the private context be
a source-gap context of grade `g + 1` with the lost point last, owner `o'` and lost top `r'`
(copies `o`, `r`), the donor of top grade at most `g + 1`, the donor tops the copies of the tops of
the donor, the copies of the proper donor cells of grade at most `g + 1` proper donor fields, and
the proper donor fields cells below the donor coatom.  Given the tie case of the donor face
(`StageType.LowStepTie`), the LOW step holds from the private coatom.  The trace of the
prescription on the common face is lifted into the donor coatom capped at the cap; when the
serving profile is active and the prescribed private frontier `c` is above the cap, the donor face
is replaced by one reading every donor top off the root at least at `c`
(`StageType.IsLowFamily.exists_raised`; the root tops are at least `c` by the strict source gaps);
when `c` is at most the cap, the capped agreement with the serving profile already gives the
frontier condition; the cutoff is coded by `exists_codedCutoff`. -/
theorem Lvl.Good.lowStep_private (hL : L.Good) (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1)
    (hTie : StageType.LowStepTie (g + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ g + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N) :
    L.LowStep N T o r (Fin.last (m + 1)) := by
  classical
  intro P hP h hh hsh hb w hw hwP
  obtain ⟨hPB, ⟨hPC, hPD⟩, hPo, hPlow⟩ := mem_lowCat.mp hP
  have hNinr : Sum.inr () ∉ N := fun hf ↦ by obtain ⟨d, hd, -⟩ := hNQ _ hf; cases hd
  have hTinr : Sum.inr () ∉ T := fun hf ↦ by obtain ⟨d, -, hd⟩ := hTR _ hf; cases hd
  have hxP : Fin.last (m + 1) ∈ (Pts : Finset (Fin (m + 2))) := by simp
  have hyP : Fin.castSucc (Fin.last m) ∈ (Pts : Finset (Fin (m + 2))) := by simp
  have hxy : Fin.last (m + 1) ≠ Fin.castSucc (Fin.last m) := Seed.last_ne_castSucc
  obtain ⟨hOf, hOcard⟩ := inter_props (I := I) hxP hyP hxy
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  set a : Prof I := fun d ↦ w (Fin.castAdd _ (L.embed d)) with ha_def
  have ha : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ a d := by
    have h1 := (L.isLawfulBelow_lowS_iff (C := 𝒞) (fun h' ↦ Seed.ne_univ_erase _
      (univ_subset_iff.mp h'.1))).mp hw
    exact (hL.isLawfulBelow_old_iff (X := (coatC, g + 1)) (Seed.ne_univ_erase _)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
  have haP (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)) :
      min (a d) h = min (P (Sum.inl d)) h := hwP d hd.2 hd.1
  set O : Finset (Fin (m + 2)) × ℕ := (coatC ∩ coatD, g + 1) with hO
  have hOV : O ≤ (coatD, g + 1) := ⟨inter_subset_right, le_rfl⟩
  have hOU : O ≤ (coatC, g + 1) := ⟨inter_subset_left, le_rfl⟩
  have hlift : I.amalgam.rows.CappedLift hOV := I.isBountiful
    ⟨hOf, Nat.succ_pos g, show g + 1 ≤ #(coatC ∩ coatD) by rw [hOcard]; omega⟩
    ⟨I.erase_mem_faces hyP, Nat.succ_pos g, show g + 1 ≤ #(coatD) by rw [hcard]; omega⟩ hOV
  obtain ⟨q', hq', hq'P, hq'a⟩ := (Rows.cappedLift_iff_forall_exists hOV).mp hlift h hh
    (fun d ↦ a d) (fun d ↦ P (Sum.inl d)) (ha.mono hOU) hPD
    fun d ↦ (haP d (I.amalgam.toCellScheme.below_mono hOU d.2)).symm
  set A : Prof I := fun d ↦
    if hd : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1) then a d
    else if hd' : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) then q' ⟨d, hd'⟩
    else P (Sum.inl d) with hA
  have hAC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)) :
      A d = a d := dite_eq_left hd
  have hAD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)) :
      A d = q' ⟨d, hd⟩ := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)
    · rw [hAC d hdC]
      exact (hq'a ⟨d, ⟨subset_inter hdC.1 hd.1, hdC.2⟩⟩).symm
    · exact (dite_eq_right hdC).trans (dite_eq_left hd)
  have hAP (d : Fin I.amalgam.card) : min (A d) h = min (P (Sum.inl d)) h := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)
    · rw [hAC d hdC]; exact haP d hdC
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, g + 1)
    · rw [hAD d hdD]; exact hq'P ⟨d, hdD⟩
    · have hAd : A d = P (Sum.inl d) := (dite_eq_right hdC).trans (dite_eq_right hdD)
      rw [hAd]
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ A d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hAC d hd).symm).mp ha
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ A d := by
    convert hq' using 1
    funext d
    exact hAD d.1 d.2
  have hfinish (W : Prof I) (hWD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ W d)
      (hWC : ∀ d ∈ I.amalgam.toCellScheme.below (coatC, g + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : donorMax N (withCutoff W ⊥) < min (P (Sum.inr ())) h →
        ∀ x ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ withCutoff W ⊥ x) :
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.last (m + 1)) →
            W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        IsLowAt (g + 1) N T (Sum.inl o) (Sum.inl r) (Sum.inr ())
          (withCutoff (orbitCode (g + 1) W) β) := by
    obtain ⟨β, hβB, hβ, hlow⟩ := exists_codedCutoff hP hh hsh hWP hNinr hTinr hfr
    exact ⟨W, β, ⟨(Rows.isLawfulBelow_congr fun d hd ↦ hWC d hd).mpr hAlC, hWD⟩,
      fun d hd hds ↦ (hWC d ⟨hds, hd⟩).trans (hAC d ⟨hds, hd⟩), hWP, hβB, hβ, hlow⟩
  by_cases hact : donorMax N (withCutoff A ⊥) < min (P (Sum.inr ())) h
  swap
  · exact hfinish A hAlD (fun _ _ ↦ rfl) hAP fun h' ↦ absurd h' hact
  have hMh : donorMax N (withCutoff A ⊥) < h := hact.trans_le (min_le_right _ _)
  have hNP : ∀ f ∈ N, P f = withCutoff A ⊥ f := by
    intro f hf
    obtain ⟨e, rfl, -⟩ := hNQ f hf
    exact eq_of_min_eq_of_lt (hAP e) ((le_donorMax (a := withCutoff A ⊥) hf).trans_lt hMh)
  have hPact : donorMax N P < P (Sum.inr ()) := by
    rw [donorMax_congr hNP]
    exact hact.trans_le (min_le_left _ _)
  -- the prescribed private frontier
  set c := frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff A ⊥) with hc_def
  have hgap : ∀ x ∈ T, min c h ≤ P x := fun x hx ↦
    min_frontier_le_of_isLowAt hPlow hPact hh (hAP o) (hAP r) x hx
  by_cases hch : c ≤ h
  · refine hfinish A hAlD (fun _ _ ↦ rfl) hAP fun _ x hx ↦ ?_
    obtain ⟨t, -, rfl⟩ := hTR x hx
    have h1 := hgap _ hx
    rw [min_eq_left hch] at h1
    have h2 : min c h ≤ min (A (StageType.faceCell I.restrictFace_right t)) h := by
      rw [hAP]; exact le_min ((min_le_left _ _).trans h1) (min_le_right _ _)
    rw [min_eq_left hch] at h2
    exact h2.trans (min_le_left _ _)
  have hhc : h < c := _root_.not_le.mp hch
  -- the donor raising
  have hF : StageType.IsLowFamily (g + 1) I.left I.right I.face o' r' :=
    ⟨I.isLegal_left, I.isLegal_right, I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩
  set fcL := StageType.faceCell I.restrictFace_left with hfcL
  set fcR := StageType.faceCell I.restrictFace_right with hfcR
  set f : Fin I.left.card → Label.{u} := I.left.toCellScheme.splice (g + 1) (fun _ ↦ ⊥)
    fun i ↦ A (fcL i) with hf_def
  set R : Fin I.right.card → Label.{u} := I.right.toCellScheme.splice (g + 1) (fun _ ↦ ⊥)
    fun j ↦ P (Sum.inl (fcR j)) with hR_def
  have hf : H2.LawfulAt I.left (g + 1) f := lawfulAt_left hAlC
  have hR : H2.LawfulAt I.right (g + 1) R := lawfulAt_right (W := amal P) hPD
  have hfle (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i ≤ g + 1) : f i = A (fcL i) :=
    CellScheme.splice_of_le hi
  have hRle (j : Fin I.right.card) (hj : I.right.toCellScheme.grade j ≤ g + 1) :
      R j = P (Sum.inl (fcR j)) := CellScheme.splice_of_le hj
  have hroot (x : Fin I.face.card) :
      fcL (StageType.faceCell I.restrictFace_face_left x) =
        fcR (StageType.faceCell I.restrictFace_face_right x) :=
    StageType.faceCell_faceCell I.restrictFace_left I.restrictFace_right
      I.restrictFace_face_left I.restrictFace_face_right x
  have hag (x : Fin I.face.card) :
      min (f (StageType.faceCell I.restrictFace_face_left x)) h =
        min (R (StageType.faceCell I.restrictFace_face_right x)) h := by
    have hg : I.left.toCellScheme.grade (StageType.faceCell I.restrictFace_face_left x) =
        I.right.toCellScheme.grade (StageType.faceCell I.restrictFace_face_right x) := by
      rw [StageType.grade_faceCell, StageType.grade_faceCell]
    by_cases hx : I.left.toCellScheme.grade (StageType.faceCell I.restrictFace_face_left x) ≤ g + 1
    · rw [hfle _ hx, hRle _ (hg ▸ hx), hroot]; exact hAP _
    · rw [hf_def, hR_def, CellScheme.splice_of_lt (_root_.not_le.mp hx),
        CellScheme.splice_of_lt (_root_.not_le.mp (hg ▸ hx))]
  have hgo : I.left.toCellScheme.grade o' ≤ g + 1 := hs.grade_owner.le
  have hgr : I.left.toCellScheme.grade r' ≤ g + 1 :=
    hs.topGrade_eq ▸ StageType.grade_le_topGrade hs.label_lost
  have hcf : c = min (f o') (visibilityReplace (g + 1) (g + 1) (f r')) := by
    rw [hc_def, hfle o' hgo, hfle r' hgr, ← ho, ← hr]; rfl
  have htop : ∀ t, I.right.label t = ⊤ → I.right.toCellScheme.grade t ≤ g + 1 →
      t ∉ I.right.toScheme.visibleCells Fin.castSuccEmb → h ≤ R t := fun t ht hg _ ↦ by
    rw [hRle t hg]
    have := hgap _ (hTtop t ht)
    rwa [min_eq_right hhc.le] at this
  have hlow : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ g + 1 → R t < h :=
    fun t ht hg ↦ by
      rw [hRle t hg, hNP _ (hLoN t ht hg)]
      exact (le_donorMax (a := withCutoff A ⊥) (hLoN t ht hg)).trans_lt hMh
  obtain ⟨Wt, hWt, hWtr, hWtR, hWtc⟩ :=
    hF.exists_raised hTie hh hb hhc hR hf hag hlow hcf htop
  -- glue the raised donor face on the amalgam
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_right
  have hX : Prod.map (Finset.map (Coatom.right m)) id ((univ : Finset (Fin (m + 1))), g + 1) =
      (coatD, g + 1) := by
    rw [Prod.map_apply, Coatom.univ_map_right]; rfl
  have hinj : Function.Injective fcR := Scheme.faceCell_injective he
  set wt' : Fin I.right.card → Label.{u} := fun j ↦
    if I.right.toCellScheme.grade j ≤ g + 1 then Wt j else A (fcR j) with hwt'
  set W : Prof I := Function.extend fcR wt' A with hW
  have hWf (j : Fin I.right.card) : W (fcR j) = wt' j := hinj.extend_apply _ _ j
  have hWle (j : Fin I.right.card) (hj : I.right.toCellScheme.grade j ≤ g + 1) :
      W (fcR j) = Wt j := (hWf j).trans (ite_eq_left hj)
  have hWgt (j : Fin I.right.card) (hj : ¬ I.right.toCellScheme.grade j ≤ g + 1) :
      W (fcR j) = A (fcR j) := (hWf j).trans (ite_eq_right hj)
  have hWC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, g + 1)) :
      W d = A d := by
    by_cases hex : ∃ j, fcR j = d
    · obtain ⟨j, rfl⟩ := hex
      have hgj : I.right.toCellScheme.grade j ≤ g + 1 := by
        have := hd.2
        rwa [CellScheme.gradedIndex_snd, StageType.grade_faceCell] at this
      have hlj : Fin.last m ∉ I.right.toCellScheme.scope j := by
        intro hm
        have h1 : Fin.last (m + 1) ∈ I.amalgam.toCellScheme.scope (fcR j) := by
          rw [hfcR, StageType.scope_faceCell]
          exact mem_map.mpr ⟨Fin.last m, hm, by simp [Coatom.right]⟩
        have h2 := hd.1 h1
        simp at h2
      obtain ⟨x, rfl⟩ := StageType.exists_faceCell_eq_of_last_notMem I.restrictFace_face_right hlj
      rw [hWle _ hgj, hWtr x, ← hroot]
      have hgx : I.left.toCellScheme.grade (StageType.faceCell I.restrictFace_face_left x) ≤
          g + 1 := by
        rw [StageType.grade_faceCell, ← StageType.grade_faceCell I.restrictFace_face_right]
        exact hgj
      exact hfle _ hgx
    · exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hex ⟨j, hj⟩
  have hWD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ W d := by
    rw [← hX]
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mp ?_
    exact (Rows.isLawfulBelow_congr (R := I.right.rows)
      (X := ((univ : Finset (Fin (m + 1))), g + 1)) (w := fun j ↦ Wt j) (w' := fun j ↦ W (fcR j))
      fun j hj ↦ (hWle j (show I.right.toCellScheme.grade j ≤ g + 1 from hj.2)).symm).mp hWt.1
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P (Sum.inl d)) h := by
    by_cases hex : ∃ j, fcR j = d
    · obtain ⟨j, rfl⟩ := hex
      by_cases hgj : I.right.toCellScheme.grade j ≤ g + 1
      · rw [hWle j hgj, hWtR j, hRle j hgj]
      · rw [hWgt j hgj]; exact hAP _
    · have hWd : W d = A d := Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hex ⟨j, hj⟩
      rw [hWd]; exact hAP d
  refine hfinish W hWD hWC hWP fun _ x hx ↦ ?_
  -- the frontier condition: the frontier is the prescribed one, at most every donor top
  have hob : o ∈ I.amalgam.toCellScheme.below (coatC, g + 1) := by
    rw [ho, CellScheme.mem_below, CellScheme.gradedIndex, StageType.scope_faceCell,
      StageType.grade_faceCell]
    exact ⟨(map_subset_map.mpr (subset_univ _)).trans Coatom.univ_map_left.le, hgo⟩
  have hrb : r ∈ I.amalgam.toCellScheme.below (coatC, g + 1) := by
    rw [hr, CellScheme.mem_below, CellScheme.gradedIndex, StageType.scope_faceCell,
      StageType.grade_faceCell]
    exact ⟨(map_subset_map.mpr (subset_univ _)).trans Coatom.univ_map_left.le, hgr⟩
  have hfW : frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) = c := by
    rw [hc_def]
    unfold Label.frontier
    change min (W o) (visibilityReplace (g + 1) (g + 1) (W r)) =
      min (A o) (visibilityReplace (g + 1) (g + 1) (A r))
    rw [hWC o hob, hWC r hrb]
  rw [hfW]
  obtain ⟨t, ht, rfl⟩ := hTR x hx
  have hgt : I.right.toCellScheme.grade t ≤ g + 1 :=
    (StageType.topGrade_le_iff.mp htb) t ht
  change c ≤ W (fcR t)
  by_cases hvis : t ∈ I.right.toScheme.visibleCells Fin.castSuccEmb
  · obtain ⟨y, rfl⟩ := StageType.exists_faceCell_eq I.restrictFace_face_right hvis
    rw [hWle _ hgt, hWtr y, hcf]
    have hfo := H2.frontier_le_lawfulAt I.isLegal_left hs hf
    refine hfo.2 _ ?_ (StageType.last_notMem_scope_faceCell I.restrictFace_face_left y)
    rw [StageType.label_faceCell, ← StageType.label_faceCell I.restrictFace_face_right]
    exact ht
  · rw [hWle _ hgt]
    exact hWtc t ht hgt hvis

/-- **The capped lift from either coatom into the LOW layer over a good level, from the two
named cases.**  Under the designations of `ProfileTower.Lvl.Good.lowStep_donor` and
`ProfileTower.Lvl.Good.lowStep_private`, the unserved case of the private frontier
(`StageType.LowStepUnserved`) and the tie case of the donor face (`StageType.LowStepTie`) give the
capped lift from either coatom at the grade `g + 1` into `(univ, g + 1)`
(`ProfileTower.Lvl.Good.cappedLift_lowS_of_lowStep`). -/
theorem Lvl.Good.cappedLift_lowS_of_unserved_tie (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1)
    (hU : StageType.LowStepUnserved (g + 1) I.left (Fin.last m) o' r')
    (hTie : StageType.LowStepTie (g + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N)
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ g + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  refine hL.cappedLift_lowS_of_lowStep hgm hx ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hL.lowStep_private hgm hs htb hTie ho hr hNQ hTR hTtop hLoN
  · rw [Finset.mem_singleton.mp hx']
    exact hL.lowStep_donor hgm hs hU ho hr hNQ hTQ hNroot

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.H2One
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2Engine

/-!
# h2 at two points, top grade `1`: the state-level provisions

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; owner lowering at the grade `1` is a hypothesis (`hOL`), refuted at a
legal context by `VaughtConjecture.Continuation.H2OwnerOne`.

At top grade `1` the clause `H2.SelfLowG o r 1 Lo Tops` is an admission of states from donor
raising and owner lowering at the grade `1` (`H2.stateAdmission_one`): the order law at the owner
and the frontier bound (`StageType.IsSourceGapContextAt.frontier_le`) come from the context, as at
the grade `2` (`H2.stateAdmission_two`).  Unlike the grade `2`, owner lowering is a hypothesis here:
`FieldAdmission.ownerLowering_of_isLegal` needs the grade of the owner above the arity of the
common face, and at two points both are `1`.  The root cells `A` of the raise are a parameter
(top cells of the common face avoiding the lost point; `H2.rootTops` is the instance).  The proof
of `FieldAdmission.ownerLowering_of_isLegal` lifts the root of the donor face capped at `h` to the
context and then caps the cells of the owner's grade at `h`
(`CellScheme.Rows.IsLawful.capTopGrade`); with `n < K` the root cells have lower grade and are
kept.  At `K = n = 1` the root cells (scope the common point, grade `1`) have the owner's grade, so
that cap also caps the root, which must be kept literally.  Capping only the cells through the
lost point (`CellScheme.Rows.IsLawful.min_const_of_mem_scope`) keeps the root but needs that
availability carry no root value above `h` into those cells: a root cell of grade `1` with value
above `h` lies below every cell of graded index `(univ, 1)`, the owner's, so some cell of that
graded index other than the owner must carry it.  That is the configuration owner lowering at
grade `1` has to handle.  The designation `Tops` is a parameter, so the
statement serves any designation (in particular one without the root-determined cells).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-- **The state-level provisions at grade `1`**, from donor raising and owner lowering at the
grade `1` (both hypotheses). -/
theorem stateAdmission_one {t' : StageType.{u} α 2} {n : ℕ}
    {g : Fin n ↪ Fin 1} {l : Fin 2} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt 1 (g.trans Fin.castSuccEmb) l o r) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)}
    {A : Set (Fin p.card)}
    (hA : ∀ a ∈ A, p.label a = ⊤ ∧ l ∉ t'.toCellScheme.scope (StageType.faceCell hp a))
    (hDR : DonorRaising (StageType.faceCell hp) (StageType.faceCell htbp) 1 t'.rows.IsLawful
      tb.rows.IsLawful A Tops)
    (hOL : OwnerLowering (StageType.faceCell hp) (StageType.faceCell htbp) o r 1
      t'.rows.IsLawful tb.rows.IsLawful) :
    IsStateAdmission (StageType.faceCell hp) (StageType.faceCell htbp) 1 t'.rows.IsLawful
      tb.rows.IsLawful (SelfLowG o r 1 Lo Tops) := by
  refine selfLow_isStateAdmission A (fun f hf ↦ ?_) (fun f hf a ha ↦ ?_) hDR hOL
  · have := hf.orderly o
    rwa [hs.grade_owner] at this
  · exact hs.frontier_le hf ((StageType.label_faceCell hp a).trans (hA a ha).1) (hA a ha).2

end VaughtConjecture.H2

end
