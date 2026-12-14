-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import VaughtConjecture.Continuation.SourceGapDoubledReading
import VaughtConjecture.Extension.SmallArityOne
import AFKBatch.G6f38a7d00cc6d
import AFKBatch.G2fbf0719f4b32
import AFKBatch.G6559a69895415


-- VaughtConjecture.Continuation.SourceGapTwistedDonor
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapDoubledReading
-- import VaughtConjecture.Extension.SmallArityOne

/-!
# The coatom step for a donor other than the context

Roadmap, Layer 3 ((R2) of the table of 3.4, the coatom step of
`VaughtConjecture.Continuation.SourceGapCoatomStep`).

The coatom step `StageType.HasTopReadingCoatomSteps α` at the arity one is the case of a context
`t'` on two points, the coatom `Fin.castSuccEmb` (the point `0`), its face `p`, and a legal donor
`d'` on two points with face `p` along `Fin.castSuccEmb`.  When `d' = t'` it is compiled through the
doubling (`StageType.exists_coatomStep_self`).  This file treats donors other than the context.

**The doubling does not carry a twist** (`Seed.eq_of_isLawful_doubled`).  In the doubled completion
of a seed with equal coatom types, every lawful labelling takes one value on the two copies of a
cell of `T` along the two coatoms.  So a donor with the scheme of the context and other labels is
not a face of any labelling of the doubled completion: at the input `SeparationObstruction.T α`,
with the donor `TwistedDonor.U α w s` for `s ≠ ⊤`, the copies of the lost top `r` would carry `⊤`
and `s` (`TwistedDonor.not_exists_isLawful_doubled`).  The map that breaks is the collapse
`Seed.doubledCell`: every cell of full scope reads the two copies of a cell alike, and the twist
labels them apart.

**New tops forced by a root top are read by every coface**
(`StageType.readsEachNewTop_of_forall_unique`).  Suppose that each cell `x` of the donor containing
the new point and labelled `⊤` is the only cell of its graded index in the donor and lies above a
cell `y` of the common face, labelled `⊤`, of the same grade and of scope inside that of `x`.  Then
every legal one-point coface of `t'` with face `d'` reads each new top along every root through the
coatom, at every cell of full scope, with `y` as both private cells: the row of a cell of full scope
is lawful (consistency), and availability in it puts `y` below the only cell of the graded index of
`x` (`Scheme.rowAt_le_of_forall_eq`).  At the arity one and a stage that is zero or a limit, the
completion at arity one (`Seed.completionBelowFullGradeOne`, with the apex) is such a coface, so the
top-reading coatom step holds for every legal context and every such donor
(`StageType.exists_coatomStep_of_forall_unique`); the donor need not be the context.

**The twisted donor** (`TwistedDonor.U α w s`): the scheme of `SeparationObstruction.T α` labelled
`(⊤, ⊥, ⊤, w, s)`, for `s ≤ w` self-visible at `2`; it has the face of the input on `{0}`
(`TwistedDonor.restrictFace_U`).  For `w ≠ ⊤` it is not the input (`TwistedDonor.U_ne_T`), its only
new top is `z`, forced by `y` (`TwistedDonor.forall_newTop_U`), and the top-reading coatom step
holds at the source-gap context `T α` with this donor (`TwistedDonor.exists_coatomStep_U`), through
the completion at arity one and not through the doubling.  For `w = ⊤` and `s ≠ ⊤` the new top `o`,
of grade `2`, is not forced by a root top; the coatom step for that donor is not decided here.

**The lift test** (`StageType.min_le_of_forall_rowAt_le`).  If every cell of graded index
`(univ, grade w)` labelled `⊤` in a legal coface reads a new top `x` at least as `s`, then every
lawful labelling `q` agreeing with the coface at a cap above its labels other than `⊤` has
`min (q s) (q w) ≤ q x`.  A lawful labelling violating this excludes the pair `(w, s)` for `x`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme StageType

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n}

/-- **A row reads a cell at least as a cell below it of the same grade**, when the first cell is
the only cell of its graded index: availability in the row (a lawful labelling, by consistency)
puts the second cell below a cell of the graded index of the first. -/
theorem rowAt_le_of_forall_eq (hS : S.rows.IsConsistent) {u y x : Fin S.card}
    (hyx : S.toCellScheme.scope y ⊆ S.toCellScheme.scope x)
    (hg : S.toCellScheme.grade y = S.toCellScheme.grade x)
    (hx : x ∈ S.toCellScheme.below (S.toCellScheme.gradedIndex u))
    (huniq : ∀ x', S.toCellScheme.gradedIndex x' = S.toCellScheme.gradedIndex x → x' = x) :
    S.rowAt u y ≤ S.rowAt u x := by
  obtain ⟨-, -, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall (w := S.rowAt u).mp
    (isLawfulBelow_rowAt hS rfl)
  obtain ⟨u', hu', hle⟩ := ha y x hx hyx hg
  rwa [huniq u' hu'] at hle

end Scheme

namespace StageType

variable {α : Ordinal.{u}} {k m n : ℕ}

/-- **A coface reads each new top that a root top forces by availability**: if every cell `x` of
the donor `d'` containing the new point and labelled `⊤` is the only cell of its graded index in
`d'`, and lies above a cell `y` of the common face `p`, labelled `⊤`, of the same grade and of
scope inside that of `x`, then **every** legal one-point coface `D'` of `t'` with face `d'` along
`f` followed by the new point reads each new top along every root `g.trans f`, at every cell of
full scope (with `y` as both private cells). -/
theorem readsEachNewTop_of_forall_unique {t' : StageType.{u} α k} {D' : StageType.{u} α (k + 1)}
    (hD' : D' ∈ t'.cofaces) {f : Fin m ↪ Fin k} {p : StageType.{u} α m}
    {d' : StageType.{u} α (m + 1)} (hD'd : restrictFace (extendByLast f) D' = some d')
    (hp : restrictFace f t' = some p) (hp' : restrictFace Fin.castSuccEmb d' = some p)
    (hnew : ∀ x : Fin d'.card, Fin.last m ∈ d'.toCellScheme.scope x → d'.label x = ⊤ →
      ∃ y : Fin p.card, p.label y = ⊤ ∧
        d'.toCellScheme.scope (faceCell hp' y) ⊆ d'.toCellScheme.scope x ∧
        p.toCellScheme.grade y = d'.toCellScheme.grade x ∧
        ∀ x', d'.toCellScheme.gradedIndex x' = d'.toCellScheme.gradedIndex x → x' = x)
    (g : Fin n ↪ Fin m) : ReadsEachNewTop hD'.2 (g.trans f) := by
  intro x hx hxl hxt
  -- the new top is a cell of the donor
  have hxv : x ∈ D'.visibleCells (extendByLast f) := by
    rw [Scheme.mem_visibleCells] at hx ⊢
    refine hx.trans ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨extendByLast g i, by rw [← extendByLast_trans]; rfl⟩
  obtain ⟨x₀, hx₀⟩ := D'.toScheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hD'd) hxv
  change faceCell hD'd x₀ = x at hx₀
  subst hx₀
  rw [last_mem_scope_faceCell_iff] at hxl
  rw [label_faceCell] at hxt
  obtain ⟨y, hyt, hys, hyg, huniq⟩ := hnew x₀ hxl hxt
  -- the private cell: the root top `y`, as a cell of the context
  have hyy := faceCell_faceCell hD'.2 hD'd hp hp' y
  have hgx : D'.toCellScheme.grade (faceCell hD'd x₀) = d'.toCellScheme.grade x₀ :=
    grade_faceCell _ _
  refine ⟨faceCell hp y, faceCell hp y, by rw [label_faceCell, hyt], by rw [label_faceCell, hyt],
    le_rfl, by rw [hgx, grade_faceCell, hyg], fun u hu ↦ ?_⟩
  rw [hyy]
  refine Scheme.rowAt_le_of_forall_eq hD'.1.isConsistent ?_ ?_ ?_ ?_
  · rw [scope_faceCell hD'd, scope_faceCell hD'd]
    exact map_subset_map.mpr hys
  · rw [grade_faceCell hD'd, grade_faceCell hD'd, grade_faceCell hp', hyg]
  · rw [CellScheme.mem_below, hu]
    refine ⟨subset_univ _, ?_⟩
    change D'.toCellScheme.grade (faceCell hD'd x₀) ≤ _
    rw [hgx, grade_faceCell, hyg]
  · -- the new top is the only cell of its graded index in the coface
    intro x' hx'
    have hsc : D'.toCellScheme.scope x' = D'.toCellScheme.scope (faceCell hD'd x₀) :=
      congrArg Prod.fst hx'
    have hx'v : x' ∈ D'.visibleCells (extendByLast f) := by
      rw [Scheme.mem_visibleCells, hsc]
      exact (Scheme.mem_visibleCells.mp (D'.toScheme.faceCell_mem_visibleCells _ x₀))
    obtain ⟨x₁, hx₁⟩ :=
      D'.toScheme.exists_faceCell_eq (comap_toScheme_of_restrictFace hD'd) hx'v
    change faceCell hD'd x₁ = x' at hx₁
    subst hx₁
    rw [huniq x₁ (Prod.ext ?_ ?_)]
    · change d'.toCellScheme.scope x₁ = d'.toCellScheme.scope x₀
      have := hsc
      rw [scope_faceCell, scope_faceCell] at this
      exact map_injective _ this
    · have := congrArg Prod.snd hx'
      change D'.toCellScheme.grade (faceCell hD'd x₁) =
        D'.toCellScheme.grade (faceCell hD'd x₀) at this
      rwa [grade_faceCell, grade_faceCell] at this

/-- **The lift test for reading at the tops.**  Let `D'` be legal, `c` a cap above every label of
`D'` other than `⊤`, and `q` a lawful labelling of `D'` agreeing with `D'` at the cap `c`.  If every
cell of graded index `(univ, grade w)` labelled `⊤` in `D'` reads `x` at least as `s`, with `x`
labelled `⊤` and `s`, `x` of grade at most that of `w`, then `min (q s) (q w) ≤ q x`.
Availability from `w` in `q` gives a cell `u` of graded index `(univ, grade w)` with
`q w ≤ q u`; if `min (q s) (q w)` exceeds `c`, then `u` is labelled `⊤` in `D'` and its row,
transformed by locality, gives the inequality.  So a lawful labelling agreeing with `D'` at such a
cap with `q x < min (q s) (q w)` excludes the pair `(w, s)` for `x`. -/
theorem min_le_of_forall_rowAt_le {N : ℕ} {D' : StageType.{u} α N} (hD' : D'.IsLegal)
    {w s x : Fin D'.card} (hsw : D'.toCellScheme.grade s ≤ D'.toCellScheme.grade w)
    (hxw : D'.toCellScheme.grade x ≤ D'.toCellScheme.grade w)
    (hread : ∀ u, D'.toCellScheme.gradedIndex u = (univ, D'.toCellScheme.grade w) →
      D'.label u = ⊤ → D'.rowAt u s ≤ D'.rowAt u x)
    (hxt : D'.label x = ⊤) {c : Label.{u}} (hc : ∀ j, D'.label j ≠ ⊤ → D'.label j < c)
    {q : Fin D'.card → Label.{u}} (hq : D'.rows.IsLawful q)
    (hqc : ∀ j, min (q j) c = min (D'.label j) c) : min (q s) (q w) ≤ q x := by
  have hcx : c ≤ q x := by
    have := hqc x
    rw [hxt, min_top_left] at this
    exact min_eq_right_iff.mp this
  by_cases hm : min (q s) (q w) ≤ c
  · exact hm.trans hcx
  obtain ⟨hcs, hcw⟩ := lt_min_iff.mp (not_le.mp hm)
  -- a cell of graded index `(univ, grade w)` above `w` in `q`
  have hwf := D'.isWellFormed.isWellFormed
  obtain ⟨u₀, hu₀⟩ := (isLegal_iff.mp hD').2.2 (univ, D'.toCellScheme.grade w)
    ⟨D'.univ_mem_faces, hwf.grade_pos w, (hwf.grade_le_card w).trans (card_le_card
      (subset_univ _))⟩
  obtain ⟨u, hu, hwu⟩ := hq.availability w u₀ (by
    rw [show D'.toCellScheme.scope u₀ = univ from congrArg Prod.fst hu₀]
    exact subset_univ _) (congrArg Prod.snd hu₀).symm
  rw [hu₀] at hu
  -- it is labelled `⊤` in `D'`
  have hut : D'.label u = ⊤ := by
    by_contra hne
    have h1 := hqc u
    rw [min_eq_left (hc u hne).le] at h1
    have h2 : min (q u) c < c := h1 ▸ hc u hne
    exact (not_le.mpr h2) (le_min (hcw.le.trans hwu) le_rfl)
  have hr := hread u hu hut
  have hmem {e : Fin D'.card} (he : D'.toCellScheme.grade e ≤ D'.toCellScheme.grade w) :
      e ∈ D'.toCellScheme.below (D'.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, hu]
    exact ⟨subset_univ _, he⟩
  rw [Scheme.rowAt_of_mem (hmem hsw), Scheme.rowAt_of_mem (hmem hxw)] at hr
  obtain ⟨g, σ, hW, he⟩ := hq.locality u
  have hgu : D'.toCellScheme.grade u = D'.toCellScheme.grade w := congrArg Prod.snd hu
  have hqu : q u ≤ g (D'.toCellScheme.grade x) := by
    have := he ⟨u, CellScheme.mem_below_gradedIndex _ u⟩
    simp only [min_self] at this
    rw [this]
    exact (min_le_right _ _).trans (hW.antitone (hgu ▸ hxw))
  have hs' := he ⟨s, hmem hsw⟩
  have hx' := he ⟨x, hmem hxw⟩
  simp only at hs' hx'
  calc min (q s) (q w) ≤ min (q s) (q u) := min_le_min_left _ hwu
    _ ≤ min (σ (D'.rows.row u ⟨x, hmem hxw⟩)) (g (D'.toCellScheme.grade x)) := by
        refine le_min ?_ ((min_le_right _ _).trans hqu)
        rw [hs']
        exact (min_le_left _ _).trans (hW.monotone hr)
    _ = min (q x) (q u) := hx'.symm
    _ ≤ q x := min_le_left _ _

/-- **The coatom step at arity one for a donor whose new tops are forced by root tops**, at a
stage that is zero or a limit: for legal `t'` and `d'` on two points with a common face `p` along
`Fin.castSuccEmb`, if every cell of `d'` containing the new point and labelled `⊤` is the only cell
of its graded index and lies above a cell of `p` labelled `⊤`, of the same grade, the completion at
arity one (`Seed.completionBelowFullGradeOne`) with the apex is a legal one-point coface of `t'`
with face `d'` that reads each new top along every root `g.trans Fin.castSuccEmb`.  No hypothesis
on the context; the donor need not be the context. -/
theorem exists_coatomStep_of_forall_unique (hα : Order.IsSuccPrelimit α)
    {t' d' : StageType.{u} α 2} (ht' : t'.IsLegal) (hd' : d'.IsLegal) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p)
    (hp' : restrictFace Fin.castSuccEmb d' = some p)
    (hnew : ∀ x : Fin d'.card, Fin.last 1 ∈ d'.toCellScheme.scope x → d'.label x = ⊤ →
      ∃ y : Fin p.card, p.label y = ⊤ ∧
        d'.toCellScheme.scope (faceCell hp' y) ⊆ d'.toCellScheme.scope x ∧
        p.toCellScheme.grade y = d'.toCellScheme.grade x ∧
        ∀ x', d'.toCellScheme.gradedIndex x' = d'.toCellScheme.gradedIndex x → x' = x)
    {n : ℕ} (g : Fin n ↪ Fin 1) {h : Fin n ↪ Fin 2} (hg : g.trans Fin.castSuccEmb = h) :
    ∃ (D' : StageType.{u} α 3) (hD' : D' ∈ t'.cofaces),
      restrictFace (extendByLast Fin.castSuccEmb) D' = some d' ∧ ReadsEachNewTop hD'.2 h ∧
        ReadsEachNewTopAtTops hD'.2 h := by
  obtain ⟨D', hD', h₁, h₂, -⟩ :=
    (Seed.ofCoatoms ht' hd' hp hp').completionBelowFullGradeOne.exists_coatomExtension hα
  subst hg
  have hr := readsEachNewTop_of_forall_unique ⟨hD', h₁⟩ h₂ hp hp' hnew g
  exact ⟨D', ⟨hD', h₁⟩, h₂, hr, hr.atTops⟩

end StageType

namespace Seed

variable {α : Ordinal.{u}} (I : Seed.{u} α 1) (hLR : I.left = I.right)

/-- **The doubled completion carries no twist**: in every lawful labelling of the doubled
completion, the two copies of a cell of `T` along the two coatoms have one label.  So no lawful
labelling of it restricts to `T` on one coatom and to `T` with other labels on the other. -/
theorem eq_of_isLawful_doubled (hI : I.left.IsLegal) {q : Fin (I.doubled hLR).card → Label.{u}}
    (hq : (I.doubled hLR).rows.IsLawful q) (c : Fin I.left.card) :
    q (I.old hLR (StageType.faceCell I.restrictFace_left c)) =
      q (I.old hLR (StageType.faceCell (I.restrictFace_right_left hLR) c)) := by
  have hmem (e : Fin I.amalgam.card) : I.old hLR e ∈
      (I.doubled hLR).toCellScheme.below ((univ : Finset (Fin 3)), 2) := by
    rw [CellScheme.mem_below, gradedIndex_old]
    exact ⟨subset_univ _, I.grade_le_two e⟩
  refine I.eq_of_isLawfulBelow_doubled hLR hI le_rfl (hq.isLawfulBelow _) (hmem _) (hmem _) ?_
  rw [doubledCell_old, doubledCell_old, doublingCell_faceCell_left, doublingCell_faceCell_right]

end Seed

namespace TwistedDonor

open SeparationObstruction

variable (α : Ordinal.{u}) {w s : Label.{u}}

/-- **The twisted donor**: the scheme of the input `SeparationObstruction.T α`, labelled
`(⊤, ⊥, ⊤, w, s)`; lawful for `w`, `s` self-visible at `2` with `s ≤ w`. -/
noncomputable def U (hw : IsSelfVisible 2 w) (hs : IsSelfVisible 2 s) (hsw : s ≤ w)
    (hwα : AtStage α w) (hsα : AtStage α s) : StageType.{u} α 2 where
  toScheme := S
  label := lab ⊤ w s
  isWellFormed := isLegal_S.isWellFormed
  isCoded := isLegal_S.isCoded
  isLawful := isLawful_lab (isSelfVisible_top 1) hw hs le_top (by simp [min_eq_right hsw])
  atStage d := by
    fin_cases d
    exacts [Or.inr rfl, Or.inl (WithBot.bot_lt_coe _), Or.inr rfl, hwα, hsα]

variable {α} (hw : IsSelfVisible 2 w) (hs : IsSelfVisible 2 s) (hsw : s ≤ w)
  (hwα : AtStage α w) (hsα : AtStage α s)

theorem isLegal_U : (U α hw hs hsw hwα hsα).IsLegal := isLegal_S

/-- The face on `{0}` of the input. -/
theorem mem_faces : univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ cells.faces := by
  change _ ∈ Geometry.intervalPlan univ
  decide

/-- **The donor has the face of the input on `{0}`**: the only cell visible there is `y`,
labelled `⊤` in both. -/
theorem restrictFace_U :
    restrictFace Fin.castSuccEmb (U α hw hs hsw hwα hsα) =
      restrictFace Fin.castSuccEmb (T α) := by
  rw [restrictFace_of_mem _ _ mem_faces, restrictFace_of_mem _ _ mem_faces]
  congr 1
  refine StageType.ext rfl fun i j hij ↦ ?_
  have key : ∀ d : Fin 5, d ∈ S.{u}.visibleCells (Fin.castSuccEmb : Fin 1 ↪ Fin 2) → d = 0 := by
    intro d hd
    rw [Scheme.mem_visibleCells] at hd
    have hd' : cells.scope d ⊆ univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) := by
      intro x hx
      obtain ⟨i, hi⟩ := hd hx
      exact mem_map.mpr ⟨i, mem_univ _, hi⟩
    clear hd
    revert hd'
    revert d
    decide
  change lab ⊤ w s (S.cellMap _ i) = lab ⊤ ⊤ ⊤ (S.cellMap _ j)
  rw [key _ (S.cellMap_mem _ i), key _ (S.cellMap_mem _ j)]
  rfl

/-- **The donor is not the context** when `w` is not `⊤`. -/
theorem U_ne_T (hwt : w ≠ ⊤) : U α hw hs hsw hwα hsα ≠ T α := fun he ↦
  hwt (label_congr he (i := (3 : Fin 5)) (j := (3 : Fin 5)) rfl)

variable (α) in
/-- The face of the input on `{0}`: the cell `y`, labelled `⊤`. -/
noncomputable abbrev face : StageType.{u} α 1 := (T α).comap Fin.castSuccEmb mem_faces

variable (α) in
theorem restrictFace_T : restrictFace Fin.castSuccEmb (T α) = some (face α) :=
  restrictFace_of_mem _ _ mem_faces

theorem restrictFace_U_face :
    restrictFace Fin.castSuccEmb (U α hw hs hsw hwα hsα) = some (face α) :=
  (restrictFace_U hw hs hsw hwα hsα).trans (restrictFace_T α)

/-- **The new tops of the donor are forced by the root top**, when `w` is not `⊤`: the only cell
containing the new point and labelled `⊤` is `z`, the only cell of its graded index, above `y` of
the same grade. -/
theorem forall_newTop_U (hwt : w ≠ ⊤) (x : Fin (U α hw hs hsw hwα hsα).card)
    (hxl : Fin.last 1 ∈ (U α hw hs hsw hwα hsα).toCellScheme.scope x)
    (hxt : (U α hw hs hsw hwα hsα).label x = ⊤) :
    ∃ y : Fin (face α).card, (face α).label y = ⊤ ∧
      (U α hw hs hsw hwα hsα).toCellScheme.scope
          (faceCell (restrictFace_U_face hw hs hsw hwα hsα) y) ⊆
        (U α hw hs hsw hwα hsα).toCellScheme.scope x ∧
      (face α).toCellScheme.grade y = (U α hw hs hsw hwα hsα).toCellScheme.grade x ∧
      ∀ x', (U α hw hs hsw hwα hsα).toCellScheme.gradedIndex x' =
        (U α hw hs hsw hwα hsα).toCellScheme.gradedIndex x → x' = x := by
  have hst : s ≠ ⊤ := fun h ↦ hwt (top_le_iff.mp (h ▸ hsw))
  have key : ∀ x : Fin 5, 1 ∈ cells.scope x → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases key x hxl with rfl | rfl | rfl | rfl
  · exact absurd hxt (by simp [U, lab])
  · obtain ⟨y, hy⟩ := exists_faceCell_eq_of_last_notMem (restrictFace_U_face hw hs hsw hwα hsα)
      (s := (0 : Fin 5)) (show (1 : Fin 2) ∉ cells.scope 0 by decide)
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rw [← label_faceCell (restrictFace_U_face hw hs hsw hwα hsα), hy]
      rfl
    · rw [hy]
      change cells.scope 0 ⊆ cells.scope 2
      decide
    · rw [← grade_faceCell (restrictFace_U_face hw hs hsw hwα hsα), hy]
      rfl
    · intro x' hx'
      have key' : ∀ x' : Fin 5, cells.gradedIndex x' = cells.gradedIndex 2 → x' = 2 := by decide
      exact key' x' hx'
  · exact absurd hxt (by simpa [U, lab] using hwt)
  · exact absurd hxt (by simpa [U, lab] using hst)

/-- **The coatom step for the twisted donor**, at a stage that is zero or a limit: when `w` is not
`⊤` (so the donor is not the context, `TwistedDonor.U_ne_T`), some legal one-point coface of the
source-gap context `SeparationObstruction.T α` has face the donor along `extendByLast
Fin.castSuccEmb` and reads each new top along the root `{0}`, at every cell of full scope. -/
theorem exists_coatomStep_U (hα : Order.IsSuccPrelimit α) (hwt : w ≠ ⊤) :
    ∃ (D' : StageType.{u} α 3) (hD' : D' ∈ (T α).cofaces),
      restrictFace (extendByLast Fin.castSuccEmb) D' = some (U α hw hs hsw hwα hsα) ∧
      ReadsEachNewTop hD'.2 (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∧
      ReadsEachNewTopAtTops hD'.2 (Fin.castSuccEmb : Fin 1 ↪ Fin 2) :=
  exists_coatomStep_of_forall_unique hα (isLegal_T α) (isLegal_U hw hs hsw hwα hsα)
    (restrictFace_T α)
    (restrictFace_U_face hw hs hsw hwα hsα) (forall_newTop_U hw hs hsw hwα hsα hwt)
    (Function.Embedding.refl _) (Function.Embedding.ext fun _ ↦ rfl)

variable (α) in
/-- The seed of the input with itself. -/
noncomputable abbrev seed : Seed.{u} α 1 :=
  Seed.ofCoatoms (isLegal_T α) (isLegal_T α) (restrictFace_T α) (restrictFace_T α)

/-- **The doubling breaks for the twisted donor**: when `s` is not `⊤`, no lawful labelling of the
doubled completion of the input with itself restricts to the labels of the input on the first
coatom and to those of the donor on the second; the copies of the lost top `r` would carry `⊤`
and `s` (`Seed.eq_of_isLawful_doubled`). -/
theorem not_exists_isLawful_doubled (hst : s ≠ ⊤) :
    ¬ ∃ q : Fin ((seed α).doubled rfl).card → Label.{u}, ((seed α).doubled rfl).rows.IsLawful q ∧
      (∀ c, q ((seed α).old rfl (faceCell (seed α).restrictFace_left c)) = (T α).label c) ∧
      ∀ c, q ((seed α).old rfl (faceCell ((seed α).restrictFace_right_left rfl) c)) =
        (U α hw hs hsw hwα hsα).label c := by
  rintro ⟨q, hq, hl, hr⟩
  have he := (seed α).eq_of_isLawful_doubled rfl (isLegal_T α) hq (cellT α 4)
  have h4 : (T α).label (cellT α 4) = (U α hw hs hsw hwα hsα).label (cellT α 4) :=
    ((hl _).symm.trans he).trans (hr _)
  exact hst h4.symm

end TwistedDonor

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapTwistedEntry
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapMixedSeed
-- import VaughtConjecture.Continuation.SourceGapTwistedDonor

/-!
# The twisted entry is forced at the tops of a full-catalogue layer, and the LOW admission

Roadmap, Layer 3 ((R2) of the table of 3.4, the coatom step for a donor other than the context);
the mixed entry of `VaughtConjecture.Continuation.SourceGapMixedEntry` and the twisted donor of
`VaughtConjecture.Continuation.SourceGapTwistedDonor`.

**The twisted seed.**  The input `SeparationObstruction.T α` (labels `(⊤, ⊥, ⊤, ⊤, ⊤)`) with the
donor `TwistedDonor.Utop` (the same scheme, labels `(⊤, ⊥, ⊤, ⊤, v)`), over the face `{0}`
(`TwistedDonor.seedU`).  For `v ≠ ⊤` the donor is not the context, its copy `r'` of the lost top is
not `⊤`, and its new top `o'` is not forced by a root top (so
`StageType.exists_coatomStep_of_forall_unique` does not apply).  The amalgam of the twisted seed
has the scheme of the amalgam of the input with itself (`TwistedDonor.amalgam_seedU`, through
`TwistedDonor.amalgam_congr`, without unfolding the cardinalities), so its completion at the arity
one has the scheme `(MixedSeed.I α).fieldLayerOne` (`TwistedDonor.fieldLayerOne_seedU`).

**(b) The full-catalogue completion does not read `o'` at its tops** (compiled in this repository).
* `Scheme.twistedLabelling o' r' e b`: `ω * b + 2` at `o'`, `min (e r') (ω * b + 2)` at `r'`, the
  collapse of `e` above `ω * b + 2` elsewhere; lawful for a lawful `e` at least `ω * b + 2` at `o`,
  `r`, `o'`, with **no condition at `r'`** (`Scheme.IsMixedSite.isLawful_twistedLabelling`).
* `Scheme.IsMixedSite.exists_top_lt_of_serves_twisted`: in a sheet layer at grade `2` serving the
  capped agreements, every lawful labelling `⊤` at `o`, `r`, `o'` labels `⊤` a new cell reading `o'`
  strictly below `y`, `z`, `o`, `r` (the forcing of `Scheme.IsMixedSite.exists_top_lt_of_serves`,
  with the least value taken over `o`, `r`, `o'` only).
* At the seed: `MixedSeed.not_exists_reading_fieldLayerOne_twisted` and
  `MixedSeed.exists_top_lt_fieldLayerOne_twisted`; with the glued labelling of the twisted seed
  (`TwistedDonor.isLawful_gluedU`, `TwistedDonor.gluedU_values`: `⊤` at `o`, `r`, `o'`, `v` at
  `r'`), every lawful labelling of the completion extending it, among them the completion's own
  labelling (`TwistedDonor.exists_extension_gluedU`), fails the reading at the tops
  (`TwistedDonor.not_exists_reading_of_extends`).  So the doubling is not the only design that
  breaks for a twist: the full catalogue breaks too, whatever the label of `r'`.

**B-T3 at the twisted seed: the LOW admission** (`TwistedDonor.LowAdmitted α st b`), on states of
the cells of the amalgam with a cutoff `b`: the designated donor cells are `z'`, `e'`, `o'`,
`r'`; the tops `z'`, `o'`; the frontier `min (st o) (R₂ (st r))`; if `max (st e') (st r') < b`
then every designated top is at least `max b frontier`.
* (i) `TwistedDonor.not_lowAdmitted_of_lt`: a state reading `o'` strictly below `o` and `r` is not
  admitted at any cutoff above its non-top donor values; `TwistedDonor.exists_not_lowAdmitted_row`:
  the offending rows of the full-catalogue completion are such states.  The glued state is admitted
  at every cutoff (`TwistedDonor.lowAdmitted_glued`).
* (ii) `TwistedDonor.eq_top_of_forall_lowAdmitted`: for **every** completion below the full grade of
  the seed, a lawful labelling with `o`, `r` at `⊤` in which every cell of full scope and grade `2`
  labelled `⊤` has an admitted state (at a cutoff above its non-top donor values) has `o'` at `⊤`.
  `TwistedDonor.not_forall_lowAdmitted`: the full-catalogue completion carries a lawful labelling
  (`TwistedDonor.exists_twisted_extension`: context at `⊤`, `o'` at `ω * b₀ + 2`) violating that
  hypothesis at every cutoff above its value at `r'`.

Not compiled here: a completion whose rows at the grade `2` are restricted to admitted states (its
legality, in particular bountifulness, is the open clause of the admission design that provides
admitted entries to the lifts), and the recognition step from admitted rows to admitted states of
lawful labellings.  The determination from the admission asks the admission of the states, which is
what recognition is to provide.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace Scheme

variable {n : ℕ} {S : Scheme.{u} n} {y z o r z' o' r' : Fin S.card}

variable (o' r') in
/-- The **twisted labelling** of `e` at the block `b`: the grid point `h = ω * b + 2` at `o'`,
`min (e r') h` at `r'`, and elsewhere the collapse of `e` above `h`. -/
noncomputable def twistedLabelling (e : Fin S.card → Label.{u}) (b : ℕ) :
    Fin S.card → Label.{u} :=
  fun d ↦ if d = o' then gridPoint 2 b else if d = r' then min (e r') (gridPoint 2 b)
    else Label.collapse (ω * (b : Ordinal.{u})) 2 (e d)

theorem twistedLabelling_o' {e : Fin S.card → Label.{u}} {b : ℕ} :
    twistedLabelling o' r' e b o' = gridPoint 2 b := ite_eq_left rfl

theorem twistedLabelling_r' {e : Fin S.card → Label.{u}} {b : ℕ} (hb : gridPoint 2 b ≤ e o') :
    twistedLabelling o' r' e b r' = min (e r') (gridPoint 2 b) := by
  by_cases h : r' = o'
  · subst h
    rw [twistedLabelling_o', min_eq_right hb]
  · rw [twistedLabelling, ite_eq_right h, ite_eq_left rfl]

theorem twistedLabelling_of_ne {e : Fin S.card → Label.{u}} {b : ℕ} {d : Fin S.card}
    (h₁ : d ≠ o') (h₂ : d ≠ r') :
    twistedLabelling o' r' e b d = Label.collapse (ω * (b : Ordinal.{u})) 2 (e d) := by
  rw [twistedLabelling, ite_eq_right h₁, ite_eq_right h₂]

/-- The collapse above `h` is at least the value capped at `h`. -/
theorem min_le_collapse (b : ℕ) (x : Label.{u}) :
    min x (gridPoint 2 b) ≤ Label.collapse (ω * (b : Ordinal.{u})) 2 x := by
  rcases le_or_gt (gridPoint 2 b) x with h | h
  · rw [collapse_of_le h]; exact le_top
  · rw [Label.collapse, reduce_of_lt h]; exact min_le_left _ _

/-- The start `ω * b` of a block is zero or a limit. -/
private theorem isSuccPrelimit_block' (b : ℕ) : Order.IsSuccPrelimit (ω * (b : Ordinal.{u})) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right ω _)


namespace IsMixedSite

variable (hs : S.IsMixedSite y z o r z' o' r')
include hs

/-- **The twisted labelling agrees with `e` capped at `h`.** -/
theorem min_twistedLabelling {e : Fin S.card → Label.{u}} {b : ℕ} (hb : gridPoint 2 b ≤ e o')
    (d : Fin S.card) :
    min (twistedLabelling o' r' e b d) (gridPoint 2 b) = min (e d) (gridPoint 2 b) := by
  by_cases h₁ : d = o'
  · subst h₁
    rw [twistedLabelling_o', min_self, min_eq_right hb]
  by_cases h₂ : d = r'
  · subst h₂
    rw [twistedLabelling_r' hb, min_assoc, min_self]
  rw [twistedLabelling_of_ne h₁ h₂]
  rcases le_or_gt (gridPoint 2 b) (e d) with h | h
  · rw [collapse_of_le h, min_eq_right h, min_top_left]
  · rw [Label.collapse, reduce_of_lt h]

/-- **The twisted labelling is lawful** for a lawful labelling `e` at least `h = ω * b + 2` at `o`,
`r`, `o'` (with no condition at `r'`). -/
theorem isLawful_twistedLabelling {e : Fin S.card → Label.{u}} (he : S.rows.IsLawful e) {b : ℕ}
    (hb : ∀ c, (c = o ∨ c = r ∨ c = o') → gridPoint 2 b ≤ e c) :
    S.rows.IsLawful (twistedLabelling o' r' e b) := by
  set g := twistedLabelling o' r' e b with hg_def
  obtain ⟨hoy, hoz, ho'y, ho'z'⟩ := hs.le_of_isLawful he
  have hbo' := hb o' (.inr (.inr rfl))
  have hctx (d : Fin S.card) (hd : d = y ∨ d = z ∨ d = o ∨ d = r) : gridPoint 2 b ≤ e d := by
    have ho := hb o (.inl rfl)
    rcases hd with rfl | rfl | rfl | rfl
    exacts [ho.trans hoy, ho.trans hoz, ho, hb _ (.inr (.inl rfl))]
  have hne (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o') : e c ≠ ⊥ := fun h ↦ by
    have h' := hb c hc
    rw [h, le_bot_iff] at h'
    exact WithBot.coe_ne_bot h'
  have hrow (c : Fin S.card) (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
      S.rows.row c d = S.rowAt c d := (rowAt_of_mem d.2).symm
  have hg_o' : g o' = gridPoint 2 b := twistedLabelling_o'
  have hg_r' : g r' = min (e r') (gridPoint 2 b) := twistedLabelling_r' hbo'
  have hg_ne (d : Fin S.card) (h₁ : d ≠ o') (h₂ : d ≠ r') :
      g d = Label.collapse (ω * (b : Ordinal.{u})) 2 (e d) := twistedLabelling_of_ne h₁ h₂
  have hag (d : Fin S.card) : min (g d) (gridPoint 2 b) = min (e d) (gridPoint 2 b) :=
    hs.min_twistedLabelling hbo' d
  -- the context cells are `⊤`
  have hg_ctx (d : Fin S.card) (hd : d = y ∨ d = z ∨ d = o ∨ d = r) : g d = ⊤ := by
    have hnd := hs.not_donor hd
    rw [hg_ne d (fun h ↦ hnd (.inl h)) (fun h ↦ hnd (.inr h)), collapse_of_le (hctx d hd)]
  have hg_bot (d : Fin S.card) (hd : e d = ⊥) : g d = ⊥ := by
    by_cases h₁ : d = o'
    · exact absurd hd (hne d (.inr (.inr h₁)))
    by_cases h₂ : d = r'
    · rw [h₂, hg_r', ← h₂, hd, min_eq_left bot_le]
    · rw [hg_ne d h₁ h₂, hd, collapse_bot]
  have hdon (c : Fin S.card) (hc : c = o' ∨ c = r') :
      IsSelfVisible 2 (g c) ∧ g c ≤ gridPoint 2 b ∧ g c ≤ e c := by
    rcases hc with rfl | rfl
    · rw [hg_o']; exact ⟨isSelfVisible_gridPoint 2 b, le_rfl, hbo'⟩
    · rw [hg_r']
      have := he.orderly c
      rw [(hs.grade_eq_two_iff c).mpr (.inr (.inr (.inr rfl)))] at this
      exact ⟨this.min (isSelfVisible_gridPoint 2 b), min_le_right _ _, min_le_left _ _⟩
  refine ⟨fun d ↦ ?_, fun c ↦ ?_, fun s t hst hgr ↦ ?_⟩
  · -- order
    by_cases h₁ : d = o'
    · rw [h₁, hg_o', (hs.grade_eq_two_iff o').mpr (.inr (.inr (.inl rfl)))]
      exact isSelfVisible_gridPoint 2 b
    by_cases h₂ : d = r'
    · rw [h₂, hg_r', (hs.grade_eq_two_iff r').mpr (.inr (.inr (.inr rfl)))]
      have := he.orderly r'
      rw [(hs.grade_eq_two_iff r').mpr (.inr (.inr (.inr rfl)))] at this
      exact this.min (isSelfVisible_gridPoint 2 b)
    · rw [hg_ne d h₁ h₂]
      exact (he.orderly d).reduce _
  · -- locality
    have hgr2 (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
        S.toCellScheme.grade d ≤ 2 := hs.grade_le d
    by_cases hc2 : S.toCellScheme.grade c = 2
    · rcases (hs.grade_eq_two_iff c).mp hc2 with hc | hc | hc | hc
      · -- a context cell: the section is `⊤` at the cells read other than at `⊥`
        refine transformsTo_of_eq_bot_iff _ hgr2 (isSelfVisible_top 2) _ _ fun d ↦ ?_
        rw [hg_ctx c (.inr (.inr (.inl hc))), min_top_right]
        split_ifs with hd
        · have h := (he.locality c).eq_bot hd
          simp only [_root_.min_eq_bot, hne c (.inl hc), or_false] at h
          exact hg_bot d h
        · exact hg_ctx d ((hs.rowAt_context c (.inl hc) d).mp (hrow c d ▸ hd))
      · refine transformsTo_of_eq_bot_iff _ hgr2 (isSelfVisible_top 2) _ _ fun d ↦ ?_
        rw [hg_ctx c (.inr (.inr (.inr hc))), min_top_right]
        split_ifs with hd
        · have h := (he.locality c).eq_bot hd
          simp only [_root_.min_eq_bot, hne c (.inr (.inl hc)), or_false] at h
          exact hg_bot d h
        · exact hg_ctx d ((hs.rowAt_context c (.inr hc) d).mp (hrow c d ▸ hd))
      all_goals
        -- a donor cell: the locality of `e` capped at the value of `g`
        obtain ⟨hsv, hgh, hge⟩ := hdon c (by first | exact .inl hc | exact .inr hc)
        convert (he.locality c).min_const hgr2 hsv using 1
        funext d
        calc min (g d) (g c) = min (min (g d) (gridPoint 2 b)) (g c) := by
              rw [min_assoc, min_eq_right hgh]
          _ = min (min (e d) (gridPoint 2 b)) (g c) := by rw [hag]
          _ = min (e d) (g c) := by rw [min_assoc, min_eq_right hgh]
          _ = min (min (e d) (e c)) (g c) := by rw [min_assoc, min_eq_right hge]
    · -- a cell of grade at most `1`: the collapse of the locality of `e`
      have hc1 : S.toCellScheme.grade c ≤ 1 := by have := hs.grade_le c; omega
      have hnd (d : Fin S.card) (hd : S.toCellScheme.grade d ≤ 1) : d ≠ o' ∧ d ≠ r' :=
        ⟨fun h ↦ by rw [h, (hs.grade_eq_two_iff o').mpr (.inr (.inr (.inl rfl)))] at hd; omega,
          fun h ↦ by rw [h, (hs.grade_eq_two_iff r').mpr (.inr (.inr (.inr rfl)))] at hd; omega⟩
      have hK (d : S.toCellScheme.below (S.toCellScheme.gradedIndex c)) :
          S.toCellScheme.grade d ≤ 1 := d.2.2.trans hc1
      convert (he.locality c).collapse (isSuccPrelimit_block' b) hK (by omega : 1 < 2) using 1
      funext d
      rw [Function.comp_apply, hg_ne _ (hnd d (hK d)).1 (hnd d (hK d)).2,
        hg_ne c (hnd c hc1).1 (hnd c hc1).2]
      exact ((monotone_reduce _).map_min).symm
  · -- availability
    obtain ⟨u', hu', hle⟩ := he.availability s t hst hgr
    refine ⟨u', hu', ?_⟩
    by_cases hso : s = o'
    · rw [hso, hg_o']
      have hu'h : gridPoint 2 b ≤ e u' := hbo'.trans (hso ▸ hle)
      by_cases hu1 : u' = o'
      · rw [hu1, hg_o']
      by_cases hu2 : u' = r'
      · rw [hu2, hg_r', min_eq_right (hu2 ▸ hu'h)]
      · rw [hg_ne u' hu1 hu2, collapse_of_le hu'h]; exact le_top
    by_cases hsr : s = r'
    · rw [hsr, hg_r']
      have hle' : e r' ≤ e u' := hsr ▸ hle
      by_cases hu1 : u' = o'
      · rw [hu1, hg_o']; exact min_le_right _ _
      by_cases hu2 : u' = r'
      · rw [hu2, hg_r']
      · rw [hg_ne u' hu1 hu2]; exact (min_le_min_right _ hle').trans (min_le_collapse b _)
    by_cases hud : u' = o' ∨ u' = r'
    · exfalso
      have hgu : S.toCellScheme.grade u' = 2 := (hs.grade_eq_two_iff u').mpr (.inr (.inr hud))
      have hgt : S.toCellScheme.grade t = 2 := by
        rw [← hgu]; exact (congrArg Prod.snd hu').symm
      rcases (hs.grade_eq_two_iff s).mp (hgr.trans hgt) with h | h | h | h
      · exact hs.not_scope_subset s u' (.inl h) hud (hst.trans (congrArg Prod.fst hu').symm.le)
      · exact hs.not_scope_subset s u' (.inr h) hud (hst.trans (congrArg Prod.fst hu').symm.le)
      · exact hso h
      · exact hsr h
    · rw [hg_ne s hso hsr, hg_ne u' (fun h ↦ hud (.inl h)) (fun h ↦ hud (.inr h))]
      exact monotone_reduce _ hle

end IsMixedSite

/-! ### The twisted entry is forced -/

variable {M : ℕ} {ε : Fin M → Fin S.card → Label.{u}} {σ : Fin M → Bool}
  {κ : (Fin S.card → Label.{u}) → Label.{u}}
  {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}

/-- An old cell lies below every new cell of a sheet layer at grade `2` over a site. -/
private theorem old_mem_below_new' (hs : S.IsMixedSite y z o r z' o' r') (c : Fin S.card)
    (i : Fin M) : Fin.castAdd M c ∈ (S.sheetLayer 2 ε σ κ hS).toCellScheme.below
      ((S.sheetLayer 2 ε σ κ hS).toCellScheme.gradedIndex (Fin.natAdd S.card i)) := by
  rw [appendFullCellsScheme_gradedIndex_natAdd, CellScheme.mem_below,
    appendFullCellsScheme_gradedIndex_castAdd]
  exact ⟨subset_univ _, hs.grade_le c⟩

/-- A new cell labelled `⊤` reads every old cell labelled `⊤` other than at `⊥`. -/
private theorem ne_bot_of_eq_top' (hs : S.IsMixedSite y z o r z' o' r')
    {q : Fin (S.card + M) → Label.{u}} (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    {i : Fin M} (hi : q (Fin.natAdd S.card i) = ⊤) {c : Fin S.card}
    (hc : q (Fin.castAdd M c) = ⊤) : ε i c ≠ ⊥ := by
  intro h
  have h' := (hq.locality (Fin.natAdd S.card i)).eq_bot (d := ⟨_, old_mem_below_new' hs c i⟩)
    (by rw [sheetLayer_row_natAdd, sheetRow_castAdd, h])
  simp only [hc, hi, min_self] at h'
  exact top_ne_bot h'

/-- A catalogue entry other than `⊥` at a cell of grade `2` is a grid point at grade `2`. -/
private theorem exists_eq_gridPoint' {a : Fin S.card → Label.{u}} (ha : a ∈ S.catalogue 2)
    {c : Fin S.card} (hc : S.toCellScheme.grade c = 2) (hne : a c ≠ ⊥) :
    ∃ b ≤ 2 * S.card, a c = gridPoint 2 b := by
  have hv : IsSelfVisible 2 (a c) := hc ▸ (mem_catalogue.mp ha).1.orderly c
  rcases mem_codeGrid.mp (mem_codeGrid_of_mem_catalogue ha c) with h | ⟨b, hb, f, hf, h⟩
  · exact absurd h hne
  · rw [h, isSelfVisible_coe, Label.omega0_mul_add_natCast_mod, Nat.cast_le] at hv
    obtain rfl : f = 2 := le_antisymm hf hv
    exact ⟨b, hb, h⟩

namespace IsMixedSite

variable (hs : S.IsMixedSite y z o r z' o' r')
include hs

/-- **The twisted entry is forced at the tops.**  In a sheet layer at grade `2` over a site, with
entries in the canonical catalogue and some new cell, serving the capped agreements, every lawful
labelling `⊤` at `o`, `r`, `o'` (with no condition at `r'`) labels `⊤` a new cell whose entry
reads `o'` strictly below every context cell. -/
theorem exists_top_lt_of_serves_twisted (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M)
    (hserve : S.ServesAgreements 2 ε σ κ) {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.sheetLayer 2 ε σ κ hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o') → q (Fin.castAdd M c) = ⊤) :
    ∃ j, q (Fin.natAdd S.card j) = ⊤ ∧
      ∀ s, (s = y ∨ s = z ∨ s = o ∨ s = r) → ε j o' < ε j s := by
  -- availability from `o` gives a new cell `u` labelled `⊤`
  obtain ⟨u, hu, hle⟩ := hq.availability (Fin.castAdd M o) (Fin.natAdd S.card j₀)
    (by rw [appendFullCellsScheme_scope_natAdd]; exact subset_univ _)
    (by rw [appendFullCellsScheme_grade_castAdd, appendFullCellsScheme_grade_natAdd, hs.grade_o])
  rw [htop o (.inl rfl), top_le_iff] at hle
  rw [appendFullCellsScheme_gradedIndex_natAdd] at hu
  obtain ⟨i, rfl⟩ := exists_natAdd_eq_sheetLayer hu
  set e := ε i with he_def
  obtain ⟨hel, -, hecode⟩ := mem_catalogue.mp (hε i)
  have hne (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o') : e c ≠ ⊥ :=
    ne_bot_of_eq_top' hs hq hle (htop c hc)
  -- the least value of `e` at `o`, `r`, `o'`, a grid point `ω * b + 2`
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image ({o, r, o'} : Finset (Fin S.card)) e
    ⟨o, by simp⟩
  have hx₀' : x₀ = o ∨ x₀ = r ∨ x₀ = o' := by simpa using hx₀
  have hmin' (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o') : e x₀ ≤ e c :=
    hmin c (by simpa using hc)
  have hg₀ : S.toCellScheme.grade x₀ = 2 := by
    rcases hx₀' with rfl | rfl | rfl
    exacts [hs.grade_o, hs.grade_r, hs.grade_o']
  obtain ⟨b, hb, hbx⟩ := exists_eq_gridPoint' (hε i) hg₀ (hne x₀ hx₀')
  have hgb (c : Fin S.card) (hc : c = o ∨ c = r ∨ c = o') : gridPoint 2 b ≤ e c :=
    hbx ▸ hmin' c hc
  -- the twisted labelling and its code
  set g := twistedLabelling o' r' e b
  have hg : S.rows.IsLawful g := hs.isLawful_twistedLabelling hel hgb
  have hsplice : S.toCellScheme.splice 2 (fun _ ↦ ⊥) g = g :=
    funext fun d ↦ CellScheme.splice_of_le (hs.grade_le d)
  have hmem : orbitCode 2 g ∈ S.catalogue 2 := by
    have h := orbitCode_splice_bot_mem_catalogue (hg.isLawfulBelow (univ, 2))
    rwa [hsplice] at h
  obtain ⟨hoy, hoz, -, -⟩ := hs.le_of_isLawful hel
  have hag (d : Fin S.card) : min (g d) (gridPoint 2 b) = min (e d) (gridPoint 2 b) :=
    hs.min_twistedLabelling (hgb o' (.inr (.inr rfl))) d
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
  -- the code keeps the order of the keys: `⊤` at the context cells, `ω * b + 2` at `o'`
  have hgs : g s = ⊤ := by
    have hnd := hs.not_donor hsc
    change twistedLabelling o' r' e b s = ⊤
    rw [twistedLabelling_of_ne (fun h ↦ hnd (.inl h)) (fun h ↦ hnd (.inr h))]
    refine collapse_of_le ?_
    rcases hsc with rfl | rfl | rfl | rfl
    exacts [(hgb o (.inl rfl)).trans hoy, (hgb o (.inl rfl)).trans hoz, hgb _ (.inl rfl),
      hgb _ (.inr (.inl rfl))]
  have hgd : g o' = gridPoint 2 b := twistedLabelling_o'
  rw [hj]
  refine lt_of_not_ge fun hle' ↦ ?_
  have h1 := monotone_visibilityReplace (k := 2) le_rfl hle'
  rw [visibilityReplace_orbitCode_le_iff (hgd ▸ WithBot.coe_ne_bot) (hgs ▸ top_ne_bot), hgs,
    hgd, visibilityReplace_top, isSelfVisible_gridPoint 2 b, top_le_iff] at h1
  exact ne_top_of_mem_codeGrid (grid_subset_codeGrid 2 b (gridPoint_mem_grid le_rfl)) h1

/-- `Scheme.IsMixedSite.exists_top_lt_of_serves_twisted` for a layer whose rows are equal to sheet
rows, read through `rowAt`. -/
theorem exists_top_lt_twisted_of_eq {M : ℕ} {ε : Fin M → Fin S.card → Label.{u}}
    {σ : Fin M → Bool} {κ : (Fin S.card → Label.{u}) → Label.{u}}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M) (hserve : S.ServesAgreements 2 ε σ κ)
    {rr : Fin M → Fin (S.card + M) → Label.{u}} (hrr : rr = S.sheetRow 2 ε σ κ)
    {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.appendFullCells 2 M rr hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o') → q (Fin.castAdd M c) = ⊤) :
    ∃ j, q (Fin.natAdd S.card j) = ⊤ ∧ ∀ s, (s = y ∨ s = z ∨ s = o ∨ s = r) →
      (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M o') <
        (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M s) := by
  subst hrr
  obtain ⟨j, hj, hlt⟩ := hs.exists_top_lt_of_serves_twisted hε j₀ hserve hq htop
  refine ⟨j, hj, fun s hsc ↦ ?_⟩
  rw [hs.rowAt_natAdd_castAdd, hs.rowAt_natAdd_castAdd]
  exact hlt s hsc

/-- **No context cell is read as low as `o'` at the tops**, under `⊤` at `o`, `r`, `o'` only. -/
theorem not_exists_reading_twisted {M : ℕ} {ε : Fin M → Fin S.card → Label.{u}}
    {σ : Fin M → Bool} {κ : (Fin S.card → Label.{u}) → Label.{u}}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
    (hε : ∀ i, ε i ∈ S.catalogue 2) (j₀ : Fin M) (hserve : S.ServesAgreements 2 ε σ κ)
    {rr : Fin M → Fin (S.card + M) → Label.{u}} (hrr : rr = S.sheetRow 2 ε σ κ)
    {q : Fin (S.card + M) → Label.{u}}
    (hq : (S.appendFullCells 2 M rr hS).rows.IsLawful q)
    (htop : ∀ c, (c = o ∨ c = r ∨ c = o') → q (Fin.castAdd M c) = ⊤) :
    ¬ ∃ s, (s = y ∨ s = z ∨ s = o ∨ s = r) ∧ ∀ j, q (Fin.natAdd S.card j) = ⊤ →
      (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M s) ≤
        (S.appendFullCells 2 M rr hS).rowAt (Fin.natAdd S.card j) (Fin.castAdd M o') := by
  subst hrr
  rintro ⟨s, hsc, hread⟩
  obtain ⟨j, hj, hlt⟩ := hs.exists_top_lt_of_serves_twisted hε j₀ hserve hq htop
  have h := hread j hj
  rw [hs.rowAt_natAdd_castAdd, hs.rowAt_natAdd_castAdd] at h
  exact (hlt s hsc).not_ge h

end IsMixedSite

end Scheme

namespace MixedSeed

open SeparationObstruction

variable {α : Ordinal.{u}}

section Completion

variable {M₁ : ℕ} {rr : Fin M₁ → Fin ((I α).amalgam.card + M₁) → Label.{u}}

/-- **No canonical field layer over the seed reads `o'` at its tops, with no condition at `r'`**:
over any layer of cells of full scope and grade `1` over the amalgam of the input with itself, in
the canonical field layer at grade `2`, under `⊤` at `o`, `r`, `o'`. -/
theorem not_exists_reading_fieldLayer_twisted
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
        ((I α).not_univ_le 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
      hS).rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ¬ ∃ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ s)) ≤
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ (rc α 3))) := by
  rintro ⟨s, hsc, hread⟩
  have htop' (c : Fin ((I α).amalgam.card + M₁))
      (hc : c = Fin.castAdd M₁ (lc α 3) ∨ c = Fin.castAdd M₁ (lc α 4) ∨
        c = Fin.castAdd M₁ (rc α 3)) : q (Fin.castAdd _ c) = ⊤ := by
    rcases hc with rfl | rfl | rfl
    exacts [htop _ (.inl rfl), htop _ (.inr (.inl rfl)), htop _ (.inr (.inr rfl))]
  have hs' : Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 0) ∨ Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 2)
      ∨ Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 3) ∨
      Fin.castAdd M₁ s = Fin.castAdd M₁ (lc α 4) := by
    rcases hsc with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  exact (isMixedSite_appendFullCells (α := α) (M₁ := M₁) (rr := rr)).not_exists_reading_twisted
    (fun i ↦ Scheme.catalogueEntry_mem i)
    (Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_of_le (fun _ _ ↦ le_top) fun a ha ↦ Scheme.exists_catalogueEntry_eq ha)
    (Scheme.fieldRow_eq_sheetRow fun _ ↦ ⊤) hq htop' ⟨_, hs', hread⟩

/-- **The twisted entry at the tops of a canonical field layer over the seed**, positively: under
`⊤` at `o`, `r`, `o'`, some cell of full scope and grade `2` labelled `⊤` reads `o'` strictly
below each of `y`, `z`, `o`, `r`. -/
theorem exists_top_lt_fieldLayer_twisted
    {hS : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤
      ((I α).amalgam.toScheme.appendFullCells 1 M₁ rr
        ((I α).not_univ_le 1)).toCellScheme.gradedIndex d}
    {q : Fin _ → Label.{u}}
    (hq : (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
      hS).rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3) →
      q (Fin.castAdd _ (Fin.castAdd M₁ c)) = ⊤) :
    ∃ j, q (Fin.natAdd _ j) = ⊤ ∧ ∀ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) →
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ (rc α 3))) <
      (((I α).amalgam.toScheme.appendFullCells 1 M₁ rr ((I α).not_univ_le 1)).fieldLayer 2
        hS).rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd M₁ s)) := by
  have hs := isMixedSite_appendFullCells (α := α) (M₁ := M₁) (rr := rr)
  have htop' (c : Fin ((I α).amalgam.card + M₁))
      (hc : c = Fin.castAdd M₁ (lc α 3) ∨ c = Fin.castAdd M₁ (lc α 4) ∨
        c = Fin.castAdd M₁ (rc α 3)) : q (Fin.castAdd _ c) = ⊤ := by
    rcases hc with rfl | rfl | rfl
    exacts [htop _ (.inl rfl), htop _ (.inr (.inl rfl)), htop _ (.inr (.inr rfl))]
  obtain ⟨j, hj, hlt⟩ := hs.exists_top_lt_twisted_of_eq
    (fun i ↦ Scheme.catalogueEntry_mem i)
    (Scheme.exists_catalogueEntry_eq (Scheme.orbitCode_splice_bot_mem_catalogue
      (p := fun _ ↦ ⊥) (CellScheme.Rows.isLawfulBelow_const_bot _))).choose
    (Scheme.servesAgreements_of_le (fun _ _ ↦ le_top) fun a ha ↦ Scheme.exists_catalogueEntry_eq ha)
    (Scheme.fieldRow_eq_sheetRow fun _ ↦ ⊤) hq htop'
  refine ⟨j, hj, fun s hsc ↦ hlt _ ?_⟩
  rcases hsc with rfl | rfl | rfl | rfl
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]

end Completion

/-- **The canonical completion at the arity one over the amalgam of two copies of the input does not
read `o'` at its tops, with no condition at `r'`**: every lawful labelling of `Seed.fieldLayerOne`
`⊤` at `o`, `r`, `o'` labels `⊤` a cell of full scope and grade `2` reading `o'` strictly below each
of `y`, `z`, `o`, `r`.  (`MixedSeed.not_exists_reading_fieldLayerOne` asks `⊤` at `r'` too.) -/
theorem not_exists_reading_fieldLayerOne_twisted {q : Fin (I α).fieldLayerOne.card → Label.{u}}
    (hq : (I α).fieldLayerOne.rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3) →
      q (Fin.castAdd _ (Fin.castAdd _ c)) = ⊤) :
    ¬ ∃ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) ∧ ∀ j, q (Fin.natAdd _ j) = ⊤ →
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ s)) ≤
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) :=
  not_exists_reading_fieldLayer_twisted (M₁ := ((I α).amalgam.toScheme.catalogue 1).card)
    (rr := fun i ↦ (I α).amalgam.toScheme.fieldRow 1 ((I α).amalgam.toScheme.catalogueEntry 1 i))
    (hS := (I α).not_univ_two_le_lowerFieldLayer) hq htop

/-- **The twisted entry at the tops of the canonical completion at the arity one**, positively. -/
theorem exists_top_lt_fieldLayerOne_twisted {q : Fin (I α).fieldLayerOne.card → Label.{u}}
    (hq : (I α).fieldLayerOne.rows.IsLawful q)
    (htop : ∀ c, (c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3) →
      q (Fin.castAdd _ (Fin.castAdd _ c)) = ⊤) :
    ∃ j, q (Fin.natAdd _ j) = ⊤ ∧ ∀ s, (s = lc α 0 ∨ s = lc α 2 ∨ s = lc α 3 ∨ s = lc α 4) →
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) <
      (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ s)) :=
  exists_top_lt_fieldLayer_twisted (M₁ := ((I α).amalgam.toScheme.catalogue 1).card)
    (rr := fun i ↦ (I α).amalgam.toScheme.fieldRow 1 ((I α).amalgam.toScheme.catalogueEntry 1 i))
    (hS := (I α).not_univ_two_le_lowerFieldLayer) hq htop

end MixedSeed

namespace TwistedDonor

open SeparationObstruction MixedSeed

variable {α : Ordinal.{u}} {v : Label.{u}} (hv : IsSelfVisible 2 v) (hvα : AtStage α v)

/-- The twisted donor with `o` at `⊤`: the input labelled `(⊤, ⊥, ⊤, ⊤, v)`. -/
noncomputable abbrev Utop : StageType.{u} α 2 :=
  U α (isSelfVisible_top 2) hv le_top (Or.inr rfl) hvα

/-- **The seed of the input with the twisted donor.** -/
noncomputable abbrev seedU : Seed.{u} α 1 :=
  Seed.ofCoatoms (isLegal_T α) (isLegal_U (isSelfVisible_top 2) hv le_top (Or.inr rfl) hvα)
    (restrictFace_T α) (restrictFace_U_face (isSelfVisible_top 2) hv le_top (Or.inr rfl) hvα)

/-- Amalgams of equal coatom schemes are equal. -/
theorem amalgam_congr {m : ℕ} {Sa Sb Sb' : Scheme.{u} (m + 1)} (e : Sb = Sb')
    (h : Sa.comap (Coatom.face m) = Sb.comap (Coatom.face m))
    (h' : Sa.comap (Coatom.face m) = Sb'.comap (Coatom.face m)) :
    Coatom.amalgam h = Coatom.amalgam h' := by
  subst e; rfl

/-- **The amalgam of the input with the twisted donor has the scheme of the amalgam of the input
with itself**: the amalgamated scheme depends only on the schemes of the coatom types. -/
theorem amalgam_seedU : (seedU hv hvα).amalgam.toScheme = (I α).amalgam.toScheme :=
  amalgam_congr (Sa := (T α).toScheme)
    (Sb := (U α (isSelfVisible_top 2) hv le_top (Or.inr rfl) hvα).toScheme)
    (Sb' := (T α).toScheme) rfl _ _

/-- Two field layers over equal schemes are equal. -/
theorem fieldLayer_fieldLayer_congr {A B : Scheme.{u} 3} (e : A = B)
    (h₁ : ∀ d, ¬ ((univ : Finset (Fin 3)), 1) ≤ A.toCellScheme.gradedIndex d)
    (h₁' : ∀ d, ¬ ((univ : Finset (Fin 3)), 1) ≤ B.toCellScheme.gradedIndex d)
    (h₂ : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤ (A.fieldLayer 1 h₁).toCellScheme.gradedIndex d)
    (h₂' : ∀ d, ¬ ((univ : Finset (Fin 3)), 2) ≤ (B.fieldLayer 1 h₁').toCellScheme.gradedIndex d) :
    (A.fieldLayer 1 h₁).fieldLayer 2 h₂ = (B.fieldLayer 1 h₁').fieldLayer 2 h₂' := by
  subst e; rfl

/-- The canonical completions at the arity one of equal amalgams are equal. -/
theorem fieldLayerOne_congr {I₁ I₂ : Seed.{u} α 1}
    (e : I₁.amalgam.toScheme = I₂.amalgam.toScheme) : I₁.fieldLayerOne = I₂.fieldLayerOne :=
  fieldLayer_fieldLayer_congr e _ _ _ _

/-- Lawfulness along an equality of schemes. -/
theorem isLawful_cast {n : ℕ} {X Y : Scheme.{u} n} (e : X = Y) {p : Fin X.card → Label.{u}}
    (hp : X.rows.IsLawful p) :
    Y.rows.IsLawful fun i ↦ p (Fin.cast (congrArg Scheme.card e).symm i) := by
  subst e; exact hp

/-- Cells of a face along an equality of schemes. -/
theorem val_faceCell_cast {n m : ℕ} {X Y : Scheme.{u} n} (e : X = Y) {f : Fin m ↪ Fin n}
    {Tm : Scheme.{u} m} (hX : X.comap f = Tm) (hY : Y.comap f = Tm) (i : Fin Tm.card) :
    (X.faceCell f hX i : ℕ) = Y.faceCell f hY i := by
  subst e; rfl

/-- **The scheme of the completion at the arity one of the twisted seed** is that of the input with
itself. -/
theorem fieldLayerOne_seedU : (seedU hv hvα).fieldLayerOne = (I α).fieldLayerOne :=
  fieldLayerOne_congr (amalgam_seedU hv hvα)

/-- **The glued labelling of the input and the twisted donor is lawful** on the amalgam of the
input with itself. -/
theorem isLawful_gluedU : (I α).amalgam.toScheme.rows.IsLawful fun c ↦
    (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c) :=
  isLawful_cast (amalgam_seedU hv hvα) (seedU hv hvα).amalgam.isLawful

theorem cast_lc (w : Fin 5) :
    Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (lc α w) =
      StageType.faceCell (seedU hv hvα).restrictFace_left (cellT α w) :=
  Fin.ext (val_faceCell_cast (amalgam_seedU hv hvα).symm
    (StageType.comap_toScheme_of_restrictFace (I α).restrictFace_left) _ _)

theorem cast_rc (w : Fin 5) :
    Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (rc α w) =
      StageType.faceCell (seedU hv hvα).restrictFace_right (cellT α w) :=
  Fin.ext (val_faceCell_cast (amalgam_seedU hv hvα).symm
    (StageType.comap_toScheme_of_restrictFace ((I α).restrictFace_right_left (hLR α))) _ _)

/-- **The glued labelling is `⊤` at `o`, `r`, `o'` and `v` at `r'`.** -/
theorem gluedU_values :
    (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm
      (lc α 3)) = ⊤ ∧
    (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm
      (lc α 4)) = ⊤ ∧
    (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm
      (rc α 3)) = ⊤ ∧
    (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm
      (rc α 4)) = v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cast_lc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_left (cellT α 3)
  · rw [cast_lc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_left (cellT α 4)
  · rw [cast_rc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_right (cellT α 3)
  · rw [cast_rc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_right (cellT α 4)

/-- **The glued labelling extends to the canonical completion at the arity one** (every lawful
labelling of the amalgam does, `Seed.exists_isLawful_fieldLayerOne`). -/
theorem exists_extension_gluedU : ∃ q : Fin (I α).fieldLayerOne.card → Label.{u},
    (I α).fieldLayerOne.rows.IsLawful q ∧ ∀ c, q (Fin.castAdd _ (Fin.castAdd _ c)) =
      (seedU hv hvα).amalgam.label (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c)
    := (I α).exists_isLawful_fieldLayerOne (isLawful_gluedU hv hvα)

/-- **The full-catalogue completion at the arity one of the twisted seed does not read `o'` at its
tops.**  The seed is the input `SeparationObstruction.T α` with the donor `TwistedDonor.Utop`,
labelled `(⊤, ⊥, ⊤, ⊤, v)`, for every `v` (in particular `v ≠ ⊤`, the donor other than the
context); its completion at the arity one has the scheme `(I α).fieldLayerOne`
(`TwistedDonor.fieldLayerOne_seedU`).  In every lawful labelling of it extending the glued
labelling (`TwistedDonor.exists_extension_gluedU`; the completion's own labelling is one), some cell
of full scope and grade `2` labelled `⊤` reads `o'` strictly below each of `y`, `z`, `o`, `r`, so no
cell of the context labelled `⊤` is read at most as `o'` by every such cell.  The copy of `r` in the
donor is `v`, not `⊤`: the obstruction does not use it. -/
theorem not_exists_reading_of_extends {q : Fin (I α).fieldLayerOne.card → Label.{u}}
    (hq : (I α).fieldLayerOne.rows.IsLawful q)
    (hqe : ∀ c, q (Fin.castAdd _ (Fin.castAdd _ c)) =
      (seedU hv hvα).amalgam.label
        (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c)) :
    ¬ ∃ c, (c = lc α 0 ∨ c = lc α 2 ∨ c = lc α 3 ∨ c = lc α 4) ∧
      ∀ j, q (Fin.natAdd _ j) = ⊤ →
        (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ c)) ≤
        (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) := by
  obtain ⟨h3, h4, h3', -⟩ := gluedU_values hv hvα
  refine not_exists_reading_fieldLayerOne_twisted hq fun c hc ↦ ?_
  rw [hqe]
  rcases hc with rfl | rfl | rfl
  exacts [h3, h4, h3']

/-! ### The LOW admission at the twisted seed -/

variable (α) in
/-- **The LOW admission at the seed**, on states of the cells of the amalgam with a cutoff `b`.  The
designated donor cells are the copies `z'`, `e'`, `o'`, `r'` of the donor off the root; its tops
(in the donor `TwistedDonor.Utop`) are `z'`, `o'`, the others `e'` (dead) and `r'` (labelled `v`).
The frontier is `min (st o) (R₂ (st r))`, with `R₂ = visibilityReplace 2 2`, from the owner `o`
and the lost top `r` of the context.  Admission: if the state is below `b` at the non-top donor
cells, then every designated top is at least `max b frontier`. -/
def LowAdmitted (st : Fin (I α).amalgam.card → Label.{u}) (b : Label.{u}) : Prop :=
  max (st (rc α 1)) (st (rc α 4)) < b → ∀ x, (x = rc α 2 ∨ x = rc α 3) →
    max b (min (st (lc α 3)) (visibilityReplace 2 2 (st (lc α 4)))) ≤ st x

/-- **(i) A state reading `o'` strictly below the owner and the lost top is not admitted** at any
cutoff above its values at the non-top donor cells: `R₂` does not lower, so the frontier exceeds
`o'`.  The entries forced at the tops of the full-catalogue completion
(`Scheme.IsMixedSite.exists_top_lt_of_serves_twisted`) are such states. -/
theorem not_lowAdmitted_of_lt {st : Fin (I α).amalgam.card → Label.{u}} {b : Label.{u}}
    (hb : max (st (rc α 1)) (st (rc α 4)) < b) (ho : st (rc α 3) < st (lc α 3))
    (hr : st (rc α 3) < st (lc α 4)) : ¬ LowAdmitted α st b := fun hadm ↦ by
  have h := (le_max_right _ _).trans (hadm hb (rc α 3) (.inr rfl))
  have hR : st (lc α 4) ≤ visibilityReplace 2 2 (st (lc α 4)) :=
    le_visibilityReplace (k := 2) (i := 2) (by omega) _
  exact (lt_min ho (hr.trans_le hR)).not_ge h

/-- **The glued state is admitted** at every cutoff: its designated tops `z'`, `o'` are `⊤`. -/
theorem lowAdmitted_glued (b : Label.{u}) : LowAdmitted α (fun c ↦ (seedU hv hvα).amalgam.label
    (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c)) b := by
  intro _ x hx
  have h2 : (seedU hv hvα).amalgam.label
      (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (rc α 2)) = ⊤ := by
    rw [cast_rc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_right (cellT α 2)
  rcases hx with rfl | rfl
  · beta_reduce; rw [h2]; exact le_top
  · beta_reduce; rw [(gluedU_values hv hvα).2.2.1]; exact le_top

/-- **(i) The offending rows of the full-catalogue completion are not admitted**: in every lawful
labelling of the completion at the arity one extending the glued labelling (the completion's own
labelling among them), some cell of full scope and grade `2` labelled `⊤` has a row (on the old
cells) reading `o'` strictly below `o` and `r`; that row is not LOW-admitted at any cutoff above its
values at the non-top donor cells `e'`, `r'`. -/
theorem exists_not_lowAdmitted_row {q : Fin (I α).fieldLayerOne.card → Label.{u}}
    (hq : (I α).fieldLayerOne.rows.IsLawful q)
    (hqe : ∀ c, q (Fin.castAdd _ (Fin.castAdd _ c)) =
      (seedU hv hvα).amalgam.label
        (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c)) :
    ∃ j, q (Fin.natAdd _ j) = ⊤ ∧ ∀ b,
      max ((I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 1))))
        ((I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ (rc α 4)))) < b →
      ¬ LowAdmitted α
        (fun c ↦ (I α).fieldLayerOne.rowAt (Fin.natAdd _ j) (Fin.castAdd _ (Fin.castAdd _ c))) b
    := by
  obtain ⟨h3, h4, h3', -⟩ := gluedU_values hv hvα
  obtain ⟨j, hj, hlt⟩ := exists_top_lt_fieldLayerOne_twisted hq fun c hc ↦ by
    rw [hqe]
    rcases hc with rfl | rfl | rfl
    exacts [h3, h4, h3']
  exact ⟨j, hj, fun b hb ↦ not_lowAdmitted_of_lt hb (hlt _ (.inr (.inr (.inl rfl))))
    (hlt _ (.inr (.inr (.inr rfl))))⟩

/-- **(ii) The determination from the LOW admission**, for every completion below the full grade
`F` of the seed of the input with itself (in particular the completion at the arity one, whose
scheme is also that of the twisted seed).  In a lawful labelling `q` of `F` with the owner `o`
and the lost top `r` at `⊤`, if at a cutoff `b` above `q` at the non-top donor cells the state of
every cell of full scope and grade `2` labelled `⊤` is admitted, then `o'` is `⊤`: availability
from `o` gives such a cell, its state is `q` on the old cells, and the frontier is `⊤`. -/
theorem eq_top_of_forall_lowAdmitted (F : CompletionBelowFullGrade (I α))
    {q : Fin F.scheme.card → Label.{u}} (hq : F.scheme.rows.IsLawful q)
    (ho : q (F.embed (lc α 3)) = ⊤) (hr : q (F.embed (lc α 4)) = ⊤) {b : Label.{u}}
    (hb : max (q (F.embed (rc α 1))) (q (F.embed (rc α 4))) < b)
    (hadm : ∀ u, F.scheme.toCellScheme.gradedIndex u = ((univ : Finset (Fin 3)), 2) →
      q u = ⊤ → LowAdmitted α (fun c ↦ min (q (F.embed c)) (q u)) b) :
    q (F.embed (rc α 3)) = ⊤ := by
  have hwf := F.isLegalBelowFullGrade.isWellFormed
  obtain ⟨t, ht⟩ := F.isLegalBelowFullGrade.exists_gradedIndex_eq ((univ : Finset (Fin 3)), 2)
    ⟨hwf.univ_mem_faces, by omega, by simp⟩ (by omega)
  have hg : F.scheme.toCellScheme.gradedIndex (F.embed (lc α 3)) =
      ((cells.scope 3).map (Coatom.left 1), cells.grade 3) :=
    (F.gradedIndex_embed _).trans (gradedIndex_lc 3)
  obtain ⟨u, hu, hle⟩ := hq.availability (F.embed (lc α 3)) t
    (by rw [show F.scheme.toCellScheme.scope t = univ from congrArg Prod.fst ht]
        exact subset_univ _)
    (by rw [show F.scheme.toCellScheme.grade t = 2 from congrArg Prod.snd ht,
          show F.scheme.toCellScheme.grade _ = _ from congrArg Prod.snd hg]
        rfl)
  rw [ho, top_le_iff] at hle
  have h := hadm u (hu.trans ht) hle
  simp only [hle, min_top_right] at h
  have h' := h hb (rc α 3) (.inr rfl)
  beta_reduce at h'
  rw [ho, hr, visibilityReplace_top, min_self, max_top_right, top_le_iff] at h'
  exact h'

include hv hvα in
/-- **The full-catalogue completion carries a lawful labelling with the context at `⊤` and `o'`
below `⊤`**: the twisted labelling of the glued labelling at a block `b₀` (`⊤` on the context,
`ω * b₀ + 2` at `o'`, `min v (ω * b₀ + 2)` at `r'`, `⊥` at `e'`), extended through the completion
at the arity one (`Seed.completionBelowFullGradeOne` of the seed of the input with itself, whose
scheme is that of the twisted seed, `TwistedDonor.fieldLayerOne_seedU`). -/
theorem exists_twisted_extension (b₀ : ℕ) :
    ∃ q : Fin (I α).completionBelowFullGradeOne.scheme.card → Label.{u},
      (I α).completionBelowFullGradeOne.scheme.rows.IsLawful q ∧
      q ((I α).completionBelowFullGradeOne.embed (lc α 3)) = ⊤ ∧
      q ((I α).completionBelowFullGradeOne.embed (lc α 4)) = ⊤ ∧
      q ((I α).completionBelowFullGradeOne.embed (rc α 3)) = gridPoint 2 b₀ ∧
      q ((I α).completionBelowFullGradeOne.embed (rc α 4)) = min v (gridPoint 2 b₀) ∧
      q ((I α).completionBelowFullGradeOne.embed (rc α 1)) = ⊥ := by
  have hs := isMixedSite (α := α)
  obtain ⟨h3, h4, h3', h4'⟩ := gluedU_values hv hvα
  have he1 : (seedU hv hvα).amalgam.label
      (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (rc α 1)) = ⊥ := by
    rw [cast_rc]; exact StageType.label_faceCell (seedU hv hvα).restrictFace_right (cellT α 1)
  have hgb (c : Fin (I α).amalgam.card) (hc : c = lc α 3 ∨ c = lc α 4 ∨ c = rc α 3) :
      gridPoint 2 b₀ ≤ (seedU hv hvα).amalgam.label
        (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm c) := by
    rcases hc with rfl | rfl | rfl
    · rw [h3]; exact le_top
    · rw [h4]; exact le_top
    · rw [h3']; exact le_top
  have hg := hs.isLawful_twistedLabelling (isLawful_gluedU hv hvα) hgb
  obtain ⟨q, hq, hqe⟩ := (I α).exists_isLawful_fieldLayerOne hg
  have h13 : rc α 1 ≠ rc α 3 := fun h ↦ absurd (rc_injective α h) (by decide)
  have h14 : rc α 1 ≠ rc α 4 := fun h ↦ absurd (rc_injective α h) (by decide)
  refine ⟨q, hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show q ((I α).completionBelowFullGradeOne.embed (lc α 3)) = _ from hqe _]
    have hnd := hs.not_donor (.inr (.inr (.inl rfl)))
    rw [Scheme.twistedLabelling_of_ne (fun h ↦ hnd (.inl h)) (fun h ↦ hnd (.inr h)), h3]
    exact Scheme.collapse_of_le le_top
  · rw [show q ((I α).completionBelowFullGradeOne.embed (lc α 4)) = _ from hqe _]
    have hnd := hs.not_donor (.inr (.inr (.inr rfl)))
    rw [Scheme.twistedLabelling_of_ne (fun h ↦ hnd (.inl h)) (fun h ↦ hnd (.inr h)), h4]
    exact Scheme.collapse_of_le le_top
  · rw [show q ((I α).completionBelowFullGradeOne.embed (rc α 3)) = _ from hqe _]
    exact Scheme.twistedLabelling_o'
  · rw [show q ((I α).completionBelowFullGradeOne.embed (rc α 4)) = _ from hqe _,
      Scheme.twistedLabelling_r' (by rw [h3']; exact le_top), h4']
  · rw [show q ((I α).completionBelowFullGradeOne.embed (rc α 1)) = _ from hqe _,
      Scheme.twistedLabelling_of_ne h13 h14, he1]
    exact Scheme.collapse_bot _

include hv hvα in
/-- **The full-catalogue completion fails the LOW admission at the reading grade**: in the lawful
labelling `TwistedDonor.exists_twisted_extension` (the context at `⊤`, `o'` below `⊤`), at every
cutoff above its value at `r'`, some cell of full scope and grade `2` labelled `⊤` has a state that
is not admitted (`TwistedDonor.eq_top_of_forall_lowAdmitted`). -/
theorem not_forall_lowAdmitted (b₀ : ℕ) :
    ∃ q : Fin (I α).completionBelowFullGradeOne.scheme.card → Label.{u},
      (I α).completionBelowFullGradeOne.scheme.rows.IsLawful q ∧
      ∀ b, min v (gridPoint 2 b₀) < b → ∃ u,
        (I α).completionBelowFullGradeOne.scheme.toCellScheme.gradedIndex u =
          ((univ : Finset (Fin 3)), 2) ∧ q u = ⊤ ∧
        ¬ LowAdmitted α
          (fun c ↦ min (q ((I α).completionBelowFullGradeOne.embed c)) (q u)) b := by
  obtain ⟨q, hq, h3, h4, h3', h4', h1⟩ := exists_twisted_extension hv hvα b₀
  refine ⟨q, hq, fun b hb ↦ ?_⟩
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have := eq_top_of_forall_lowAdmitted _ hq h3 h4
    (by rw [h1, h4', max_eq_right bot_le]; exact hb) hall
  rw [h3'] at this
  exact ne_top_of_mem_codeGrid (grid_subset_codeGrid 2 b₀ (gridPoint_mem_grid le_rfl)) this

end TwistedDonor

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapAdmittedSeed
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapAdmittedEngine
-- import VaughtConjecture.Continuation.SourceGapLowProvision
-- import VaughtConjecture.Continuation.SourceGapTwistedEntry
-- import VaughtConjecture.Extension.AdmittedFieldLayerCells

/-!
# The LOW-admitted completion at the twisted seed

Roadmap, Layer 3 ((R2) of the table of 3.4; 3.1, (R6), the completion below the full grade with a
restricted catalogue at the reading grades).  The go/no-go test of bountifulness (B3) at the seed
of the input `SeparationObstruction.T α` with the twisted donor `TwistedDonor.Utop` (labels
`(⊤, ⊥, ⊤, ⊤, v)`), the smallest donor other than the context whose new top `o'` is not forced by a
root top.  The amalgam of that seed has the scheme of the amalgam of the input with itself
(`TwistedDonor.amalgam_seedU`), so the completion is built over the doubled lower layer of the input
with itself (`MixedSeed.lowerT`: the copies of `z` at the grade `1`), with the field layer at the
grade `2` restricted to the entries satisfying the LOW admission (`MixedSeed.AdmU`: the partner the
owner `o`; the designated tops `z'`, `o'`; the designated cells below the top `e'`, `r'`).

* **Gluing** (`MixedSeed.exists_glue_lowerT`): two lawful labellings of the input with one root
  value glue to a lawful labelling of the lower layer.
* **The lift provisions on the lower layer** (`MixedSeed.botProvision_left`,
  `MixedSeed.botProvision_right`, `MixedSeed.capProvision_left`, `MixedSeed.capProvision_right`):
  the provisions of `VaughtConjecture.Continuation.SourceGapLowProvision` on the two copies, glued,
  with the admission passing to the orbit code (`MixedSeed.admU_code`, through
  `MixedSeed.lowVia_comp`).
* **Bountifulness and legality** (`MixedSeed.cappedLift_admittedT_left`,
  `MixedSeed.cappedLift_admittedT_right`, `MixedSeed.isBountiful_admittedT`,
  `MixedSeed.isLegalBelowFullGrade_admittedT`): through the lift into an admitted field layer and
  the assembly over the doubled lower layer of
  `VaughtConjecture.Continuation.SourceGapAdmittedEngine`.  **The LOW-admitted completion at the
  twisted seed is legal below the full grade.**
* **The labels of the twisted seed** (`MixedSeed.exists_isLawful_admittedT`): the input on the
  context copy and the twisted donor on the donor copy extend to a labelling of the LOW-admitted
  completion lawful below `(univ, 2)`.
* **Determination of `o'`** (`MixedSeed.eq_top_of_admittedT`): in every labelling of the
  LOW-admitted completion lawful below `(univ, 2)` with `o` at `⊤` and `r'` below `⊤`, `o'` is `⊤`;
  by recognition at a reader (`Scheme.exists_admitted_image`).  The full-catalogue completion fails
  this (`TwistedDonor.not_forall_lowAdmitted`).

**For an admission.**  The construction and its legality use of the admission only that it holds
at `⊥` and at the labels of the input on both faces, passes to images under monotone maps, and has
the lift provisions from both coatoms at every cap (`MixedSeed.IsLowAdmission`); the completion
`MixedSeed.admittedBy α Adm` is legal below the full grade for every admission
(`MixedSeed.isLegalBelowFullGrade_admittedBy`), and `MixedSeed.admittedT α` is the case of the
owner-as-partner clause (`MixedSeed.isLowAdmission_lowVia`).  **The self seed**: the clause
`SeparationObstruction.LowViaSelf` (the designated tops `z'`, `o'`, `r'`; the designated cell below
the top `e'`) is an admission (`MixedSeed.isLowAdmission_lowViaSelf`), and in its completion `o` at
`⊤` puts `z'`, `o'`, `r'` at `⊤` (`MixedSeed.eq_top_of_admittedSelf`).

Not here: the apex and the truncation to the stage (the stage type with the faces `T` and the
twisted donor), and the passage from the scheme of the input with itself to that of the twisted
seed for `CompletionBelowFullGrade` (the schemes are equal, `TwistedDonor.amalgam_seedU`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Scheme

open Finset Label CellScheme

/-- **Recognition at a reader**: in a labelling `q` lawful below `(univ, k)` of an admitted field
layer at the grade `k`, over a scheme whose cells have grade at most `k`, if an old cell of grade
`k` is at `⊤`, then `q` on the old cells is the image of an admitted catalogue entry under a
monotone map fixing `⊥` (availability gives a new cell at `⊤`, whose row reads an admitted entry;
locality there, at `⊤`, has its suppressor `⊤` up to the grade `k`). -/
theorem exists_admitted_image {n k : ℕ} {S : Scheme.{u} n} {A : (Fin S.card → Label.{u}) → Prop}
    {hS : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}
    (hA0 : A fun _ ↦ ⊥) (hgr : ∀ d, S.toCellScheme.grade d ≤ k)
    {q : Fin (S.admittedFieldLayer k A hS).card → Label.{u}}
    (hq : (S.admittedFieldLayer k A hS).rows.IsLawfulBelow ((univ : Finset (Fin n)), k)
      (fun x ↦ q x))
    {x₀ : Fin S.card} (hx₀ : S.toCellScheme.grade x₀ = k) (hqx : q (Fin.castAdd _ x₀) = ⊤) :
    ∃ a, S.rows.IsLawful a ∧ A a ∧ ∃ σ : Label.{u} → Label.{u}, Monotone σ ∧ σ ⊥ = ⊥ ∧
      (∀ x, σ (visibilityReplace k k x) = visibilityReplace k k (σ x)) ∧
      ∀ e, q (Fin.castAdd _ e) = σ (a e) := by
  obtain ⟨-, hloc, havail⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  obtain ⟨t, ht⟩ := exists_gradedIndex_eq_admittedFieldLayer (hS := hS) hA0
  obtain ⟨u, hu, hle⟩ := havail (Fin.castAdd _ x₀) t ((mem_below _).mpr ht.le)
    (by rw [show (S.admittedFieldLayer k A hS).toCellScheme.scope t = univ from
          congrArg Prod.fst ht]
        exact subset_univ _)
    (by rw [show (S.admittedFieldLayer k A hS).toCellScheme.grade t = k from
          congrArg Prod.snd ht, appendFullCellsScheme_grade_castAdd, hx₀])
  rw [hqx, top_le_iff] at hle
  rw [ht] at hu
  obtain ⟨a, ha, hA, hrow⟩ := exists_admitted_row_admittedFieldLayer hu
  obtain ⟨g, σ, hw, he⟩ := hloc u ((mem_below _).mpr hu.le)
  have hgk : g k = ⊤ := by
    have h := he ⟨u, mem_below_gradedIndex _ u⟩
    simp only [hle, min_self] at h
    have h2 : (S.admittedFieldLayer k A hS).toCellScheme.grade u = k := congrArg Prod.snd hu
    rw [h2] at h
    exact top_le_iff.mp (h ▸ min_le_right _ _)
  refine ⟨a, (mem_catalogue.mp ha).1, hA, σ, hw.monotone, hw.map_bot,
    fun x ↦ hw.visibilityReplace_comm x k (by rw [hgk]; exact le_top) k le_rfl, fun e ↦ ?_⟩
  have hd : Fin.castAdd _ e ∈ (S.admittedFieldLayer k A hS).toCellScheme.below
      ((S.admittedFieldLayer k A hS).toCellScheme.gradedIndex u) := by
    refine (mem_below _).mpr ?_
    rw [hu, appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, hgr e⟩
  have h := he ⟨_, hd⟩
  change min (q (Fin.castAdd _ e)) (q u) =
    min (σ ((S.admittedFieldLayer k A hS).rows.row u ⟨_, hd⟩)) _ at h
  rw [hle, min_top_right] at h
  rw [h, hrow e hd]
  have hge : (S.admittedFieldLayer k A hS).toCellScheme.grade (Fin.castAdd _ e) ≤ k := by
    rw [appendFullCellsScheme_grade_castAdd]; exact hgr e
  have hg' : g ((S.admittedFieldLayer k A hS).toCellScheme.grade (Fin.castAdd _ e)) = ⊤ :=
    top_le_iff.mp (by rw [← hgk]; exact hw.antitone hge)
  exact min_eq_left (le_of_le_of_eq le_top hg'.symm)

end VaughtConjecture.Scheme

namespace VaughtConjecture.MixedSeed

open Finset Label CellScheme StageType SeparationObstruction

variable {α : Ordinal.{u}}

variable (α) in
/-- **The lower layer**: the doubled lower layer of the seed of the input with itself (the copies at
grade `1` of the cell `z`), over the amalgam, whose scheme is also that of the twisted seed. -/
noncomputable abbrev lowerT : Scheme.{u} 3 := (I α).doubledLower (hLR α)

/-- The context copy of a labelling of the lower layer. -/
noncomputable def privT (e : Fin (lowerT α).card → Label.{u}) (z : Fin 5) : Label.{u} :=
  e (Fin.castAdd _ (lc α z))

/-- The donor copy of a labelling of the lower layer. -/
noncomputable def donT (e : Fin (lowerT α).card → Label.{u}) (z : Fin 5) : Label.{u} :=
  e (Fin.castAdd _ (rc α z))

/-! ### Lawful labellings of the input at the grades at most `1` -/

/-- Two lawful labellings of the input with one root value agree at the cells of grade at most
`1`. -/
theorem eq_of_grade_le_one {sL sR : Fin 5 → Label.{u}} (hL : S.{u}.rows.IsLawful sL)
    (hR : S.{u}.rows.IsLawful sR) (hy : sL 0 = sR 0) {c : Fin 5} (hc : cells.grade c ≤ 1) :
    sL c = sR c := by
  obtain ⟨hLe, -, -⟩ := eq_lab_of_isLawful hL
  obtain ⟨hRe, -, -⟩ := eq_lab_of_isLawful hR
  have key : ∀ c : Fin 5, cells.grade c ≤ 1 → c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases key c hc with rfl | rfl | rfl
  · exact hy
  · rw [hLe, hRe]; rfl
  · rw [hLe, hRe]; exact hy

/-- The cell of full scope and grade `1` of the input is `z`. -/
theorem fullCell_one (i : Fin ((I α).nFull 1)) : (I α).left.toScheme.fullCell 1 i = cellT α 2 := by
  have h := Scheme.gradedIndex_fullCell (T := (I α).left.toScheme) 1 i
  generalize (I α).left.toScheme.fullCell 1 i = c at h ⊢
  have key : ∀ c : Fin 5, cells.gradedIndex c = ((univ : Finset (Fin 2)), 1) → c = 2 := by decide
  exact key c h

/-- There is a copy of `z` at grade `1`. -/
theorem exists_nFull_one : Nonempty (Fin ((I α).nFull 1)) := by
  obtain ⟨i, -⟩ := Scheme.exists_fullCell_eq (T := (I α).left.toScheme) (j := 1) (c := cellT α 2)
    (show cells.gradedIndex 2 = ((univ : Finset (Fin 2)), 1) by decide)
  exact ⟨i⟩

/-! ### Gluing on the lower layer -/

/-- **Gluing two lawful labellings of the input on the lower layer**: with one root value, they
glue to a lawful labelling of the lower layer, reading them on the context and donor copies and the
root value at the copies of `z`. -/
theorem exists_glue_lowerT {sL sR : Fin 5 → Label.{u}} (hL : S.{u}.rows.IsLawful sL)
    (hR : S.{u}.rows.IsLawful sR) (hy : sL 0 = sR 0) :
    ∃ g : Fin (lowerT α).card → Label.{u}, (lowerT α).rows.IsLawful g ∧
      privT g = sL ∧ donT g = sR ∧ ∀ i, g (Fin.natAdd _ i) = sL 0 := by
  obtain ⟨w, hw, hwL, hwR⟩ := (I α).exists_isLawful_glue (hLR α) (sL := sL) (sR := sR) hL hR (by
    change ∀ z : Fin 5, Fin.last 1 ∉ cells.scope z → sL z = sR z
    intro z hz
    have h0 : z = 0 := by revert hz; fin_cases z <;> decide
    subst h0
    exact hy)
  have hD := (I α).isDoubling_doubledLower (hLR α)
  -- the pullback of `sL` along the cell map of the lower layer
  have hQ : (lowerT α).rows.IsLawful (sL ∘ (I α).lowerCell (hLR α)) :=
    hD.isLawful_comp (w := sL) hL
  set v : Fin (lowerT α).card → Label.{u} := Fin.append w fun _ ↦ sL 0 with hv
  have hz : sL 2 = sL 0 := by
    obtain ⟨hLe, -, -⟩ := eq_lab_of_isLawful hL
    rw [hLe]; rfl
  -- at the cells of grade at most `1`, `v` is the pullback
  have hvQ (t : Fin (lowerT α).card) (ht : (lowerT α).toCellScheme.grade t ≤ 1) :
      v t = sL ((I α).lowerCell (hLR α) t) := by
    induction t using Fin.addCases with
    | right j =>
      rw [hv, Fin.append_right, Seed.lowerCell, Fin.append_right, fullCell_one]
      exact hz.symm
    | left d =>
      rw [hv, Fin.append_left, Seed.lowerCell, Fin.append_left]
      have hgd : cells.grade ((I α).doublingCell (hLR α) d) ≤ 1 := by
        have := (hD.grade_eq (Fin.castAdd _ d))
        rw [Seed.lowerCell, Fin.append_left] at this
        change cells.grade _ = _ at this
        rw [this]; exact ht
      rcases (I α).eq_faceCell_or (hLR α) d with he | he
      · rw [← he, hwL, (I α).doublingCell_faceCell_left]
      · rw [← he, hwR, (I α).doublingCell_faceCell_right]
        exact (eq_of_grade_le_one hL hR hy hgd).symm
  have hvN (i : Fin ((I α).nFull 1)) : v (Fin.natAdd _ i) = sL 0 := by
    rw [hv, Fin.append_right]
  obtain ⟨i₀⟩ := exists_nFull_one (α := α)
  refine ⟨v, Scheme.isLawful_appendFullCells (h := (I α).not_univ_le 1) ?_ (fun i ↦ ?_)
    (fun i ↦ ?_) (fun s hs ↦ ⟨i₀, ?_⟩), ?_, ?_, hvN⟩
  · convert hw using 1
    funext d
    exact Fin.append_left _ _ d
  · rw [hvN]
    exact hL.orderly 0
  · have h := hQ.locality (Fin.natAdd _ i)
    rw [Scheme.appendFullCells_row_natAdd_eq (h := (I α).not_univ_le 1)] at h
    convert h using 1
    funext t
    have ht : (lowerT α).toCellScheme.grade t.1 ≤ 1 :=
      t.2.2.trans (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)).le
    rw [hvQ t.1 ht, hvQ _ (by rw [Scheme.appendFullCellsScheme_grade_natAdd])]
    rfl
  · rw [hvN]
    rw [hvQ s hs.le]
    have hgs : cells.grade ((I α).lowerCell (hLR α) s) = 1 := (hD.grade_eq s).trans hs
    generalize (I α).lowerCell (hLR α) s = c at hgs ⊢
    obtain ⟨hLe, -, -⟩ := eq_lab_of_isLawful hL
    have key : ∀ c : Fin 5, cells.grade c = 1 → c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases key c hgs with rfl | rfl | rfl
    · exact le_rfl
    · rw [hLe]; exact bot_le
    · rw [hz]
  · funext z
    exact (Fin.append_left _ _ _).trans (hwL z)
  · funext z
    exact (Fin.append_left _ _ _).trans (hwR z)

/-! ### The coatom pairs and the cells below them -/

/-- The context coatom pair at the grade `2`. -/
abbrev pairL : Finset (Fin 3) × ℕ := (univ.erase (Fin.last 2), 2)

/-- The donor coatom pair at the grade `2`. -/
abbrev pairR : Finset (Fin 3) × ℕ := (univ.erase (Fin.castSucc (Fin.last 1)), 2)

private theorem not_univ_one_le_erase {x : Fin 3} {g : ℕ} :
    ¬ ((univ : Finset (Fin 3)), 1) ≤ (univ.erase x, g) :=
  fun h ↦ Finset.notMem_erase x univ (h.1 (mem_univ x))

/-- **The context copy of a labelling lawful below the context coatom is lawful on the input.** -/
theorem isLawful_privT {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairL (fun d ↦ f d)) : S.{u}.rows.IsLawful (privT f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := (I α).amalgam.toScheme) (k := 1)
    (M := (I α).nFull 1) (r := (I α).lowerRow (hLR α)) (h := (I α).not_univ_le 1)
    not_univ_one_le_erase).mp hf
  have hpair : (pairL : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.left 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_left]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace (I α).restrictFace_left) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, (T α).grade_le d⟩

/-- **The donor copy of a labelling lawful below the donor coatom is lawful on the input.** -/
theorem isLawful_donT {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairR (fun d ↦ f d)) : S.{u}.rows.IsLawful (donT f) := by
  have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (S := (I α).amalgam.toScheme) (k := 1)
    (M := (I α).nFull 1) (r := (I α).lowerRow (hLR α)) (h := (I α).not_univ_le 1)
    not_univ_one_le_erase).mp hf
  have hpair : (pairR : Finset (Fin 3) × ℕ) =
      Prod.map (Finset.map (Coatom.right 1)) id ((univ : Finset (Fin 2)), 2) := by
    simp only [Prod.map, id, Coatom.univ_map_right]
  have h2 := (Scheme.isLawfulBelow_faceCell_iff
    (StageType.comap_toScheme_of_restrictFace ((I α).restrictFace_right_left (hLR α))) (univ, 2)
      (fun d ↦ f (Fin.castAdd _ d))).mpr (by rw [← hpair]; exact h1)
  exact h2.isLawful fun d ↦ ⟨subset_univ _, (T α).grade_le d⟩

/-- A cell below the context coatom pair is a context copy. -/
theorem exists_left_of_mem_below {d : Fin (lowerT α).card}
    (hd : d ∈ (lowerT α).toCellScheme.below pairL) : ∃ z : Fin 5, d = Fin.castAdd _ (lc α z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hd.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ (Fin.last 2)))
  | left e =>
    have h : (I α).amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.left 1) := by
      have h' := hd.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_left]
      exact h'
    exact ⟨(I α).doublingCell (hLR α) e, congrArg _ ((I α).faceCell_left_of_subset (hLR α) h).symm⟩

/-- A cell below the donor coatom pair is a donor copy. -/
theorem exists_right_of_mem_below {d : Fin (lowerT α).card}
    (hd : d ∈ (lowerT α).toCellScheme.below pairR) : ∃ z : Fin 5, d = Fin.castAdd _ (rc α z) := by
  induction d using Fin.addCases with
  | right i =>
    exfalso
    have h := hd.1
    rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd] at h
    exact Finset.notMem_erase _ univ (h (mem_univ _))
  | left e =>
    have h : (I α).amalgam.toCellScheme.scope e ⊆ univ.map (Coatom.right 1) := by
      have h' := hd.1
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd] at h'
      rw [Coatom.univ_map_right]
      exact h'
    exact ⟨(I α).doublingCell (hLR α) e, congrArg _ ((I α).faceCell_right_of_subset (hLR α) h).symm⟩

/-- The context copies lie below the context coatom pair. -/
theorem left_mem_below (z : Fin 5) :
    Fin.castAdd _ (lc α z) ∈ (lowerT α).toCellScheme.below pairL := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd, gradedIndex_lc]
  refine ⟨?_, (T α).grade_le z⟩
  exact (map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_left (m := 1)).subset

/-- The donor copies lie below the donor coatom pair. -/
theorem right_mem_below (z : Fin 5) :
    Fin.castAdd _ (rc α z) ∈ (lowerT α).toCellScheme.below pairR := by
  rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd, gradedIndex_rc]
  refine ⟨?_, (T α).grade_le z⟩
  exact (map_subset_map.mpr (subset_univ _)).trans (Coatom.univ_map_right (m := 1)).subset

/-! ### The copies of `z`, and the lifts of the lower layer at the grade `1` -/

theorem grade_pos_lowerT (d : Fin (lowerT α).card) : 0 < (lowerT α).toCellScheme.grade d :=
  (((I α).isWellFormed_doubledLower (hLR α)).isWellFormed.gradedIndex_mem d).2.1

theorem exists_full_lowerT : ∃ a : Fin (lowerT α).card,
    (lowerT α).toCellScheme.gradedIndex a = ((univ : Finset (Fin 3)), 1) := by
  obtain ⟨i₀⟩ := exists_nFull_one (α := α)
  exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-- **A lawful labelling of the lower layer takes the root value at the copies of `z`**: the copies
of `z` and the context copy of `z` lie over one cell of the input (symmetry below `(univ, 1)`), and
`z` is `y` on the input. -/
theorem natAdd_eq_privT {a : Fin (lowerT α).card → Label.{u}} (ha : (lowerT α).rows.IsLawful a)
    (i : Fin ((I α).nFull 1)) : a (Fin.natAdd _ i) = privT a 0 := by
  have hD := (I α).isDoubling_doubledLower (hLR α)
  have hmem2 : Fin.castAdd ((I α).nFull 1) (lc α 2) ∈
      (lowerT α).toCellScheme.below ((univ : Finset (Fin 3)), 1) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd, gradedIndex_lc]
    exact ⟨subset_univ _, le_rfl⟩
  have hmemN : Fin.natAdd (I α).amalgam.card i ∈
      (lowerT α).toCellScheme.below ((univ : Finset (Fin 3)), 1) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
  have h := hD.eq_of_isLawfulBelow (ha.isLawfulBelow ((univ : Finset (Fin 3)), 1))
    (fun d hd ↦ by
      obtain ⟨c, hc⟩ := exists_full_lowerT (α := α)
      exact ⟨c, hc.trans (Prod.ext rfl (le_antisymm hd.2 (grade_pos_lowerT d)).symm)⟩)
    hmemN hmem2 (by
      rw [Seed.lowerCell, Fin.append_right, Fin.append_left, fullCell_one]
      exact ((I α).doublingCell_faceCell_left (hLR α) (cellT α 2)).symm)
  rw [h]
  obtain ⟨hpe, -, -⟩ := eq_lab_of_isLawful (isLawful_privT (ha.isLawfulBelow pairL))
  exact congrFun hpe 2

/-- **The lift of the lower layer at the grade `1` from the context coatom**, by the symmetric
fill. -/
theorem cappedLift_lowerT_left : (lowerT α).rows.CappedLift (X := (univ.erase (Fin.last 2), 1))
    (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  have hL := (I α).restrictFace_left
  have h := ((I α).isDoubling_doubledLower (hLR α)).cappedLift_coatom (f := Coatom.left 1)
    Seed.collapseLast_left (cp := fun z ↦ Fin.castAdd _ (StageType.faceCell hL z))
    (fun z ↦ by rw [Seed.lowerCell, Fin.append_left, (I α).doublingCell_faceCell_left])
    (fun z ↦ by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact Prod.ext (StageType.scope_faceCell hL z) (StageType.grade_faceCell hL z))
    (fun d hd ↦ by
      induction d using Fin.addCases with
      | right i =>
        rw [Scheme.appendFullCellsScheme_scope_natAdd] at hd
        exact absurd (subset_antisymm (subset_univ _) hd) Coatom.univ_map_left_ne
      | left e =>
        rw [Scheme.appendFullCellsScheme_scope_castAdd] at hd
        simp only
        rw [Seed.lowerCell, Fin.append_left, (I α).faceCell_left_of_subset (hLR α) hd])
    (j := 1) (fun i hi hij ↦ by
      obtain ⟨c, hc⟩ := exists_full_lowerT (α := α)
      exact ⟨c, hc.trans (by rw [le_antisymm hij hi])⟩) grade_pos_lowerT
  rw [Coatom.univ_map_left] at h
  exact h

/-- **The lift of the lower layer at the grade `1` from the donor coatom.** -/
theorem cappedLift_lowerT_right :
    (lowerT α).rows.CappedLift (X := (univ.erase (Fin.castSucc (Fin.last 1)), 1))
      (Y := ((univ : Finset (Fin 3)), 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  have hR := (I α).restrictFace_right_left (hLR α)
  have h := ((I α).isDoubling_doubledLower (hLR α)).cappedLift_coatom (f := Coatom.right 1)
    Seed.collapseLast_right (cp := fun z ↦ Fin.castAdd _ (StageType.faceCell hR z))
    (fun z ↦ by rw [Seed.lowerCell, Fin.append_left, (I α).doublingCell_faceCell_right])
    (fun z ↦ by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
      exact Prod.ext (StageType.scope_faceCell hR z) (StageType.grade_faceCell hR z))
    (fun d hd ↦ by
      induction d using Fin.addCases with
      | right i =>
        rw [Scheme.appendFullCellsScheme_scope_natAdd] at hd
        exact absurd (subset_antisymm (subset_univ _) hd) Coatom.univ_map_right_ne
      | left e =>
        rw [Scheme.appendFullCellsScheme_scope_castAdd] at hd
        simp only
        rw [Seed.lowerCell, Fin.append_left, (I α).faceCell_right_of_subset (hLR α) hd])
    (j := 1) (fun i hi hij ↦ by
      obtain ⟨c, hc⟩ := exists_full_lowerT (α := α)
      exact ⟨c, hc.trans (by rw [le_antisymm hij hi])⟩) grade_pos_lowerT
  rw [Coatom.univ_map_right] at h
  exact h

/-! ### Admissions of states on the lower layer -/

/-- **An admission of states at the seed of the input with itself**: a relation `Adm L R` between
labellings of the context face `L` and of the donor face `R`, holding at `⊥` and at the labels of
the input on both faces, passing to images under monotone maps, with **the lift provisions from
both coatoms at every cap** self-visible at `2` (`⊥` included): from an admitted state of lawful
faces sharing `y` and a lawful face agreeing with one of them capped at `h`, a lawful other face
with the same root, agreeing with the other face of the state capped at `h` and admitted with it.
The owner-as-partner clause `SeparationObstruction.LowVia` (`MixedSeed.isLowAdmission_lowVia`) and
its self-seed form `SeparationObstruction.LowViaSelf` (`MixedSeed.isLowAdmission_lowViaSelf`) are
admissions. -/
structure IsLowAdmission (Adm : (Fin 5 → Label.{u}) → (Fin 5 → Label.{u}) → Prop) : Prop where
  bot : Adm (fun _ ↦ ⊥) (fun _ ↦ ⊥)
  top : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ ⊤)
  comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) (hσ0 : σ ⊥ = ⊥)
    (hc : ∀ x, σ (visibilityReplace 2 2 x) = visibilityReplace 2 2 (σ x))
    {L R : Fin 5 → Label.{u}} (h : Adm L R) :
    Adm (fun z ↦ σ (L z)) (fun z ↦ σ (R z))
  context {h : Label.{u}} (hh : IsSelfVisible 2 h) {L R f : Fin 5 → Label.{u}}
    (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R) (hy : L 0 = R 0) (hadm : Adm L R)
    (hf : S.{u}.rows.IsLawful f) (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (R d) h) ∧ Adm f W
  donor {h : Label.{u}} (hh : IsSelfVisible 2 h) {L R f : Fin 5 → Label.{u}}
    (hL : S.{u}.rows.IsLawful L) (hR : S.{u}.rows.IsLawful R) (hy : L 0 = R 0) (hadm : Adm L R)
    (hf : S.{u}.rows.IsLawful f) (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (L d) h) ∧ Adm W f

variable {Adm : (Fin 5 → Label.{u}) → (Fin 5 → Label.{u}) → Prop}

variable (α Adm) in
/-- **The admission on labellings of the lower layer**: the context and donor copies are
admitted. -/
def AdmBy (e : Fin (lowerT α).card → Label.{u}) : Prop := Adm (privT e) (donT e)

theorem admBy_bot (hA : IsLowAdmission Adm) : AdmBy α Adm (fun _ ↦ (⊥ : Label.{u})) := hA.bot

theorem grade_lowerT_le (d : Fin (lowerT α).card) : (lowerT α).toCellScheme.grade d ≤ 2 := by
  induction d using Fin.addCases with
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd]
    exact Nat.lt_succ_iff.mp ((I α).grade_lt e)
  | right i => rw [Scheme.appendFullCellsScheme_grade_natAdd]; omega

/-- **The admission passes to the orbit code**: the orbit code of the splice is the orbit map of the
labelling (every cell of the lower layer has grade at most `2`), a monotone map. -/
theorem admBy_code (hA : IsLowAdmission Adm) {W : Fin (lowerT α).card → Label.{u}}
    (hW : AdmBy α Adm W) :
    AdmBy α Adm (orbitCode 2 ((lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hsp : (lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W = W :=
    funext fun d ↦ CellScheme.splice_of_le (grade_lowerT_le d)
  rw [hsp]
  have hw := isWitness_orbitMap 2 W
  exact hA.comp hw.monotone hw.map_bot (fun x ↦ hw.visibilityReplace_comm x 2
    (by rw [stepSuppressor_of_le le_rfl]; exact le_top) 2 le_rfl) hW

/-- Agreement capped at `h` at every cell, from agreement on the two copies and at the copies of
`z`. -/
theorem min_eq_of_copies {W a : Fin (lowerT α).card → Label.{u}} {h : Label.{u}}
    (hL : ∀ z, min (privT W z) h = min (privT a z) h)
    (hR : ∀ z, min (donT W z) h = min (donT a z) h)
    (hN : ∀ i, min (W (Fin.natAdd _ i)) h = min (a (Fin.natAdd _ i)) h)
    (d : Fin (lowerT α).card) : min (W d) h = min (a d) h := by
  induction d using Fin.addCases with
  | right i => exact hN i
  | left e =>
    rcases (I α).eq_faceCell_or (hLR α) e with he | he
    · rw [← he]; exact hL _
    · rw [← he]; exact hR _

/-! ### The lift provisions on the lower layer -/

theorem isLawful_lab_top : S.{u}.rows.IsLawful (lab ⊤ ⊤ ⊤) :=
  isLawful_lab (isSelfVisible_top 1) (isSelfVisible_top 2) (isSelfVisible_top 2) le_rfl rfl

/-- **The provision at the cap `⊥` from the context coatom**: the provision of the admission at the
cap `⊥`, from the labels of the input on both faces. -/
theorem botProvision_left (hA : IsLowAdmission Adm) {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairL (fun d ↦ f d)) :
    ∃ W : Fin (lowerT α).card → Label.{u},
      (lowerT α).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerT α).toCellScheme.below pairL, W d = f d) ∧
      AdmBy α Adm (orbitCode 2 ((lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hs := isLawful_privT hf
  obtain ⟨WR, hWR, hWR0, -, hadm⟩ := hA.context (isSelfVisible_bot 2) isLawful_lab_top
    isLawful_lab_top rfl hA.top hs (fun _ ↦ by simp)
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glue_lowerT hs hWR hWR0.symm
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, admBy_code hA ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_below hd
    exact congrFun hgL z
  · rw [AdmBy, hgL, hgR]; exact hadm

/-- **The provision at the cap `⊥` from the donor coatom**: the provision of the admission at the
cap `⊥`, from the labels of the input on both faces. -/
theorem botProvision_right (hA : IsLowAdmission Adm) {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairR (fun d ↦ f d)) :
    ∃ W : Fin (lowerT α).card → Label.{u},
      (lowerT α).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerT α).toCellScheme.below pairR, W d = f d) ∧
      AdmBy α Adm (orbitCode 2 ((lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hs := isLawful_donT hf
  obtain ⟨WL, hWL, hWL0, -, hadm⟩ := hA.donor (isSelfVisible_bot 2) isLawful_lab_top
    isLawful_lab_top rfl hA.top hs (fun _ ↦ by simp)
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glue_lowerT hWL hs hWL0
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, admBy_code hA ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_below hd
    exact congrFun hgR z
  · rw [AdmBy, hgL, hgR]; exact hadm

/-- **The provision at a cap from the context coatom** (the provision of the admission on the two
copies, glued). -/
theorem capProvision_left (hA : IsLowAdmission Adm) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {a : Fin (lowerT α).card → Label.{u}} (ha : (lowerT α).rows.IsLawful a) (hAa : AdmBy α Adm a)
    {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairL (fun d ↦ f d))
    (hfa : ∀ d ∈ (lowerT α).toCellScheme.below pairL, min (f d) h = min (a d) h) :
    ∃ W : Fin (lowerT α).card → Label.{u},
      (lowerT α).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerT α).toCellScheme.below pairL, W d = f d) ∧
      (∀ d, (lowerT α).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      AdmBy α Adm (orbitCode 2 ((lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hL := isLawful_privT (ha.isLawfulBelow pairL)
  have hR := isLawful_donT (ha.isLawfulBelow pairR)
  have hy : privT a 0 = donT a 0 := by rw [privT, donT, lc_zero]
  have hs := isLawful_privT hf
  have hfL (z : Fin 5) : min (privT f z) h = min (privT a z) h := hfa _ (left_mem_below z)
  obtain ⟨WR, hWR, hWR0, hWRa, hadm⟩ := hA.context hh hL hR hy hAa hs hfL
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glue_lowerT hs hWR hWR0.symm
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ min_eq_of_copies
    (fun z ↦ by rw [hgL]; exact hfL z) (fun z ↦ by rw [hgR]; exact hWRa z)
    (fun i ↦ by rw [hgN, natAdd_eq_privT ha]; exact hfL 0) d, admBy_code hA ?_⟩
  · obtain ⟨z, rfl⟩ := exists_left_of_mem_below hd
    exact congrFun hgL z
  · rw [AdmBy, hgL, hgR]; exact hadm

/-- **The provision at a cap from the donor coatom** (the provision of the admission on the two
copies, glued). -/
theorem capProvision_right (hA : IsLowAdmission Adm) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {a : Fin (lowerT α).card → Label.{u}} (ha : (lowerT α).rows.IsLawful a) (hAa : AdmBy α Adm a)
    {f : Fin (lowerT α).card → Label.{u}}
    (hf : (lowerT α).rows.IsLawfulBelow pairR (fun d ↦ f d))
    (hfa : ∀ d ∈ (lowerT α).toCellScheme.below pairR, min (f d) h = min (a d) h) :
    ∃ W : Fin (lowerT α).card → Label.{u},
      (lowerT α).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun d ↦ W d) ∧
      (∀ d ∈ (lowerT α).toCellScheme.below pairR, W d = f d) ∧
      (∀ d, (lowerT α).toCellScheme.grade d ≤ 2 → min (W d) h = min (a d) h) ∧
      AdmBy α Adm (orbitCode 2 ((lowerT α).toCellScheme.splice 2 (fun _ ↦ ⊥) W)) := by
  have hL := isLawful_privT (ha.isLawfulBelow pairL)
  have hR := isLawful_donT (ha.isLawfulBelow pairR)
  have hy : privT a 0 = donT a 0 := by rw [privT, donT, lc_zero]
  have hs := isLawful_donT hf
  have hfR (z : Fin 5) : min (donT f z) h = min (donT a z) h := hfa _ (right_mem_below z)
  obtain ⟨WL, hWL, hWL0, hWLa, hadm⟩ := hA.donor hh hL hR hy hAa hs hfR
  obtain ⟨g, hg, hgL, hgR, hgN⟩ := exists_glue_lowerT hWL hs hWL0
  refine ⟨g, hg.isLawfulBelow _, fun d hd ↦ ?_, fun d _ ↦ min_eq_of_copies
    (fun z ↦ by rw [hgL]; exact hWLa z) (fun z ↦ by rw [hgR]; exact hfR z)
    (fun i ↦ by rw [hgN, natAdd_eq_privT ha, hWL0, hy]; exact hfR 0) d, admBy_code hA ?_⟩
  · obtain ⟨z, rfl⟩ := exists_right_of_mem_below hd
    exact congrFun hgR z
  · rw [AdmBy, hgL, hgR]; exact hadm

/-! ### The admitted completion: bountiful and legal below the full grade -/

variable (α Adm) in
/-- **The admitted layer at the seed**: the field layer at the grade `2` over the lower layer, on
the catalogue entries satisfying the admission `MixedSeed.AdmBy α Adm`. -/
noncomputable abbrev admittedBy : Scheme.{u} 3 :=
  (lowerT α).admittedFieldLayer 2 (AdmBy α Adm) ((I α).not_univ_two_le_doubledLower (hLR α))

private theorem erase_ne_univ (x : Fin 3) : univ.erase x ≠ univ :=
  fun he ↦ Finset.notMem_erase x univ (he.symm ▸ mem_univ x)

theorem gradedIndex_left_three :
    (lowerT α).toCellScheme.gradedIndex (Fin.castAdd _ (lc α 3)) = pairL := by
  rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, gradedIndex_lc,
    show cells.scope 3 = univ by decide, Coatom.univ_map_left]
  rfl

theorem gradedIndex_right_three :
    (lowerT α).toCellScheme.gradedIndex (Fin.castAdd _ (rc α 3)) = pairR := by
  rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, gradedIndex_rc,
    show cells.scope 3 = univ by decide, Coatom.univ_map_right]
  rfl

/-- **The lift from the context coatom into the admitted layer.** -/
theorem cappedLift_admittedBy_left (hA : IsLowAdmission Adm) :
    (admittedBy α Adm).rows.CappedLift (X := pairL) (Y := ((univ : Finset (Fin 3)), 2))
      ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := (I α).not_univ_two_le_doubledLower (hLR α))
    ((I α).isConsistent_doubledLower (hLR α) (isLegal_T α)) (admBy_bot hA) (erase_ne_univ _)
    ⟨_, gradedIndex_left_three⟩ cappedLift_lowerT_left (fun _ hf ↦ botProvision_left hA hf)
    (fun _ hh _ _ _ ha hAa _ hf hfa ↦ capProvision_left hA hh ha hAa hf hfa)

/-- **The lift from the donor coatom into the admitted layer.** -/
theorem cappedLift_admittedBy_right (hA : IsLowAdmission Adm) :
    (admittedBy α Adm).rows.CappedLift (X := pairR) (Y := ((univ : Finset (Fin 3)), 2))
      ⟨erase_subset _ _, le_rfl⟩ :=
  Scheme.cappedLift_admittedFieldLayer (j := 1) (hS := (I α).not_univ_two_le_doubledLower (hLR α))
    ((I α).isConsistent_doubledLower (hLR α) (isLegal_T α)) (admBy_bot hA) (erase_ne_univ _)
    ⟨_, gradedIndex_right_three⟩ cappedLift_lowerT_right (fun _ hf ↦ botProvision_right hA hf)
    (fun _ hh _ _ _ ha hAa _ hf hfa ↦ capProvision_right hA hh ha hAa hf hfa)

/-- **The admitted layer is bountiful.** -/
theorem isBountiful_admittedBy (hA : IsLowAdmission Adm) : (admittedBy α Adm).rows.IsBountiful :=
  (I α).isBountiful_admittedDoubledLower (hLR α) (A := AdmBy α Adm)
    cappedLift_lowerT_left cappedLift_lowerT_right
    (cappedLift_admittedBy_left hA) (cappedLift_admittedBy_right hA)

/-- **The admitted completion at the seed is legal below the full grade.** -/
theorem isLegalBelowFullGrade_admittedBy (hA : IsLowAdmission Adm) :
    (admittedBy α Adm).IsLegalBelowFullGrade :=
  (I α).isLegalBelowFullGrade_admittedDoubledLower (hLR α) (isLegal_T α) (admBy_bot hA)
    (isBountiful_admittedBy hA)

/-- **Admitted states extend to the admitted completion**: the input on the context copy and
`(⊤, ⊥, ⊤, ⊤, v)` on the donor copy, when admitted, glue to a lawful labelling of the lower layer
whose orbit code is admitted, so they extend to a labelling of the admitted completion lawful below
`(univ, 2)` (every cell of the completion lies below it). -/
theorem exists_isLawful_admittedBy (hA : IsLowAdmission Adm) {v : Label.{u}}
    (hv : IsSelfVisible 2 v) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) :
    ∃ q : Fin (admittedBy α Adm).card → Label.{u},
      (admittedBy α Adm).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun x ↦ q x) ∧
      (∀ z, q (Fin.castAdd _ (Fin.castAdd _ (lc α z))) = lab ⊤ ⊤ ⊤ z) ∧
      ∀ z, q (Fin.castAdd _ (Fin.castAdd _ (rc α z))) = lab ⊤ ⊤ v z := by
  have hR : S.{u}.rows.IsLawful (lab ⊤ ⊤ v) :=
    isLawful_lab (isSelfVisible_top 1) (isSelfVisible_top 2) hv le_rfl (by simp)
  obtain ⟨g, hg, hgL, hgR, -⟩ := exists_glue_lowerT isLawful_lab_top hR rfl
  have hAg : AdmBy α Adm g := by
    rw [AdmBy, hgL, hgR]
    exact hst
  obtain ⟨q, hq, hqe⟩ := Scheme.exists_lift_bot_admittedFieldLayer
    (hS := (I α).not_univ_two_le_doubledLower (hLR α)) (hg.isLawfulBelow _) (admBy_code hA hAg)
  refine ⟨q, hq, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hqe _ (grade_lowerT_le _)]; exact congrFun hgL z
  · rw [hqe _ (grade_lowerT_le _)]; exact congrFun hgR z

/-! ### The owner-as-partner admission at the twisted seed -/

/-- The LOW clause passes to the image under a monotone map. -/
theorem lowVia_comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) {L R : Fin 5 → Label.{u}}
    (h : LowVia L R) : LowVia (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) := by
  rw [lowVia_iff] at h ⊢
  intro hlt
  have hlt' : max (R 1) (R 4) < L 3 := lt_of_not_ge fun hle ↦ hlt.not_ge (by
    rw [← hσ.map_max]; exact hσ hle)
  exact ⟨hσ (h hlt').1, hσ (h hlt').2⟩

/-- **The owner-as-partner clause is an admission** (`SeparationObstruction.capProvision_context`,
`SeparationObstruction.capProvision_donor`). -/
theorem isLowAdmission_lowVia : IsLowAdmission LowVia.{u} where
  bot := by
    rw [lowVia_iff]
    intro hlt
    exact absurd hlt (by simp)
  top := by
    rw [lowVia_iff]
    exact fun _ ↦ ⟨le_top, le_top⟩
  comp := fun {_} hσ _ _ {_ _} h ↦ lowVia_comp hσ h
  context := capProvision_context
  donor := capProvision_donor

/-- The state of the twisted seed is admitted by the owner-as-partner clause. -/
theorem lowVia_Utop (v : Label.{u}) : LowVia (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v) := by
  rw [lowVia_iff]
  exact fun _ ↦ ⟨le_top, le_top⟩

variable (α) in
/-- **The LOW admission at the twisted seed** on labellings of the lower layer: the context and
donor copies satisfy `SeparationObstruction.LowVia` (the partner the owner; the designated tops
`z'`, `o'`, the designated cells below the top `e'`, `r'`). -/
abbrev AdmU : (Fin (lowerT α).card → Label.{u}) → Prop := AdmBy α LowVia

theorem admU_bot : AdmU α (fun _ ↦ (⊥ : Label.{u})) := admBy_bot isLowAdmission_lowVia

variable (α) in
/-- **The LOW-admitted layer at the twisted seed**. -/
noncomputable abbrev admittedT : Scheme.{u} 3 := admittedBy α LowVia

/-- **The LOW-admitted completion at the twisted seed is legal below the full grade.** -/
theorem isLegalBelowFullGrade_admittedT : (admittedT α).IsLegalBelowFullGrade :=
  isLegalBelowFullGrade_admittedBy isLowAdmission_lowVia

/-! ### Determination of `o'` in the LOW-admitted completion -/

/-- **Determination of `o'` in the LOW-admitted completion.**  In every labelling `q` lawful below
`(univ, 2)` (every cell lies below it) with the owner `o` at `⊤` and the donor's `r'` below `⊤`, the
donor's `o'` is `⊤`: by recognition at a reader (`Scheme.exists_admitted_image`), `q` on the old
cells is the image of an admitted entry under a monotone map fixing `⊥`, so it satisfies the LOW
clause (`MixedSeed.lowVia_comp`), whose antecedent holds (`e'` is `⊥`, `r'` is below `⊤ = o`). -/
theorem eq_top_of_admittedT {q : Fin (admittedT α).card → Label.{u}}
    (hq : (admittedT α).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2) (fun x ↦ q x))
    (ho : q (Fin.castAdd _ (Fin.castAdd _ (lc α 3))) = ⊤)
    (hr : q (Fin.castAdd _ (Fin.castAdd _ (rc α 4))) < ⊤) :
    q (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) = ⊤ := by
  have hx₀ : (lowerT α).toCellScheme.grade (Fin.castAdd _ (lc α 3)) = 2 :=
    congrArg Prod.snd gradedIndex_left_three
  obtain ⟨a, ha, hA, σ, hσ, hσ0, -, hold⟩ :=
    Scheme.exists_admitted_image (hS := (I α).not_univ_two_le_doubledLower (hLR α))
      (admU_bot (α := α)) grade_lowerT_le hq hx₀ ho
  have hadm := lowVia_comp hσ hA
  rw [lowVia_iff] at hadm
  have hab : (lowerT α).rows.IsLawfulBelow pairR (fun d ↦ a d) := ha.isLawfulBelow pairR
  have hae : donT a 1 = ⊥ := by
    obtain ⟨hde, -, -⟩ := eq_lab_of_isLawful (isLawful_donT hab)
    rw [hde]; rfl
  have h3 := (hadm (by
    rw [hae, hσ0, max_eq_right bot_le]
    change σ (a (Fin.castAdd _ (rc α 4))) < σ (a (Fin.castAdd _ (lc α 3)))
    rw [← hold, ← hold, ho]
    exact hr)).2
  change σ (a (Fin.castAdd _ (lc α 3))) ≤ σ (a (Fin.castAdd _ (rc α 3))) at h3
  rw [← hold, ← hold, ho, top_le_iff] at h3
  exact h3

/-! ### The self-seed admission -/

/-- The self-seed clause passes to the image under a monotone map. -/
theorem lowViaSelf_comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) {L R : Fin 5 → Label.{u}}
    (h : LowViaSelf L R) : LowViaSelf (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) := by
  rw [lowViaSelf_iff] at h ⊢
  intro hlt
  have hlt' : R 1 < L 3 := lt_of_not_ge fun hle ↦ hlt.not_ge (hσ hle)
  exact ⟨hσ (h hlt').1, hσ (h hlt').2.1, hσ (h hlt').2.2⟩

/-- **The self-seed clause is an admission** (`SeparationObstruction.capProvisionSelf_context`,
`SeparationObstruction.capProvisionSelf_donor`). -/
theorem isLowAdmission_lowViaSelf : IsLowAdmission LowViaSelf.{u} where
  bot := by
    rw [lowViaSelf_iff]
    intro hlt
    exact absurd hlt (lt_irrefl _)
  top := lowViaSelf_T
  comp := fun {_} hσ _ _ {_ _} h ↦ lowViaSelf_comp hσ h
  context := capProvisionSelf_context
  donor := capProvisionSelf_donor

/-- **Determination of the donor's tops in the self-admitted completion.**  In every labelling `q`
of the completion admitted by `SeparationObstruction.LowViaSelf`, lawful below `(univ, 2)`, with the
owner `o` at `⊤`, the donor's `z'`, `o'`, `r'` are `⊤`: by recognition at a reader, `q` on the old
cells is the image of an admitted entry under a monotone map fixing `⊥`, whose antecedent holds
(`e'` is `⊥`, below `⊤ = o`). -/
theorem eq_top_of_admittedSelf {q : Fin (admittedBy α LowViaSelf.{u}).card → Label.{u}}
    (hq : (admittedBy α LowViaSelf.{u}).rows.IsLawfulBelow ((univ : Finset (Fin 3)), 2)
      (fun x ↦ q x))
    (ho : q (Fin.castAdd _ (Fin.castAdd _ (lc α 3))) = ⊤) :
    q (Fin.castAdd _ (Fin.castAdd _ (rc α 2))) = ⊤ ∧
      q (Fin.castAdd _ (Fin.castAdd _ (rc α 3))) = ⊤ ∧
      q (Fin.castAdd _ (Fin.castAdd _ (rc α 4))) = ⊤ := by
  have hx₀ : (lowerT α).toCellScheme.grade (Fin.castAdd _ (lc α 3)) = 2 :=
    congrArg Prod.snd gradedIndex_left_three
  obtain ⟨a, ha, hA, σ, hσ, hσ0, -, hold⟩ :=
    Scheme.exists_admitted_image (hS := (I α).not_univ_two_le_doubledLower (hLR α))
      (admBy_bot (α := α) isLowAdmission_lowViaSelf) grade_lowerT_le hq hx₀ ho
  have hadm := lowViaSelf_comp hσ hA
  rw [lowViaSelf_iff] at hadm
  have hab : (lowerT α).rows.IsLawfulBelow pairR (fun d ↦ a d) := ha.isLawfulBelow pairR
  have hae : donT a 1 = ⊥ := by
    obtain ⟨hde, -, -⟩ := eq_lab_of_isLawful (isLawful_donT hab)
    rw [hde]; rfl
  obtain ⟨h2, h3, h4⟩ := hadm (by
    rw [hae, hσ0]
    change ⊥ < σ (a (Fin.castAdd _ (lc α 3)))
    rw [← hold, ho]
    exact bot_lt_top)
  change σ (a (Fin.castAdd _ (lc α 3))) ≤ σ (a (Fin.castAdd _ (rc α 2))) at h2
  change σ (a (Fin.castAdd _ (lc α 3))) ≤ σ (a (Fin.castAdd _ (rc α 3))) at h3
  change σ (a (Fin.castAdd _ (lc α 3))) ≤ σ (a (Fin.castAdd _ (rc α 4))) at h4
  rw [← hold, ← hold, ho, top_le_iff] at h2 h3 h4
  exact ⟨h2, h3, h4⟩

end VaughtConjecture.MixedSeed

end

-- VaughtConjecture.Continuation.SourceGapAdmittedCoface
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapAdmittedSeed

/-!
# The LOW-admitted coface at the twisted seed, and cutoff determination there

Roadmap, Layer 3 ((R2) of the table of 3.4); the LOW-admitted completion of
`VaughtConjecture.Continuation.SourceGapAdmittedSeed`.

**Faces through an equality of amalgams** (`Seed.restrictFace_addApex_of_eq`).  The amalgam of the
twisted seed has the scheme of the amalgam of the input with itself, as an equality
(`TwistedDonor.amalgam_seedU`), not by unfolding the cardinalities.  A scheme built over the latter,
with a labelling that is the glued labelling of the twisted seed on the old cells, gives, with the
apex, a stage type whose faces are the coatom types of the twisted seed: the equality is used by
substitution, after which the completion below the full grade of the seed is assembled from the
data and the faces are those of `CompletionBelowFullGrade.restrictFace_withLabel`.

**The admitted coface** (`MixedSeed.DU`): for an admission `Adm` (`MixedSeed.IsLowAdmission`)
admitting the state `((⊤, ⊥, ⊤, ⊤, ⊤), (⊤, ⊥, ⊤, ⊤, v))`, the admitted completion
(`MixedSeed.admittedBy α Adm`) with the labels of the seed truncated to the stage
(`MixedSeed.qT`), and the apex.  It is legal (`MixedSeed.isLegal_DU`), and its faces along the two
coatoms are the input `SeparationObstruction.T α` and the twisted donor `TwistedDonor.Utop`
(`MixedSeed.restrictFace_DU`, `MixedSeed.mem_cofaces_DU`), at every stage that is zero or a limit.
The owner-as-partner clause gives the LOW-admitted coface at `v`; the self-seed clause, at
`v = ⊤`, a coface with both faces the input.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

/-! ### Generic: lawfulness below the top pair, and faces through an equality of amalgams -/

namespace Scheme

/-- A labelling lawful below `(univ, k)`, over a scheme whose cells have grade at most `k`, is
lawful. -/
theorem isLawful_of_isLawfulBelow {n k : ℕ} {S : Scheme.{u} n}
    (hgr : ∀ d, S.toCellScheme.grade d ≤ k)
    {q : Fin S.card → Label.{u}}
    (hq : S.rows.IsLawfulBelow ((univ : Finset (Fin n)), k) (fun x ↦ q x)) : S.rows.IsLawful q :=
  hq.isLawful fun d ↦ ⟨subset_univ _, hgr d⟩

end Scheme

namespace StageType

/-- The stage type on a scheme legal below the full grade with a lawful labelling at the stage. -/
noncomputable def ofLegalBelow {α : Ordinal.{u}} {n : ℕ} (S : Scheme.{u} n)
    (hS : S.IsLegalBelowFullGrade) (q : Fin S.card → Label.{u}) (hq : S.rows.IsLawful q)
    (hqα : ∀ d, AtStage α (q d)) : StageType.{u} α n :=
  ⟨S, q, hS.isWellFormed, hS.isCoded, hq, hqα⟩

end StageType

namespace Seed

variable {α : Ordinal.{u}} {m : ℕ}

/-- **The faces of a completion given over a scheme equal to the amalgam.**  Let the amalgam of a
seed `J` have the scheme `A` (an equality, used by substitution), and let `Sch` extend `A` by cells
of full scope, legal below the full grade, with a lawful labelling at the stage that is the glued
labelling of `J` on the old cells.  With the apex added, the faces along the two coatoms are the
coatom types of `J`. -/
theorem restrictFace_addApex_of_eq (J : Seed.{u} α m) {A : Scheme.{u} (m + 2)}
    (E : J.amalgam.toScheme = A) {Sch : Scheme.{u} (m + 2)} (emb : Fin A.card ↪o Fin Sch.card)
    (hlow : A.toCellScheme.IsLowerEmbedding Sch.toCellScheme emb)
    (hscope : ∀ d, Sch.toCellScheme.scope (emb d) = A.toCellScheme.scope d)
    (hrows : Sch.rows.comap hlow = A.rows)
    (hrange : ∀ z, Sch.toCellScheme.scope z ≠ univ → z ∈ Set.range emb)
    (hfaces : Sch.toCellScheme.faces = A.toCellScheme.faces) (hleg : Sch.IsLegalBelowFullGrade)
    {q : Fin Sch.card → Label.{u}} (hq : Sch.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d))
    (hqe : ∀ d, q (emb d) = J.amalgam.label (Fin.cast (congrArg Scheme.card E).symm d)) :
    StageType.restrictFace Fin.castSuccEmb
        ((StageType.ofLegalBelow Sch hleg q hq hqα).addApex hleg (Nat.succ_pos _)) =
      some J.left ∧
    StageType.restrictFace (extendByLast Fin.castSuccEmb)
        ((StageType.ofLegalBelow Sch hleg q hq hqα).addApex hleg (Nat.succ_pos _)) =
      some J.right := by
  subst E
  let F : CompletionBelowFullGrade J :=
    { scheme := Sch, embed := emb, isLowerEmbedding := hlow, scope_embed := hscope,
      comap_rows := hrows, mem_range_embed := hrange, faces_eq := hfaces,
      isLegalBelowFullGrade := hleg, label := q, isLawful := hq,
      label_embed := fun d ↦ (hqe d).trans (by rfl) }
  have hqe' : ∀ d, q (F.embed d) = J.amalgam.label d := F.label_embed
  exact ⟨(StageType.restrictFace_addApex _ _ _ Coatom.univ_map_left_ne).trans
      ((F.restrictFace_withLabel hq hqα hqe' _ Coatom.univ_map_left_ne).trans J.restrictFace_left),
    (StageType.restrictFace_addApex _ _ _ Coatom.univ_map_right_ne).trans
      ((F.restrictFace_withLabel hq hqα hqe' _ Coatom.univ_map_right_ne).trans
        J.restrictFace_right)⟩

end Seed

/-! ### The admitted coface at the seed -/

namespace MixedSeed

open StageType SeparationObstruction TwistedDonor

variable {α : Ordinal.{u}} {v : Label.{u}} {Adm : (Fin 5 → Label.{u}) → (Fin 5 → Label.{u}) → Prop}

theorem grade_admittedBy_le (hA : IsLowAdmission Adm) (d : Fin (admittedBy α Adm).card) :
    (admittedBy α Adm).toCellScheme.grade d ≤ 2 :=
  Nat.lt_succ_iff.mp ((isLegalBelowFullGrade_admittedBy (α := α) hA).grade_lt d)

/-- The labels of the seed with the donor `(⊤, ⊥, ⊤, ⊤, v)` on the admitted completion (a
choice). -/
noncomputable def qT0 (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) : Fin (admittedBy α Adm).card → Label.{u} :=
  (exists_isLawful_admittedBy (α := α) hA hv hst).choose

theorem isLawful_qT0 (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) : (admittedBy α Adm).rows.IsLawful (qT0 hA hv hst) :=
  Scheme.isLawful_of_isLawfulBelow (grade_admittedBy_le hA)
    (exists_isLawful_admittedBy hA hv hst).choose_spec.1

theorem qT0_lc (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) (z : Fin 5) :
    qT0 (α := α) hA hv hst (Fin.castAdd _ (Fin.castAdd _ (lc α z))) = lab ⊤ ⊤ ⊤ z :=
  (exists_isLawful_admittedBy hA hv hst).choose_spec.2.1 z

theorem qT0_rc (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) (z : Fin 5) :
    qT0 (α := α) hA hv hst (Fin.castAdd _ (Fin.castAdd _ (rc α z))) = lab ⊤ ⊤ v z :=
  (exists_isLawful_admittedBy hA hv hst).choose_spec.2.2 z

/-- The labels truncated to the stage. -/
noncomputable def qT (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) : Fin (admittedBy α Adm).card → Label.{u} :=
  Label.reduce α ∘ qT0 hA hv hst

theorem isLawful_qT (hA : IsLowAdmission Adm) (hα : Order.IsSuccPrelimit α)
    (hv : IsSelfVisible 2 v) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) :
    (admittedBy α Adm).rows.IsLawful (qT hA hv hst) := (isLawful_qT0 hA hv hst).reduce hα

theorem atStage_qT (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) (d : Fin (admittedBy α Adm).card) :
    AtStage α (qT hA hv hst d) :=
  atStage_reduce α _

theorem lab_atStage (hvα : AtStage α v) (z : Fin 5) : AtStage α (lab ⊤ ⊤ v z) := by
  fin_cases z
  exacts [Or.inr rfl, Or.inl (WithBot.bot_lt_coe _), Or.inr rfl, Or.inr rfl, hvα]

theorem qT_lc (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) (z : Fin 5) :
    qT (α := α) hA hv hst (Fin.castAdd _ (Fin.castAdd _ (lc α z))) = lab ⊤ ⊤ ⊤ z := by
  rw [qT, Function.comp_apply, qT0_lc]
  exact AtStage.reduce_eq (lab_atStage (Or.inr rfl) z)

theorem qT_rc (hA : IsLowAdmission Adm) (hv : IsSelfVisible 2 v) (hvα : AtStage α v)
    (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v)) (z : Fin 5) :
    qT hA hv hst (Fin.castAdd _ (Fin.castAdd _ (rc α z))) = lab ⊤ ⊤ v z := by
  rw [qT, Function.comp_apply, qT0_rc]
  exact AtStage.reduce_eq (lab_atStage hvα z)

variable (Adm) in
/-- The old cells of the admitted completion. -/
noncomputable def embT : Fin (I α).amalgam.card ↪o Fin (admittedBy α Adm).card :=
  (Fin.castAddOrderEmb _).trans (Fin.castAddOrderEmb _)

variable (Adm) in
theorem isLowerEmbedding_castAdd_lowerT :
    (lowerT α).toCellScheme.IsLowerEmbedding (admittedBy α Adm).toCellScheme (Fin.castAdd _) :=
  Scheme.isLowerEmbedding_castAdd (S := lowerT α) 2
    ((lowerT α).admittedCatalogue 2 (AdmBy α Adm)).card
    (fun i ↦ (lowerT α).fieldRowOn 2 ((lowerT α).admittedCatalogue 2 (AdmBy α Adm))
      (Scheme.entryOn _ i)) ((I α).not_univ_two_le_doubledLower (hLR α))

theorem isLowerEmbedding_castAdd_amalgam :
    (I α).amalgam.toCellScheme.IsLowerEmbedding (lowerT α).toCellScheme (Fin.castAdd _) :=
  Scheme.isLowerEmbedding_castAdd (S := (I α).amalgam.toScheme) 1 ((I α).nFull 1)
    ((I α).lowerRow (hLR α)) ((I α).not_univ_le 1)

variable (Adm) in
theorem isLowerEmbedding_embT :
    (I α).amalgam.toCellScheme.IsLowerEmbedding (admittedBy α Adm).toCellScheme (embT Adm) :=
  (isLowerEmbedding_castAdd_lowerT Adm).comp isLowerEmbedding_castAdd_amalgam

variable (Adm) in
theorem comap_rows_embT :
    (admittedBy α Adm).rows.comap (isLowerEmbedding_embT (α := α) Adm) = (I α).amalgam.rows := by
  have h1 : (admittedBy α Adm).rows.comap (isLowerEmbedding_castAdd_lowerT (α := α) Adm) =
      (lowerT α).rows :=
    Scheme.comap_rows_castAdd (S := lowerT α) (k := 2)
      (M := ((lowerT α).admittedCatalogue 2 (AdmBy α Adm)).card)
      (r := fun i ↦ (lowerT α).fieldRowOn 2 ((lowerT α).admittedCatalogue 2 (AdmBy α Adm))
        (Scheme.entryOn _ i)) (h := (I α).not_univ_two_le_doubledLower (hLR α))
  have h2 : (lowerT α).rows.comap (isLowerEmbedding_castAdd_amalgam (α := α)) =
      (I α).amalgam.rows :=
    Scheme.comap_rows_castAdd (S := (I α).amalgam.toScheme) (k := 1) (M := (I α).nFull 1)
      (r := (I α).lowerRow (hLR α)) (h := (I α).not_univ_le 1)
  calc (admittedBy α Adm).rows.comap (isLowerEmbedding_embT (α := α) Adm)
      = ((admittedBy α Adm).rows.comap (isLowerEmbedding_castAdd_lowerT Adm)).comap
          isLowerEmbedding_castAdd_amalgam :=
        (CellScheme.Rows.comap_comap (admittedBy α Adm).rows (isLowerEmbedding_castAdd_lowerT Adm)
          isLowerEmbedding_castAdd_amalgam).symm
    _ = (I α).amalgam.rows := by rw [h1, h2]

/-- **The admitted coface at the seed**: the admitted completion with the labels of the seed
(the input, and `(⊤, ⊥, ⊤, ⊤, v)`) truncated to the stage, and the apex. -/
noncomputable def DU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) : StageType.{u} α 3 :=
  (StageType.ofLegalBelow (admittedBy α Adm) (isLegalBelowFullGrade_admittedBy hA) (qT hA hv hst)
    (isLawful_qT hA hα hv hst) (atStage_qT hA hv hst)).addApex
    (isLegalBelowFullGrade_admittedBy hA) (Nat.succ_pos _)

theorem isLegal_DU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) :
    (DU hA hst hα hv).IsLegal := StageType.isLegal_addApex _ _

/-- **The faces of the admitted coface are the input and the donor `(⊤, ⊥, ⊤, ⊤, v)`.** -/
theorem restrictFace_DU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) (hvα : AtStage α v) :
    restrictFace Fin.castSuccEmb (DU (α := α) hA hst hα hv) = some (T α) ∧
    restrictFace (extendByLast Fin.castSuccEmb) (DU hA hst hα hv) = some (Utop hv hvα) := by
  have hrows := comap_rows_embT (α := α) Adm
  refine Seed.restrictFace_addApex_of_eq (seedU hv hvα) (amalgam_seedU hv hvα) (embT Adm)
    (isLowerEmbedding_embT Adm) (fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _)) hrows (fun z hz ↦ ?_) rfl
    (isLegalBelowFullGrade_admittedBy hA) (isLawful_qT hA hα hv hst) (atStage_qT hA hv hst)
    (fun d ↦ ?_)
  · induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left z =>
      induction z using Fin.addCases with
      | right i =>
        exact absurd ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i)) hz
      | left a => exact ⟨a, rfl⟩
  · change qT hA hv hst (Fin.castAdd _ (Fin.castAdd _ d)) = _
    have keyL (c : Fin 5) : qT hA hv hst (Fin.castAdd _ (Fin.castAdd _ (lc α c))) =
        (seedU hv hvα).amalgam.label
          (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (lc α c)) := by
      rw [qT_lc hA hv hst, cast_lc]
      exact (StageType.label_faceCell (seedU hv hvα).restrictFace_left _).symm
    have keyR (c : Fin 5) : qT hA hv hst (Fin.castAdd _ (Fin.castAdd _ (rc α c))) =
        (seedU hv hvα).amalgam.label
          (Fin.cast (congrArg Scheme.card (amalgam_seedU hv hvα)).symm (rc α c)) := by
      rw [qT_rc hA hv hvα hst, cast_rc]
      exact (StageType.label_faceCell (seedU hv hvα).restrictFace_right _).symm
    rcases (I α).eq_faceCell_or (hLR α) d with he | he
    · rw [← he]; exact keyL _
    · rw [← he]; exact keyR _

theorem mem_cofaces_DU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) (hvα : AtStage α v) :
    DU hA hst hα hv ∈ (T α).cofaces :=
  ⟨isLegal_DU hA hst hα hv, (restrictFace_DU hA hst hα hv hvα).1⟩

end MixedSeed

/-! ### Generic: faces and labels on one scheme, and restrictions of lawful labellings -/

namespace StageType

variable {α : Ordinal.{u}} {n m : ℕ}

/-- **Stage types on one scheme with one face along `g` agree at the cells visible through it**
(the argument of the private lemma of `VaughtConjecture.Continuation.SourceGapTopReading`). -/
theorem label_eq_of_restrictFace_eq_some {S : Scheme.{u} m}
    {ℓ ℓ' : Fin S.card → Label.{u}} {hw hw' : S.IsWellFormed} {hc hc' : S.IsCoded}
    {hl : S.rows.IsLawful ℓ} {hl' : S.rows.IsLawful ℓ'} {ha : ∀ d, AtStage α (ℓ d)}
    {ha' : ∀ d, AtStage α (ℓ' d)} {g : Fin n ↪ Fin m} {t : StageType.{u} α n}
    (hq : restrictFace g (⟨S, ℓ, hw, hc, hl, ha⟩ : StageType.{u} α m) = some t)
    (hD : restrictFace g (⟨S, ℓ', hw', hc', hl', ha'⟩ : StageType.{u} α m) = some t)
    {y : Fin S.card} (hy : y ∈ S.visibleCells g) : ℓ y = ℓ' y := by
  obtain ⟨hfq, hq⟩ := (restrictFace_eq_some_iff _ g).mp hq
  obtain ⟨hfD, hD⟩ := (restrictFace_eq_some_iff _ g).mp hD
  obtain ⟨i, rfl⟩ : y ∈ Set.range (S.cellMap g) := by
    rw [Scheme.range_cellMap]
    exact hy
  exact label_congr (hq.trans hD.symm) (i := i) (j := i) rfl

/-- **Stage types on one scheme agreeing at the cells visible through `g` have one face along
`g`.** -/
theorem restrictFace_eq_of_label_eq {S : Scheme.{u} m}
    {ℓ ℓ' : Fin S.card → Label.{u}} {hw hw' : S.IsWellFormed} {hc hc' : S.IsCoded}
    {hl : S.rows.IsLawful ℓ} {hl' : S.rows.IsLawful ℓ'} {ha : ∀ d, AtStage α (ℓ d)}
    {ha' : ∀ d, AtStage α (ℓ' d)} {g : Fin n ↪ Fin m}
    (h : ∀ y ∈ S.visibleCells g, ℓ y = ℓ' y) :
    restrictFace g (⟨S, ℓ, hw, hc, hl, ha⟩ : StageType.{u} α m) =
      restrictFace g (⟨S, ℓ', hw', hc', hl', ha'⟩ : StageType.{u} α m) := by
  by_cases hf : univ.map g ∈ S.toCellScheme.faces
  · rw [restrictFace_of_mem _ g hf, restrictFace_of_mem _ g hf]
    refine congrArg some (ext rfl fun i j hij ↦ ?_)
    rw [comap_label, comap_label]
    obtain rfl : i = j := Fin.ext hij
    exact h _ (S.cellMap_mem g i)
  · rw [restrictFace_of_notMem _ g hf, restrictFace_of_notMem _ g hf]

/-- A lawful labelling of a stage type with the apex is lawful on the old cells. -/
theorem isLawful_castSucc_addApex {t : StageType.{u} α n} (ht : t.IsLegalBelowFullGrade)
    (hn : 0 < n) {p : Fin (t.card + 1) → Label.{u}} (hp : (t.addApex ht hn).rows.IsLawful p) :
    t.rows.IsLawful (p ∘ Fin.castSucc) := by
  have h := hp.comap (Scheme.isLowerEmbedding_castSucc n (apexRow ht) ht.not_le)
  have e : (t.toScheme.appendFullCell n (apexRow ht) ht.not_le).rows.comap
      (Scheme.isLowerEmbedding_castSucc n (apexRow ht) ht.not_le) = t.rows :=
    Scheme.comap_rows_castSucc (h := ht.not_le)
  exact e ▸ h

end StageType

namespace Scheme

/-- A lawful labelling after appending cells is lawful on the old cells. -/
theorem isLawful_comp_castAdd {n k M : ℕ} {S : Scheme.{u} n}
    {r : Fin M → Fin (S.card + M) → Label.{u}}
    {h : ∀ d, ¬ ((univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}
    {p : Fin (S.card + M) → Label.{u}} (hp : (S.appendFullCells k M r h).rows.IsLawful p) :
    S.rows.IsLawful (p ∘ Fin.castAdd M) := by
  have h' := hp.comap (isLowerEmbedding_castAdd k M r h)
  rwa [comap_rows_castAdd] at h'

end Scheme

/-! ### Generic: the stage type of a scheme with the apex, and determination there -/

namespace StageType

variable {α : Ordinal.{u}} {n : ℕ} {S : Scheme.{u} n} (hS : S.IsLegalBelowFullGrade)
  {q : Fin S.card → Label.{u}} (hq : S.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d)) (hn : 0 < n)

/-- The stage type of a scheme legal below the full grade with a lawful labelling at the stage,
with the apex. -/
noncomputable abbrev apexOf : StageType.{u} α n := (ofLegalBelow S hS q hq hqα).addApex hS hn

theorem apexOf_label_castSucc (x : Fin S.card) :
    (apexOf hS hq hqα hn).label (Fin.castSucc x) = q x :=
  addApex_label_castSucc (t := ofLegalBelow S hS q hq hqα) hS hn x

theorem apexOf_scope_castSucc (x : Fin S.card) :
    (apexOf hS hq hqα hn).toCellScheme.scope (Fin.castSucc x) = S.toCellScheme.scope x :=
  Scheme.appendFullCellScheme_scope_castSucc _ _ x

theorem apexOf_scope_last :
    (apexOf hS hq hqα hn).toCellScheme.scope (Fin.last S.card) = univ :=
  Scheme.appendFullCellScheme_scope_last _ _

/-- An old cell visible through `f` stays visible after adding the apex. -/
theorem apexOf_castSucc_mem_visibleCells {p : ℕ} {f : Fin p ↪ Fin n} {x : Fin S.card}
    (hx : x ∈ S.visibleCells f) :
    (Fin.castSucc x : Fin (apexOf hS hq hqα hn).card) ∈
      (apexOf hS hq hqα hn).toScheme.visibleCells f :=
  Scheme.mem_visibleCells.mpr ((congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n)))
    (apexOf_scope_castSucc hS hq hqα hn x)).subset.trans (Scheme.mem_visibleCells.mp hx))

/-- A cell visible through a face missing a point is an old cell visible through it. -/
theorem exists_castSucc_of_mem_visibleCells {p : ℕ} {f : Fin p ↪ Fin n}
    (hf : ∃ a, a ∉ Set.range f) {y : Fin (S.card + 1)}
    (hy : y ∈ (apexOf hS hq hqα hn).toScheme.visibleCells f) :
    ∃ x ∈ S.visibleCells f, y = Fin.castSucc x := by
  have hy' := Scheme.mem_visibleCells.mp hy
  induction y using Fin.lastCases with
  | last =>
    obtain ⟨a, ha⟩ := hf
    have hsl := apexOf_scope_last hS hq hqα hn
    exact absurd (hy' (show a ∈ (((apexOf hS hq hqα hn).toCellScheme.scope (Fin.last S.card)) :
      Set (Fin n)) from mem_coe.mpr (hsl ▸ mem_univ a))) ha
  | cast x =>
    refine ⟨x, Scheme.mem_visibleCells.mpr ?_, rfl⟩
    exact (congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n)))
      (apexOf_scope_castSucc hS hq hqα hn x)).symm.subset.trans hy'

/-- **Determination over a coface with the apex, from agreement on the donor face**: if every
labelling of the scheme lawful, agreeing with the coface at the cells visible through the context
face and capped at `δ` everywhere, agrees with it at the cells visible through the donor face, then
the donor face is determined within the receiving family at `δ`. -/
theorem isDeterminedWithin_apexOf {k p : ℕ} {S : Scheme.{u} (k + 1)}
    (hS : S.IsLegalBelowFullGrade) {q : Fin S.card → Label.{u}} (hq : S.rows.IsLawful q)
    (hqα : ∀ d, AtStage α (q d)) (hn : 0 < k + 1) {t' : StageType.{u} α k}
    {h : Fin p ↪ Fin k} {d : StageType.{u} α (p + 1)} {δ : Label.{u}}
    (hT : restrictFace Fin.castSuccEmb (apexOf hS hq hqα hn) = some t')
    (hd : restrictFace (extendByLast h) (apexOf hS hq hqα hn) = some d)
    (key : ∀ ℓ : Fin (S.card + 1) → Label.{u}, (apexOf hS hq hqα hn).rows.IsLawful ℓ →
      (∀ x ∈ (apexOf hS hq hqα hn).toScheme.visibleCells Fin.castSuccEmb,
        ℓ x = (apexOf hS hq hqα hn).label x) →
      (∀ x, min (ℓ x) δ = min ((apexOf hS hq hqα hn).label x) δ) →
      ∀ y ∈ (apexOf hS hq hqα hn).toScheme.visibleCells (extendByLast h),
        ℓ y = (apexOf hS hq hqα hn).label y) :
    IsDeterminedWithin (receivingFamily (apexOf hS hq hqα hn) δ) t' h d := by
  intro Q hQ hQT
  obtain ⟨hs, hlab⟩ := hQ
  obtain ⟨S', ℓ', hw', hc', hl', ha'⟩ := Q
  obtain rfl : S' = (apexOf hS hq hqα hn).toScheme := hs
  have hleft (x) (hx : x ∈ (apexOf hS hq hqα hn).toScheme.visibleCells Fin.castSuccEmb) :
      ℓ' x = (apexOf hS hq hqα hn).label x :=
    label_eq_of_restrictFace_eq_some hQT hT hx
  rw [← hd]
  exact restrictFace_eq_of_label_eq (key ℓ' hl' hleft fun x ↦ hlab x x rfl)

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapAdmittedDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapAdmittedCoface

/-!
# Cutoff determination at the twisted seed

Roadmap, Layer 3 ((R2) of the table of 3.4: cutoff determination for source-gap contexts, in its
coatom form); the LOW-admitted coface of `VaughtConjecture.Continuation.SourceGapAdmittedCoface`.

**The key step** (`MixedSeed.key_DU`, for an admission).  Let `ℓ` be a lawful labelling of the
scheme of the admitted coface `MixedSeed.DU`, agreeing with the coface at the cells visible through
the context face (the input `T`) and with it capped at a cutoff `δ > ⊥` everywhere.  Then `ℓ`
agrees with the coface at the cells visible through the donor face (the donor copies of the input,
`MixedSeed.exists_right_of_mem_below`), provided the admitted completion determines `o'` and `r'`:
at `y'` (shared with the context), by the context face; at `e'` (`⊥`), by the agreement below `δ`;
at `z'`, by lawfulness of the donor face (`z = y`, `SeparationObstruction.eq_lab_of_isLawful`).  For
the owner-as-partner clause, `r'` (`v`) by the agreement below `δ > v` and `o'` by
`MixedSeed.eq_top_of_admittedT` (`o` at `⊤`, `r'` below `⊤`).

**Cutoff determination** (`MixedSeed.isDeterminedWithin_DU`): at a stage that is zero or a limit,
for `v ≠ ⊤` and every cutoff `δ > v`, the donor `TwistedDonor.Utop` is determined over the input
`T α` along the root `{0}` within the receiving family of `MixedSeed.DU` at `δ`
(`StageType.isDeterminedWithin_apexOf`, from the key step).

**The coatom form at this input** (`MixedSeed.coatomCutoffDetermination_U`): at a limit stage the
input is a source-gap context of grade `2` along `{0}`
(`SeparationObstruction.isSourceGapContextAt_T`), the donor has top grade at most `2`, and some
coface with face the donor and some permitted cutoff (`MixedSeed.exists_permittedCutoff_gt`)
determine it: the clause of the coatom cutoff determination for the source-gap contexts at this
input, with the identity as `g` and the donor as `tb`.  This is the first such determination at a
donor other than the context whose new top `o'` is not forced by a root top.  It is an instance;
the clause for every source-gap context and donor is open.

**The self donor** (`MixedSeed.isDeterminedWithin_DS`, `MixedSeed.coatomCutoffDetermination_T`):
with the self-seed clause `SeparationObstruction.LowViaSelf` and `v = ⊤` (the twisted donor is then
the input, `MixedSeed.utop_top_eq_T`), `o'` and `r'` are `⊤` by
`MixedSeed.eq_top_of_admittedSelf`, so at a limit stage the input is determined over itself within
the receiving family of the self-admitted coface at every permitted cutoff: the clause of the
coatom cutoff determination at this input with the donor the input.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label CellScheme

/-! ### Cutoff determination at the twisted seed -/

namespace MixedSeed

open StageType SeparationObstruction TwistedDonor

variable {α : Ordinal.{u}} {v : Label.{u}} {Adm : (Fin 5 → Label.{u}) → (Fin 5 → Label.{u}) → Prop}

variable (Adm) in
/-- The old cell of the admitted completion over the context copy of `z`. -/
noncomputable abbrev oL (z : Fin 5) : Fin (admittedBy α Adm).card :=
  Fin.castAdd _ (Fin.castAdd _ (lc α z))

variable (Adm) in
/-- The old cell of the admitted completion over the donor copy of `z`. -/
noncomputable abbrev oR (z : Fin 5) : Fin (admittedBy α Adm).card :=
  Fin.castAdd _ (Fin.castAdd _ (rc α z))

variable (Adm) in
theorem scope_oL (z : Fin 5) :
    (admittedBy α Adm).toCellScheme.scope (oL Adm z) = (cells.scope z).map (Coatom.left 1) :=
  ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
    (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _)).trans
    (congrArg Prod.fst (gradedIndex_lc z))

/-- The admitted coface, as the stage type of the admitted completion with the apex. -/
noncomputable abbrev apexDU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) : StageType.{u} α 3 :=
  apexOf (isLegalBelowFullGrade_admittedBy hA) (isLawful_qT hA hα hv hst) (atStage_qT hA hv hst)
    (Nat.succ_pos 2)

/-- **The key step**, for an admission: let `ℓ` be a lawful labelling of the admitted coface
agreeing with it on the context face and capped at a cutoff `δ > ⊥`.  If every lawful labelling of
the admitted completion with the labels of the input on the context copy, agreeing with
`(⊤, ⊥, ⊤, ⊤, v)` on the donor copy capped at `δ`, has the donor's `o'` and `r'` of
`(⊤, ⊥, ⊤, ⊤, v)` (`hdet`), then `ℓ` agrees with the coface on the donor face: at `y'` by the
context face, at `e'` by the cap, at `z'` by lawfulness (`z = y`), at `o'` and `r'` by `hdet`. -/
theorem key_DU (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) (hvα : AtStage α v) {δ : Label.{u}}
    (hδ : ⊥ < δ)
    (hdet : ∀ q : Fin (admittedBy α Adm).card → Label.{u}, (admittedBy α Adm).rows.IsLawful q →
      (∀ z, q (oL Adm z) = lab ⊤ ⊤ ⊤ z) → (∀ z, min (q (oR Adm z)) δ = min (lab ⊤ ⊤ v z) δ) →
      q (oR Adm 3) = lab ⊤ ⊤ v 3 ∧ q (oR Adm 4) = lab ⊤ ⊤ v 4)
    (ℓ : Fin ((admittedBy α Adm).card + 1) → Label.{u})
    (hl : (apexDU hA hst hα hv).rows.IsLawful ℓ)
    (hleft : ∀ x ∈ (apexDU hA hst hα hv).toScheme.visibleCells Fin.castSuccEmb,
      ℓ x = (apexDU hA hst hα hv).label x)
    (hag : ∀ x, min (ℓ x) δ = min ((apexDU hA hst hα hv).label x) δ) :
    ∀ y ∈ (apexDU hA hst hα hv).toScheme.visibleCells (extendByLast Fin.castSuccEmb),
      ℓ y = (apexDU hA hst hα hv).label y := by
  have hlab (x : Fin (admittedBy α Adm).card) :
      (apexDU hA hst hα hv).label (Fin.castSucc x) = qT hA hv hst x :=
    apexOf_label_castSucc (isLegalBelowFullGrade_admittedBy hA) (isLawful_qT hA hα hv hst)
      (atStage_qT hA hv hst) (Nat.succ_pos 2) x
  have hL (z : Fin 5) : ℓ (Fin.castSucc (oL Adm z)) = lab ⊤ ⊤ ⊤ z := by
    have hoL : oL (α := α) Adm z ∈ (admittedBy α Adm).visibleCells Fin.castSuccEmb := by
      refine Scheme.mem_visibleCells.mpr fun x hx ↦ ?_
      have hx' : x ∈ (cells.scope z).map (Coatom.left 1) := by
        rw [← scope_oL Adm z]; exact hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp hx'
      exact ⟨y, rfl⟩
    have hmem := apexOf_castSucc_mem_visibleCells (isLegalBelowFullGrade_admittedBy hA)
      (isLawful_qT hA hα hv hst) (atStage_qT hA hv hst) (Nat.succ_pos 2) hoL
    exact ((hleft _ hmem).trans (hlab (oL Adm z))).trans (qT_lc hA hv hst z)
  have hR (z : Fin 5) : (apexDU hA hst hα hv).label (Fin.castSucc (oR Adm z)) = lab ⊤ ⊤ v z := by
    rw [hlab, qT_rc hA hv hvα hst]
  have hl'' : (admittedBy α Adm).rows.IsLawful (ℓ ∘ Fin.castSucc) :=
    isLawful_castSucc_addApex (t := ofLegalBelow (admittedBy α Adm)
      (isLegalBelowFullGrade_admittedBy hA) (qT hA hv hst) (isLawful_qT hA hα hv hst)
      (atStage_qT hA hv hst)) (isLegalBelowFullGrade_admittedBy hA) (Nat.succ_pos 2) hl
  have hcap (z : Fin 5) : min (ℓ (Fin.castSucc (oR Adm z))) δ = min (lab ⊤ ⊤ v z) δ :=
    (hag (Fin.castSucc (oR Adm z))).trans (congrArg (fun t ↦ min t δ) (hR z))
  obtain ⟨ho', hr'⟩ := hdet (ℓ ∘ Fin.castSucc) hl'' hL hcap
  have he' : ℓ (Fin.castSucc (oR Adm 1)) = ⊥ := by
    have e := hcap 1
    change min (ℓ (Fin.castSucc (oR Adm 1))) δ = min ⊥ δ at e
    rw [min_bot_left] at e
    rcases min_eq_bot.mp e with h | h
    · exact h
    · exact absurd h hδ.ne'
  have h0 : oR (α := α) Adm 0 = oL Adm 0 := by rw [oR, oL, lc_zero]
  have hz' : ℓ (Fin.castSucc (oR Adm 2)) = ⊤ := by
    have hlow := Scheme.isLawful_comp_castAdd (S := lowerT α) (k := 2)
      (M := ((lowerT α).admittedCatalogue 2 (AdmBy α Adm)).card)
      (r := fun i ↦ (lowerT α).fieldRowOn 2 ((lowerT α).admittedCatalogue 2 (AdmBy α Adm))
        (Scheme.entryOn _ i)) (h := (I α).not_univ_two_le_doubledLower (hLR α)) hl''
    obtain ⟨hde, -, -⟩ := eq_lab_of_isLawful (isLawful_donT (hlow.isLawfulBelow pairR))
    have h2 := congrFun hde 2
    change ℓ (Fin.castSucc (oR Adm 2)) = ℓ (Fin.castSucc (oR Adm 0)) at h2
    rw [h2, h0, hL]
    rfl
  intro y hy
  have hone : (1 : Fin 3) ∉ Set.range (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) := by
    rintro ⟨i, hi⟩
    revert hi
    revert i
    decide
  obtain ⟨x, hx, rfl⟩ := exists_castSucc_of_mem_visibleCells (isLegalBelowFullGrade_admittedBy hA)
    (isLawful_qT hA hα hv hst) (atStage_qT hA hv hst) (Nat.succ_pos 2) ⟨1, hone⟩ hy
  have hx0 := Scheme.mem_visibleCells.mp hx
  induction x using Fin.addCases with
  | right i =>
    have h1 : (admittedBy α Adm).toCellScheme.scope (Fin.natAdd _ i) = univ :=
      Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i
    exact absurd (hx0 (mem_coe.mpr (h1 ▸ mem_univ 1))) hone
  | left e =>
    have h1 : (admittedBy α Adm).toCellScheme.scope (Fin.castAdd _ e) =
        (lowerT α).toCellScheme.scope e :=
      Scheme.appendFullCellsScheme_scope_castAdd _ _ _ e
    have hsub : ((lowerT α).toCellScheme.scope e : Set (Fin 3)) ⊆
        Set.range (extendByLast (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) :=
      (congrArg (fun s : Finset (Fin 3) ↦ (s : Set (Fin 3))) h1).symm.subset.trans hx0
    have he : e ∈ (lowerT α).toCellScheme.below pairR := by
      refine (CellScheme.mem_below _).mpr ⟨fun p hp ↦ ?_, grade_lowerT_le e⟩
      have hp2 : p ∈ (lowerT α).toCellScheme.scope e := hp
      have hp' := hsub (mem_coe.mpr hp2)
      refine mem_erase.mpr ⟨fun h ↦ hone (by subst h; exact hp'), mem_univ _⟩
    obtain ⟨c, rfl⟩ := exists_right_of_mem_below he
    change ℓ (Fin.castSucc (oR Adm c)) = _
    refine Eq.trans ?_ (hR c).symm
    fin_cases c
    · change ℓ (Fin.castSucc (oR Adm 0)) = lab ⊤ ⊤ v 0
      rw [h0, hL]; rfl
    · exact he'
    · exact hz'
    · exact ho'
    · exact hr'

/-- **Cutoff determination at the seed, for an admission**: from the determination of `o'` and `r'`
in the admitted completion (`hdet`), the donor `(⊤, ⊥, ⊤, ⊤, v)` is determined over the input along
the root `{0}` within the receiving family of the admitted coface at `δ > ⊥`. -/
theorem isDeterminedWithin_DU_of (hA : IsLowAdmission Adm) (hst : Adm (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v))
    (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v) (hvα : AtStage α v) {δ : Label.{u}}
    (hδ : ⊥ < δ)
    (hdet : ∀ q : Fin (admittedBy α Adm).card → Label.{u}, (admittedBy α Adm).rows.IsLawful q →
      (∀ z, q (oL Adm z) = lab ⊤ ⊤ ⊤ z) → (∀ z, min (q (oR Adm z)) δ = min (lab ⊤ ⊤ v z) δ) →
      q (oR Adm 3) = lab ⊤ ⊤ v 3 ∧ q (oR Adm 4) = lab ⊤ ⊤ v 4) :
    IsDeterminedWithin (receivingFamily (DU hA hst hα hv) δ) (T α) Fin.castSuccEmb
      (Utop hv hvα) :=
  isDeterminedWithin_apexOf (isLegalBelowFullGrade_admittedBy hA) (isLawful_qT hA hα hv hst)
    (atStage_qT hA hv hst) (Nat.succ_pos 2) (restrictFace_DU hA hst hα hv hvα).1
    (restrictFace_DU hA hst hα hv hvα).2 (key_DU hA hst hα hv hvα hδ hdet)

/-- **Cutoff determination at the twisted seed** (the first at a donor other than the context
with a new top not forced by a root top).  At a stage that is zero or a limit, with the donor
`TwistedDonor.Utop` (labels `(⊤, ⊥, ⊤, ⊤, v)`, `v` below `⊤`) and every cutoff `δ` above `v`, every
member of the receiving family of the LOW-admitted coface (the owner-as-partner admission) at `δ`
with face the input `T α` has face the donor along the root `{0}` followed by the new point:
`r'` is `v` by the cap, and `o'` is `⊤` by `MixedSeed.eq_top_of_admittedT`. -/
theorem isDeterminedWithin_DU (hα : Order.IsSuccPrelimit α) (hv : IsSelfVisible 2 v)
    (hvα : AtStage α v) (hvt : v ≠ ⊤) {δ : Label.{u}} (hvδ : v < δ) :
    IsDeterminedWithin (receivingFamily (DU isLowAdmission_lowVia (lowVia_Utop v) hα hv) δ) (T α)
      Fin.castSuccEmb (Utop hv hvα) := by
  refine isDeterminedWithin_DU_of isLowAdmission_lowVia (lowVia_Utop v) hα hv hvα
    (bot_le.trans_lt hvδ) fun q hq hqL hqc ↦ ?_
  have hr' : q (oR LowVia 4) = v := Label.eq_of_min_eq_of_lt (hqc 4).symm hvδ
  refine ⟨?_, hr'⟩
  exact eq_top_of_admittedT (hq.isLawfulBelow _) (hqL 3)
    (by rw [hr']; exact lt_top_iff_ne_top.mpr hvt)

/-- A permitted cutoff above a label below a limit stage. -/
theorem exists_permittedCutoff_gt (hα : Order.IsSuccLimit α) {w : Label.{u}}
    (hw : w < (α : Label.{u})) : ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧ w < δ := by
  induction w using WithBot.recBotCoe with
  | bot =>
    refine ⟨((0 : Ordinal.{u}) : Label.{u}), isPermittedCutoff_coe.mpr hα.bot_lt,
      WithBot.bot_lt_coe _⟩
  | coe w =>
    induction w using WithTop.recTopCoe with
    | top => exact absurd hw (not_lt.mpr le_top)
    | coe o =>
      have ho : o < α := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hw)
      obtain ⟨c, hoc, hcα, -⟩ := exists_lt_lt_isSelfVisible hα.isSuccPrelimit ho 0
      exact ⟨(c : Label.{u}), isPermittedCutoff_coe.mpr hcα,
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hoc)⟩

/-- **The coatom form of cutoff determination at the twisted seed.**  At a limit stage, the input
`T α` is a source-gap context of grade `2` along the root `{0}` (`Fin.castSuccEmb`), the twisted
donor `TwistedDonor.Utop` (labels `(⊤, ⊥, ⊤, ⊤, v)`, `v` below `⊤`) is a legal coface of the coatom
face of top grade at most `2`, and the LOW-admitted coface `MixedSeed.DU` with a permitted cutoff
above `v` determines the donor: the clause of `Realization.CoatomCutoffDetermination` for the
source-gap contexts at this input (root `g = id`, `tb = d` the donor). -/
theorem coatomCutoffDetermination_U (hα : Order.IsSuccLimit α) (hv : IsSelfVisible 2 v)
    (hvα : AtStage α v) (hvt : v ≠ ⊤) :
    (T α).IsSourceGapContext 2 Fin.castSuccEmb ∧ (Utop hv hvα).topGrade ≤ 2 ∧
    ∃ D' ∈ (T α).cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some (Utop hv hvα) ∧
      ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
        IsDeterminedWithin (receivingFamily D' δ) (T α) Fin.castSuccEmb (Utop hv hvα) := by
  have hvlt : v < (α : Label.{u}) := hvα.resolve_right hvt
  obtain ⟨δ, hδ, hvδ⟩ := exists_permittedCutoff_gt hα hvlt
  exact ⟨⟨1, cellT α 3, cellT α 4, isSourceGapContextAt_T α⟩,
    topGrade_le_iff.mpr fun d _ ↦ (Utop hv hvα).grade_le d,
    DU isLowAdmission_lowVia (lowVia_Utop v) hα.isSuccPrelimit hv,
    mem_cofaces_DU isLowAdmission_lowVia (lowVia_Utop v) hα.isSuccPrelimit hv hvα,
    (restrictFace_DU isLowAdmission_lowVia (lowVia_Utop v) hα.isSuccPrelimit hv hvα).2, δ, hδ,
    isDeterminedWithin_DU hα.isSuccPrelimit hv hvα hvt hvδ⟩

/-! ### The self donor -/

/-- The twisted donor with `v = ⊤` is the input. -/
theorem utop_top_eq_T : Utop (α := α) (isSelfVisible_top 2) (Or.inr rfl) = T α :=
  StageType.ext rfl fun i j hij ↦ by
    obtain rfl : i = j := Fin.ext hij
    rfl

/-- **Cutoff determination at the self seed**: at a stage that is zero or a limit and every cutoff
`δ > ⊥`, the input `T α` is determined over itself along the root `{0}` within the receiving family
of the coface admitted by the self-seed clause `SeparationObstruction.LowViaSelf`: `o'` and `r'`
are `⊤` by `MixedSeed.eq_top_of_admittedSelf` (`e'` is `⊥`, below `⊤ = o`). -/
theorem isDeterminedWithin_DS (hα : Order.IsSuccPrelimit α) {δ : Label.{u}} (hδ : ⊥ < δ) :
    IsDeterminedWithin (receivingFamily (DU isLowAdmission_lowViaSelf lowViaSelf_T hα
      (isSelfVisible_top 2)) δ) (T α) Fin.castSuccEmb (T α) := by
  rw [← utop_top_eq_T]
  refine isDeterminedWithin_DU_of isLowAdmission_lowViaSelf lowViaSelf_T hα (isSelfVisible_top 2)
    (Or.inr rfl) hδ fun q hq hqL _ ↦ ?_
  obtain ⟨-, h3, h4⟩ := eq_top_of_admittedSelf (hq.isLawfulBelow _) (hqL 3)
  exact ⟨h3, h4⟩

/-- **The coatom form of cutoff determination at the self seed.**  At a limit stage, the input
`T α` is a source-gap context of grade `2` along the root `{0}`, a legal coface of its coatom face
of top grade at most `2`, and the coface admitted by the self-seed clause with a permitted cutoff
determines it: the clause of `Realization.CoatomCutoffDetermination` for the source-gap contexts at
this input with the donor the input itself. -/
theorem coatomCutoffDetermination_T (hα : Order.IsSuccLimit α) :
    (T α).IsSourceGapContext 2 Fin.castSuccEmb ∧ (T α).topGrade ≤ 2 ∧
    ∃ D' ∈ (T α).cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some (T α) ∧
      ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
        IsDeterminedWithin (receivingFamily D' δ) (T α) Fin.castSuccEmb (T α) := by
  obtain ⟨δ, hδ, hδ0⟩ := exists_permittedCutoff_gt hα (w := ⊥) (WithBot.bot_lt_coe _)
  have hface := (restrictFace_DU isLowAdmission_lowViaSelf lowViaSelf_T hα.isSuccPrelimit
    (isSelfVisible_top 2) (Or.inr rfl)).2
  rw [utop_top_eq_T] at hface
  exact ⟨⟨1, cellT α 3, cellT α 4, isSourceGapContextAt_T α⟩,
    topGrade_le_iff.mpr fun d _ ↦ (T α).grade_le d,
    DU isLowAdmission_lowViaSelf lowViaSelf_T hα.isSuccPrelimit (isSelfVisible_top 2),
    mem_cofaces_DU isLowAdmission_lowViaSelf lowViaSelf_T hα.isSuccPrelimit
      (isSelfVisible_top 2) (Or.inr rfl), hface, δ, hδ,
    isDeterminedWithin_DS hα.isSuccPrelimit hδ0⟩

end MixedSeed

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapOwnerPartnerObstruction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapLowProvision
-- import VaughtConjecture.Continuation.SourceGapTwistedEntry

/-!
# The owner as the partner of the LOW clause fails at a legal source-gap context

Roadmap, Layer 3 ((R2) of the table of 3.4); the arity-one LOW-admitted completion of
`VaughtConjecture.Continuation.SourceGapAdmittedSeed` and the lift provisions of
`VaughtConjecture.Continuation.SourceGapLowProvision`.

At the input `SeparationObstruction.T α` the LOW clause with the owner `o` as the partner
(`SeparationObstruction.LowVia`: if `max e' r' < o` then `o ≤ z'` and `o ≤ o'`) has both lift
provisions at every cap.  The provision from the context coatom uses that the row of the owner
reads the root `y` and the owner `o` alike, so `o ≤ y` in every lawful labelling of the context:
then the donor's tops, which the root bounds from below, can be raised to `o`.

**The input** (`OwnerPartner.t2`).  The scheme of `T` with one entry changed: the owner `o` reads
itself at `ω·2 + 2` (above its reading `ω + 2` of `y`, `z`).

| cell     | scope    | grade | row                                                    | label |
|----------|----------|-------|--------------------------------------------------------|-------|
| 0 (`y`)  | `{0}`    | 1     | `y ↦ 2`                                                | `⊤`   |
| 1 (`e`)  | `{1}`    | 1     | `⊥`                                                    | `⊥`   |
| 2 (`z`)  | `univ`   | 1     | `y ↦ 2`, `z ↦ 2`                                       | `⊤`   |
| 3 (`o`)  | `univ`   | 2     | `y ↦ ω + 2`, `z ↦ ω + 2`, `o ↦ ω·2 + 2`, `r ↦ 2`       | `⊤`   |
| 4 (`r`)  | `univ`   | 2     | `y ↦ 2`, `z ↦ 2`, `o ↦ 2`, `r ↦ ω + 2`                 | `⊤`   |

It is legal (`OwnerPartner.isLegal_t2`), a source-gap context of grade `2` along the root `{0}`
with owner `o` and lost top `r` (`OwnerPartner.isSourceGapContextAt_t2`; the gaps are
`2 < ω·2 + 2` at the owner and `2 < ω + 2` at `y`), and its face on the root is that of `T`
(`OwnerPartner.restrictFace_t2`), so the twisted donor `TwistedDonor.Utop`, labelled
`(⊤, ⊥, ⊤, ⊤, v)`, is a legal donor over the same root.

**The violation** (`OwnerPartner.not_capProvision_context`).  For `v < h < ⊤`, `h` self-visible
at `2`: the state (the labels of `t2`, the labels of the donor) is admitted, and `(h, ⊥, h, ⊤, h)`
is lawful on the context and agrees with its labels capped at `h`; but no lawful donor face with
root `h` agreeing with the donor capped at `h` is admitted with it: such a face has `o' ≤ y' = h`
and `r' = v`, so its designated cells below the top are below `⊤ = o` and the clause asks
`⊤ ≤ o'`.  So the provision from the context coatom of the owner-as-partner clause is false at a
legal two-point source-gap context with a legal donor: the hypothesis `o ≤ y` (on every lawful
labelling of the context) cannot be dropped from the owner-as-partner design.

**The frontier alone serves** (`OwnerPartner.exists_frontier_context`, feasibility at this input
only): the donor face `(h, ⊥, h, h, v)` is lawful, has root `h`, agrees with the donor capped at
`h`, and its designated tops are at least the frontier `min o (visibilityReplace 2 2 r) = h`.  The
universal arity-one design therefore needs the plan's LOW clause with the frontier and a separate
cutoff field, not the owner's value as the field.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

namespace Scheme

/-- **Restrictions of schemes with the same cells** agree when the rows agree at the visible
cells. -/
theorem comap_mk_eq {k n m : ℕ} {D : CellScheme (Fin k) (Fin n)} {R R' : D.Rows.{u}}
    (f : Fin m ↪ Fin n)
    (h : ∀ s (t : D.below (D.gradedIndex s)),
      s ∈ (⟨k, D, R⟩ : Scheme.{u} n).visibleCells f → R.row s t = R'.row s t) :
    (⟨k, D, R⟩ : Scheme.{u} n).comap f = (⟨k, D, R'⟩ : Scheme.{u} n).comap f := by
  refine Scheme.ext rfl rfl rfl (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) fun s s' t t' hs ht ↦ ?_
  · obtain rfl := Fin.ext hij
    rfl
  · obtain rfl := Fin.ext hij
    rfl
  · obtain rfl := Fin.ext hs
    obtain rfl : t = t' := Subtype.ext (Fin.ext ht)
    exact h _ _ (Scheme.cellMap_mem _ _ s)

/-- Schemes with the same cells have the same cell maps. -/
theorem cellMap_mk_eq {k n m : ℕ} {D : CellScheme (Fin k) (Fin n)} {R R' : D.Rows.{u}}
    (f : Fin m ↪ Fin n) (i : Fin ((⟨k, D, R⟩ : Scheme.{u} n).comap f).card) :
    (⟨k, D, R⟩ : Scheme.{u} n).cellMap f i = (⟨k, D, R'⟩ : Scheme.{u} n).cellMap f i :=
  rfl

end Scheme

namespace OwnerPartner

open Finset Label CellScheme StageType SeparationObstruction
open SeparatedInstance (omegaAddTwo)
open scoped Ordinal

/-! ### A three-valued shifter -/

theorem isSuccPrelimit_omega0_mul_two : Order.IsSuccPrelimit ((ω : Ordinal.{u}) * 2) :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr (dvd_mul_right _ _)

/-- The label `ω·2 + 2`, the high row value. -/
noncomputable abbrev high : Label.{u} :=
  ((ω * 2 + ((2 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u})

theorem omegaAddTwo_lt_omega0_mul_two :
    omegaAddTwo.{u} < (((ω : Ordinal.{u}) * 2 : Ordinal.{u}) : Label.{u}) := by
  refine WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ?_)
  rw [Ordinal.mul_two]
  exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 2)

theorem not_high_lt : ¬ high.{u} < (((ω : Ordinal.{u}) * 2 : Ordinal.{u}) : Label.{u}) :=
  fun h ↦ (not_lt.mpr le_self_add) (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp h))

theorem coe_omega0_le_omegaAddTwo : ((ω : Ordinal.{u}) : Label.{u}) ≤ omegaAddTwo.{u} :=
  not_lt.mp not_omegaAddTwo_lt'

theorem omegaAddTwo_lt_high : omegaAddTwo.{u} < high.{u} :=
  omegaAddTwo_lt_omega0_mul_two.trans_le (not_lt.mp not_high_lt)

theorem isSelfVisible_high : IsSelfVisible 2 high.{u} :=
  isSelfVisible_coe_add isSuccPrelimit_omega0_mul_two le_rfl

/-- The shifter sending `⊥` to `⊥`, every other label below `ω` to `a`, every label in `[ω, ω·2)`
to `b`, and every label at least `ω·2` to `c`. -/
noncomputable def threeLevel (a b c x : Label.{u}) : Label.{u} :=
  if x < ((ω : Ordinal.{u}) : Label.{u}) then (if x = ⊥ then ⊥ else a)
  else if x < (((ω : Ordinal.{u}) * 2 : Ordinal.{u}) : Label.{u}) then b else c

/-- **The three-valued shifter is a witness** with the step suppressor at `K`, for `a ≤ b ≤ c`
self-visible at `K`. -/
theorem isWitness_threeLevel_step (K : ℕ) {a b c : Label.{u}} (ha : IsSelfVisible K a)
    (hb : IsSelfVisible K b) (hc : IsSelfVisible K c) (hab : a ≤ b) (hbc : b ≤ c) :
    IsWitness (stepSuppressor K) (threeLevel a b c) where
  antitone := (IsWitness.id_step K).antitone
  isSelfVisible := (IsWitness.id_step K).isSelfVisible
  map_bot := by simp [threeLevel, WithBot.bot_lt_coe]
  monotone := by
    intro x y hxy
    simp only [threeLevel]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
      first
      | exact bot_le
      | exact le_rfl
      | exact hab
      | exact hbc
      | exact hab.trans hbc
      | exact absurd (hxy.trans_lt ‹_›) ‹_›
      | (subst_vars; exact absurd (le_bot_iff.mp hxy) ‹_›)
  visibilityReplace_comm x k hx i hi := by
    have hinv : threeLevel a b c (visibilityReplace k i x) = threeLevel a b c x := by
      simp only [threeLevel,
        Label.visibilityReplace_lt_iff Ordinal.isSuccLimit_omega0.isSuccPrelimit,
        Label.visibilityReplace_lt_iff isSuccPrelimit_omega0_mul_two,
        visibilityReplace_eq_bot_iff]
    rw [hinv]
    have hsv : IsSelfVisible K (threeLevel a b c x) := by
      simp only [threeLevel]
      split_ifs
      exacts [isSelfVisible_bot _, ha, hb, hc]
    by_cases hk : k ≤ K
    · exact ((hsv.mono hk).visibilityReplace_eq i).symm
    · rw [stepSuppressor_of_lt (by omega), le_bot_iff] at hx
      rw [hx, visibilityReplace_bot]

/-- Rows of grade at most `K` with values `⊥`, `2`, `ω + 2`, `ω·2 + 2` transform to sections with
values `⊥`, `a`, `b`, `c` at the same cells. -/
theorem transformsTo_threeLevel_step {E : Type*} {grade : E → ℕ} {K : ℕ}
    (hg : ∀ d, grade d ≤ K) {r t : E → Label.{u}} {a b c : Label.{u}} (ha : IsSelfVisible K a)
    (hb : IsSelfVisible K b) (hc : IsSelfVisible K c) (hab : a ≤ b) (hbc : b ≤ c)
    (h : ∀ d, (r d = ⊥ ∧ t d = ⊥) ∨ (r d = low ∧ t d = a) ∨ (r d = omegaAddTwo ∧ t d = b) ∨
      (r d = high ∧ t d = c)) :
    TransformsTo grade r t :=
  ⟨_, _, isWitness_threeLevel_step K ha hb hc hab hbc, fun d ↦ by
    rw [stepSuppressor_of_le (hg d), min_top_right]
    rcases h d with ⟨hr, ht⟩ | ⟨hr, ht⟩ | ⟨hr, ht⟩ | ⟨hr, ht⟩ <;> rw [hr, ht, threeLevel]
    · simp [WithBot.bot_lt_coe]
    · rw [ite_eq_left low_lt_coe_omega0, ite_eq_right (by simp [low])]
    · rw [ite_eq_right not_omegaAddTwo_lt', ite_eq_left omegaAddTwo_lt_omega0_mul_two]
    · rw [ite_eq_right (fun h ↦ not_omegaAddTwo_lt'
        (omegaAddTwo_lt_high.trans h)), ite_eq_right not_high_lt]⟩

/-! ### The input -/

/-- The rows: those of `SeparationObstruction.S`, except that `o` reads itself at `ω·2 + 2`. -/
noncomputable def rowValue2 : Fin 5 → Fin 5 → Label.{u} :=
  ![![low, ⊥, low, ⊥, ⊥], fun _ ↦ ⊥, ![low, ⊥, low, ⊥, ⊥],
    ![omegaAddTwo, ⊥, omegaAddTwo, high, low], ![low, ⊥, low, low, omegaAddTwo]]

/-- The scheme on two points, with the cells of `SeparationObstruction.S`. -/
noncomputable abbrev S2 : Scheme.{u} 2 := ⟨5, cells, ⟨fun s d ↦ rowValue2 s d.1⟩⟩

/-- **Lawful sections**: `(v, ⊥, v, w, s)` is lawful when `v` is self-visible at `1`, `w`, `s` and
`min v w` at `2`, `min s w ≤ min v w`, and `min v s = min w s`. -/
theorem isLawful_lab2 {v w s : Label.{u}} (hv : IsSelfVisible 1 v) (hw : IsSelfVisible 2 w)
    (hs : IsSelfVisible 2 s) (hvw : IsSelfVisible 2 (min v w)) (hsw : min s w ≤ min v w)
    (hvs : min v s = min w s) :
    S2.{u}.rows.IsLawful (lab v w s) where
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
      fin_cases d <;> first | exact absurd hd' (by decide) | simp [lab, rowValue2]
    · convert TransformsTo.bot _ _ using 1
      funext d
      -- the transformed section at the dead cell `e`
      change min _ (lab v w s 1) = ⊥
      simp [lab]
    · -- `z`: the row reads `y`, `z` at `2`; the section is `v` there
      refine transformsTo_twoLevel_step (K := 1) (fun d ↦ hg 2 d) hv hv le_rfl fun ⟨d, hd⟩ ↦ ?_
      have hd' : cells.gradedIndex d ≤ cells.gradedIndex 2 := hd
      fin_cases d <;> first | exact absurd hd' (by decide) | simp [lab, rowValue2]
    · -- `o`: the section capped at `w` is `min v w` at `y`, `z`, `w` at `o`, `min s w` at `r`
      refine transformsTo_threeLevel_step (K := 2) (fun d ↦ hg 3 d) (hs.min hw) hvw hw hsw
        (min_le_right _ _) fun ⟨d, hd⟩ ↦ ?_
      fin_cases d <;> simp [lab, rowValue2]
    · -- `r`: the section capped at `s` is `min w s` at `y`, `z`, `o` and `s` at `r`
      refine transformsTo_twoLevel_step (K := 2) (fun d ↦ hg 4 d) (hw.min hs) hs
        (min_le_right _ _) fun ⟨d, hd⟩ ↦ ?_
      fin_cases d <;> simp [lab, rowValue2, hvs]
  availability c t hct hg := by
    have key : ∀ c t : Fin 5, cells.scope c ⊆ cells.scope t → cells.grade c = cells.grade t →
        cells.gradedIndex c = cells.gradedIndex t ∨ (t = 2 ∧ (c = 0 ∨ c = 1)) := by decide
    rcases key c t hct hg with h | ⟨rfl, rfl | rfl⟩
    · exact ⟨c, h, le_rfl⟩
    · exact ⟨2, rfl, le_rfl⟩
    · exact ⟨2, rfl, bot_le⟩

/-- A lawful section gives lawful labellings below every pair. -/
private theorem isLawfulBelow_of_isLawful {w : Fin 5 → Label.{u}} (h : S2.{u}.rows.IsLawful w)
    (X : Finset (Fin 2) × ℕ) : S2.{u}.rows.IsLawfulBelow X (fun d ↦ w d) :=
  CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun d _ ↦ h.orderly d, fun s _ ↦ h.locality s, fun s t _ hst hg ↦ h.availability s t hst hg⟩

/-- A section below `X`, extended by `⊥`, is lawful below `X`. -/
private theorem isLawfulBelow_extendBot {X : Finset (Fin 2) × ℕ} {q : cells.below X → Label.{u}}
    (hq : S2.{u}.rows.IsLawfulBelow X q) :
    S2.{u}.rows.IsLawfulBelow X (fun d ↦ CellScheme.Rows.extendBot X q d) := by
  convert hq using 1
  funext d
  exact CellScheme.Rows.extendBot_of_mem q d.2

/-- **Lawful sections below `(univ, 1)`**, necessary conditions: `e` is `⊥` and `z` equals `y`. -/
private theorem conditions_univ_one {w : Fin 5 → Label.{u}}
    (hq : S2.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun d ↦ w d)) :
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
    S2.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨hq1, hq02⟩ := conditions_univ_one (isLawfulBelow_extendBot hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have m0 : cells.gradedIndex 0 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  set v := p ⟨0, m0⟩
  have hv : IsSelfVisible 1 v := hp.orderly ⟨0, m0⟩
  have hc0 : min (wq 0) c = min v c := by
    have := hpq ⟨0, m0⟩; rwa [hqw] at this
  refine ⟨fun d ↦ lab v ⊥ ⊥ d, isLawfulBelow_of_isLawful
    (isLawful_lab2 hv (isSelfVisible_bot _) (isSelfVisible_bot _) (by simp)
      (by simp) (by simp)) _,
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
    S2.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦
    ⟨q, hq, fun _ ↦ rfl, fun ⟨d, hd⟩ ↦ ?_⟩
  have hd' : cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) := hd
  have key : ∀ d : Fin 5, cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) → d = 1 := by
    decide
  obtain rfl := key d hd'
  have hq1 := (conditions_univ_one (isLawfulBelow_extendBot hq)).1
  rw [CellScheme.Rows.extendBot_of_mem q
    (show cells.gradedIndex 1 ≤ ((univ : Finset (Fin 2)), 1) by decide)] at hq1
  have hp1 : p ⟨1, hd⟩ = ⊥ := by
    have := (hp.locality ⟨1, hd⟩).eq_bot (d := ⟨⟨1, hd⟩,
      le_refl ((S2.{u}.toCellScheme.reindex Subtype.val).gradedIndex ⟨1, hd⟩)⟩) rfl
    simpa using this
  rw [hp1]
  exact hq1

/-- **The scheme is legal.** -/
theorem isLegal_S2 : S2.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ by
    have key : ∀ d : Fin 5, cells.scope d ∈ cells.faces ∧ 0 < cells.grade d ∧
        cells.grade d ≤ #(cells.scope d) := by decide
    exact key d⟩⟩
  isCoded s t := by
    have key : ∀ s d : Fin 5, rowValue2.{u} s d = ⊥ ∨ rowValue2.{u} s d = low ∨
        rowValue2.{u} s d = omegaAddTwo ∨ rowValue2.{u} s d = high := by
      intro s d
      fin_cases s <;> fin_cases d <;> simp [rowValue2]
    -- the rows of `S2` are `rowValue2`
    change rowValue2 s t.1 < _
    rcases key s t.1 with h | h | h | h <;> rw [h]
    · exact WithBot.bot_lt_coe _
    · exact natCast_label_lt_omega0_sq 2
    · exact lt_omega0_sq_iff.mpr (.inr ⟨1, 2, by simp [omegaAddTwo]⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨2, 2, by simp [high]⟩)
  isConsistent c := by
    have key : ∀ c : Fin 5, c = 1 ∨ ∃ v w s' : Label.{u},
        (∀ d, rowValue2 c d = lab v w s' d) ∧ S2.{u}.rows.IsLawful (lab v w s') := by
      have hl0 := isLawful_lab2 (v := low.{u}) (w := ⊥) (s := ⊥)
        (isSelfVisible_low.mono (by omega)) (isSelfVisible_bot _) (isSelfVisible_bot _)
        (by simp) (by simp) (by simp)
      intro c
      fin_cases c
      · exact .inr ⟨low, ⊥, ⊥, fun d ↦ by fin_cases d <;> rfl, hl0⟩
      · exact .inl rfl
      · exact .inr ⟨low, ⊥, ⊥, fun d ↦ by fin_cases d <;> rfl, hl0⟩
      · refine .inr ⟨omegaAddTwo, high, low, fun d ↦ by fin_cases d <;> rfl,
          isLawful_lab2 (isSelfVisible_omegaAddTwo_two.mono (by omega)) isSelfVisible_high
            isSelfVisible_low ?_ ?_ ?_⟩
        · rw [min_eq_left omegaAddTwo_lt_high.le]
          exact isSelfVisible_omegaAddTwo_two
        · rw [min_eq_left (low_lt_omegaAddTwo.trans omegaAddTwo_lt_high).le,
            min_eq_left omegaAddTwo_lt_high.le]
          exact low_lt_omegaAddTwo.le
        · rw [min_eq_right low_lt_omegaAddTwo.le,
            min_eq_right (low_lt_omegaAddTwo.trans omegaAddTwo_lt_high).le]
      · exact .inr ⟨low, low, omegaAddTwo, fun d ↦ by fin_cases d <;> rfl,
          isLawful_lab2 (isSelfVisible_low.mono (by omega)) isSelfVisible_low
            isSelfVisible_omegaAddTwo_two (by rw [min_self]; exact isSelfVisible_low)
            (by rw [min_self]; exact min_le_right _ _) rfl⟩
    -- consistency at `c` is lawfulness of its row below its graded index
    change S2.{u}.rows.IsLawfulBelow (cells.gradedIndex c) (S2.{u}.rows.row c)
    rcases key c with hc | ⟨v, w, s', he, hl⟩
    · have : S2.{u}.rows.row c = fun _ ↦ ⊥ := by
        funext d
        -- the row of `c` is `rowValue2 c`
        change rowValue2 c d.1 = ⊥
        have h1 : ∀ c' : Fin 5, c' = 1 → ∀ d', rowValue2.{u} c' d' = ⊥ := by
          rintro c' rfl d'
          rfl
        exact h1 c hc d.1
      rw [this]
      exact CellScheme.Rows.isLawfulBelow_const_bot _
    · have : S2.{u}.rows.row c = fun d ↦ lab v w s' d.1 := funext fun d ↦ he d.1
      rw [this]
      exact isLawfulBelow_of_isLawful hl _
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

/-- **The input**: the scheme `S2` labelled `⊤` at `y`, `z`, `o`, `r` and `⊥` at the dead cell. -/
noncomputable def t2 (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S2
  label := lab ⊤ ⊤ ⊤
  isWellFormed := isLegal_S2.isWellFormed
  isCoded := isLegal_S2.isCoded
  isLawful := isLawful_lab2 (isSelfVisible_top 1) (isSelfVisible_top 2) (isSelfVisible_top 2)
    (by simp) le_rfl rfl
  atStage d := by fin_cases d <;> simp [lab]

/-- The cells of the input, by their index. -/
abbrev cellt2 (α : Ordinal.{u}) (i : Fin 5) : Fin (t2 α).card := i

/-- **The input is legal.** -/
theorem isLegal_t2 (α : Ordinal.{u}) : (t2 α).IsLegal := isLegal_S2

/-- **The input is a source-gap context** of grade `2` along the root `{0}`, with lost point `1`,
owner `o` and lost top `r`: the row of `o` reads `r` at `2`, and `o` at `ω·2 + 2` and `y` at
`ω + 2`. -/
theorem isSourceGapContextAt_t2 (α : Ordinal.{u}) :
    (t2 α).IsSourceGapContextAt 2 (Fin.castSuccEmb : Fin 1 ↪ Fin 2) 1 (cellt2 α 3)
      (cellt2 α 4) where
  notMem_range := fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi
  topGrade_eq := le_antisymm (topGrade_le_iff.mpr fun d _ ↦ (t2 α).grade_le d)
    (grade_le_topGrade (t := t2 α) (d := cellt2 α 3) rfl :)
  scope_owner := rfl
  grade_owner := rfl
  label_owner := rfl
  label_lost := rfl
  mem_scope_lost := mem_univ _
  gap_owner := by
    rw [Scheme.rowAt_of_mem (show cells.gradedIndex 4 ≤ cells.gradedIndex 3 by decide),
      Scheme.rowAt_of_mem (show cells.gradedIndex 3 ≤ cells.gradedIndex 3 from le_rfl)]
    -- the row of `o` reads `r` at `2` and `o` at `ω·2 + 2`
    change visibilityReplace 2 2 low < high
    simpa [low] using low_lt_omegaAddTwo.{u}.trans omegaAddTwo_lt_high
  gap_retained a ha hla := by
    have key : ∀ a : Fin 5, 1 ∉ cells.scope a → a = 0 ∨ a = 1 := by decide
    rcases key a hla with rfl | rfl
    · -- the cell `0` is `y`
      change visibilityReplace 2 2 ((t2 α).rowAt (cellt2 α 3) (cellt2 α 4)) <
        (t2 α).rowAt (cellt2 α 3) (cellt2 α 0)
      rw [Scheme.rowAt_of_mem (show cells.gradedIndex 4 ≤ cells.gradedIndex 3 by decide),
        Scheme.rowAt_of_mem (show cells.gradedIndex 0 ≤ cells.gradedIndex 3 by decide)]
      -- the row of `o` reads `r` at `2` and `y` at `ω + 2`
      change visibilityReplace 2 2 low < omegaAddTwo
      simpa [low] using low_lt_omegaAddTwo.{u}
    · exact absurd ha (by simp [t2, lab])

/-- The only cell of the input visible on the root `{0}` is `y`. -/
theorem eq_zero_of_mem_visibleCells2 (d : Fin 5)
    (hd : d ∈ S2.{u}.visibleCells (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) : d = 0 := by
  rw [Scheme.mem_visibleCells] at hd
  have hd' : cells.scope d ⊆ univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) := by
    intro x hx
    obtain ⟨i, hi⟩ := hd hx
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩
  clear hd
  revert hd'
  revert d
  decide

/-- The only cell of `SeparationObstruction.S` visible on the root `{0}` is `y`. -/
theorem eq_zero_of_mem_visibleCells (d : Fin 5)
    (hd : d ∈ S.{u}.visibleCells (Fin.castSuccEmb : Fin 1 ↪ Fin 2)) : d = 0 := by
  rw [Scheme.mem_visibleCells] at hd
  have hd' : cells.scope d ⊆ univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) := by
    intro x hx
    obtain ⟨i, hi⟩ := hd hx
    exact mem_map.mpr ⟨i, mem_univ _, hi⟩
  clear hd
  revert hd'
  revert d
  decide

/-- The row of `y` is unchanged (entrywise: a definitional comparison of the two row tables makes
the kernel compare `ω + 2` with `ω·2 + 2`). -/
theorem rowValue2_zero (d : Fin 5) : rowValue2.{u} 0 d = rowValue 0 d := by
  fin_cases d <;> simp [rowValue2, rowValue]

/-- **The input has the face of `SeparationObstruction.T` on the root `{0}`**: the only cell
visible there is `y`, with the same row and the label `⊤` in both. -/
theorem restrictFace_t2 (α : Ordinal.{u}) :
    restrictFace Fin.castSuccEmb (t2 α) = restrictFace Fin.castSuccEmb (T α) := by
  rw [restrictFace_of_mem _ _ TwistedDonor.mem_faces,
    restrictFace_of_mem _ _ TwistedDonor.mem_faces]
  congr 1
  refine StageType.ext (Scheme.comap_mk_eq (R := S2.{u}.rows) (R' := S.{u}.rows) _
    fun c t hc ↦ ?_) fun i j _ ↦ ?_
  · obtain rfl := eq_zero_of_mem_visibleCells2 c hc
    exact rowValue2_zero t.1
  · -- the labels at `y`, compared without identifying the two cell types
    change lab ⊤ ⊤ ⊤ (S2.cellMap _ i) = lab ⊤ ⊤ ⊤ (S.cellMap _ j)
    rw [eq_zero_of_mem_visibleCells2 _ (S2.cellMap_mem _ i),
      eq_zero_of_mem_visibleCells _ (S.cellMap_mem _ j)]

/-! ### The violation -/

/-- **The provision from the context coatom fails for the owner as the partner.**  Let `v < h < ⊤`
with `h` self-visible at `2`.  The state (the labels `(⊤, ⊥, ⊤, ⊤, ⊤)` of the input, the labels
`(⊤, ⊥, ⊤, ⊤, v)` of the donor) is admitted; the labelling `(h, ⊥, h, ⊤, h)` of the input is
lawful and agrees with its labels capped at `h`; and no lawful labelling of the donor's scheme with
root `h`, agreeing with the donor capped at `h`, is admitted with it: it has `o' ≤ h` and `r' = v`,
while the clause asks `⊤ ≤ o'`. -/
theorem not_capProvision_context {v h : Label.{u}} (hh : IsSelfVisible 2 h) (hvh : v < h)
    (hht : h ≠ ⊤) :
    LowVia (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v) ∧ S2.{u}.rows.IsLawful (lab h ⊤ h) ∧
      (∀ d, min (lab h ⊤ h d) h = min (lab ⊤ ⊤ ⊤ d) h) ∧
      ¬ ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = h ∧
        (∀ d, min (W d) h = min (lab ⊤ ⊤ v d) h) ∧ LowVia (lab h ⊤ h) W := by
  refine ⟨fun _ ↦ ⟨le_top, le_top⟩,
    isLawful_lab2 (hh.mono (by omega)) (isSelfVisible_top 2) hh (by simpa using hh) (by simp)
      (by simp),
    fun d ↦ by fin_cases d <;> simp [lab], ?_⟩
  rintro ⟨W, hW, hW0, hWR, hlow⟩
  obtain ⟨hWe, hW30, -⟩ := eq_lab_of_isLawful hW
  have hW1 : W 1 = ⊥ := by rw [hWe]; rfl
  -- `r'` is `v`, below `⊤`
  have hW4 : W 4 < ⊤ := by
    have e : min (W 4) h = min v h := hWR 4
    rw [min_eq_left hvh.le] at e
    by_contra hc
    rw [not_lt_top_iff.mp hc, min_eq_right le_top] at e
    exact hvh.ne e.symm
  have hlt : max (W 1) (W 4) < lab h ⊤ h 3 := by
    rw [hW1, max_eq_right bot_le]
    exact hW4
  have := ((lowVia_iff.mp hlow) hlt).2
  -- `o' ≤ y' = h < ⊤`
  exact hht (top_le_iff.mp (this.trans (hW30.trans hW0.le)))

/-- **The frontier alone serves at this input** (feasibility only): with `v` self-visible at `2`,
the donor labelling `(h, ⊥, h, h, v)` is lawful, has root `h`, agrees with the donor capped at `h`,
and its designated tops are at least the frontier `min o (visibilityReplace 2 2 r) = h` of the
labelling `(h, ⊥, h, ⊤, h)` of the input. -/
theorem exists_frontier_context {v h : Label.{u}} (hv : IsSelfVisible 2 v)
    (hh : IsSelfVisible 2 h) (hvh : v < h) :
    ∃ W : Fin 5 → Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = h ∧
      (∀ d, min (W d) h = min (lab ⊤ ⊤ v d) h) ∧
      min (lab h ⊤ h 3) (visibilityReplace 2 2 (lab h ⊤ h 4)) ≤ W 2 ∧
      min (lab h ⊤ h 3) (visibilityReplace 2 2 (lab h ⊤ h 4)) ≤ W 3 := by
  have hfr : min (lab h ⊤ h 3) (visibilityReplace 2 2 (lab h ⊤ h 4)) = h := by
    change min ⊤ (visibilityReplace 2 2 h) = h
    rw [hh.visibilityReplace_eq, min_eq_right le_top]
  refine ⟨lab h h v, isLawful_lab (hh.mono (by omega)) hh hv le_rfl rfl, rfl,
    fun d ↦ ?_, hfr.le, hfr.le⟩
  fin_cases d <;> simp [lab, min_eq_left hvh.le]

end OwnerPartner

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapFieldAdmission
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapOwnerPartnerObstruction

/-!
# The LOW clause with the frontier and a separate field: the state-level test

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3); the owner-as-partner
obstruction of `VaughtConjecture.Continuation.SourceGapOwnerPartnerObstruction`.

**The clause** (`FieldAdmission.LowAt Lo Tops L R b`), read on a state of the seed: the context face
`L`, the donor face `R` (both on the five cells of the input, sharing the root `y`), and a **field**
`b`.  The owner is `o` (`3`) of `L`, the lost top `r` (`4`) of `L`, `K = 2`; `Lo` are the donor
cells designated below the top and `Tops` the designated tops.  If the maximum of `R` over `Lo` is
below `b`, every designated top is at least `max b (frontier L)`, with the **frontier**
`min (L o) (visibilityReplace 2 2 (L r))` (`FieldAdmission.frontier`).  This is
`SourceGapRequests.AdmitsLowAt` at these data.  The field is a coordinate of
the state, not the value at a cell of the faces (prospective: the value at a field cell of an
entry, recovered at a reader; not compiled).  So the lift provisions carry it: a provision returns,
with the face, a field self-visible at `2` agreeing with the given one capped at `h`
(`FieldAdmission.IsFieldAdmission`).

**The provisions hold** at every cap self-visible at `2`, for every designation with the
designated tops among `z'`, `o'`, `r'` (any designated cells below the top), from both coatoms:

* at the input `SeparationObstruction.T` (`FieldAdmission.isFieldAdmission_T`), so for both of
  its donors at once: the twisted donor `(⊤, ⊥, ⊤, ⊤, v)`, `v ≠ ⊤` (designation
  `FieldAdmission.loU`, `FieldAdmission.topsU`) and the input itself (designation
  `FieldAdmission.loSelf`, `FieldAdmission.topsSelf`);
* at the input `OwnerPartner.t2`, where the owner-as-partner clause fails
  (`OwnerPartner.not_capProvision_context`), with the donor on the scheme of `T`
  (`FieldAdmission.isFieldAdmission_t2`).

The served faces: from the context coatom, `(f y, ⊥, f y, o', r')` with `o'`, `r'` those of the
donor below `h` and raised to `max h (frontier f)` (and `max h o'`) at or above it; the frontier of
a lawful context face is at most its root (`o ≤ y` at `T`; at `t2`, `min r o ≤ min y o`).  From
the donor coatom, the context face capped at `h` at `o` and `r` with the root of the donor face.
The field is capped at `h` in both.

**What the clause decides** (`FieldAdmission.eq_top_of_lowAt`): with the context at the labels of
the input (`o`, `r` at `⊤`, so the frontier is `⊤`), a state whose low maximum is below the field
has every designated top at `⊤`.  The actual states are admitted at the field `⊤`
(`FieldAdmission.lowAt_of_forall_eq_top`), and the mixed state (`o'` below `⊤`, `r' = v`) is
excluded at every field above `v` (`FieldAdmission.not_lowAt_mixed`).  Images under monotone maps
fixing `⊥` with values self-visible at `2` keep the clause at the image of the field
(`FieldAdmission.lowAt_comp`).

**Status.**  One clause, with the designation read off the donor, serves `T` with both donors and
`t2` at the level of states (GO).  Not compiled: the field cell in the completion (the lower layer
of `VaughtConjecture.Continuation.SourceGapAdmittedSeed` has no cell carrying the field; the
engine needs a cell of grade `2` whose row leaves its value free above a self-visible bound), and
the recovery of the field at the reader.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label SeparationObstruction
open SeparatedInstance (omegaAddTwo)

/-! ### The lawful labellings of the input `t2` -/

namespace OwnerPartner

/-- **The lawful labellings of `t2`** have the form `(v, ⊥, v, w, s)` with
`min s w ≤ min v w`, `min v s = min w s`, and `min v w` self-visible at `2`: the row of `o` reads
`r` below `y` below `o` (so a witness at `o` gives the first inequality, and at a value of `y`
below `o` the shifter commutes with visibility replacement at `2`), and the row of `r` reads `y`
and `o` alike below the cap at `r`. -/
theorem eq_lab2_of_isLawful {P : Fin 5 → Label.{u}} (hP : S2.{u}.rows.IsLawful P) :
    P = lab (P 0) (P 3) (P 4) ∧ min (P 4) (P 3) ≤ min (P 0) (P 3) ∧
      min (P 0) (P 4) = min (P 3) (P 4) ∧ IsSelfVisible 2 (min (P 0) (P 3)) := by
  have hmem (c d : Fin 5) (h : cells.gradedIndex d ≤ cells.gradedIndex c) :
      d ∈ cells.below (cells.gradedIndex c) := h
  have h1 : P 1 = ⊥ := hP.eq_bot_of_row_self_eq_bot 1 rfl
  have hzy : P 2 ≤ P 0 := by
    have := (hP.locality 2).le_of_le (d := ⟨2, hmem 2 2 le_rfl⟩) (d' := ⟨0, hmem 2 0 (by decide)⟩)
      le_rfl le_rfl
    simpa using this
  have hyz : P 0 ≤ P 2 := by
    obtain ⟨u, hu, hle⟩ := hP.availability 0 2 (by decide) rfl
    have key : ∀ u : Fin 5, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
    rwa [key u hu] at hle
  -- the row of `o`
  obtain ⟨g, σ, hw, he⟩ := hP.locality 3
  have e0 := he ⟨0, hmem 3 0 (by decide)⟩
  have e3 := he ⟨3, hmem 3 3 le_rfl⟩
  have e4 := he ⟨4, hmem 3 4 (by decide)⟩
  change min (P 0) (P 3) = min (σ omegaAddTwo) (g 1) at e0
  change min (P 3) (P 3) = min (σ high) (g 2) at e3
  change min (P 4) (P 3) = min (σ low) (g 2) at e4
  rw [min_self] at e3
  have hg : g 2 ≤ g 1 := hw.antitone (by omega)
  have hsw : min (P 4) (P 3) ≤ min (P 0) (P 3) := by
    rw [e4, e0]
    exact min_le_min (hw.monotone low_lt_omegaAddTwo.le) hg
  have hsv : IsSelfVisible 2 (min (P 0) (P 3)) := by
    rcases le_total (P 3) (P 0) with h30 | h03
    · rw [min_eq_right h30]
      exact hP.orderly 3
    · rcases h03.lt_or_eq with h03 | h03
      · have hP3 : P 3 ≤ g 2 := e3 ▸ min_le_right _ _
        have hlt : min (σ omegaAddTwo) (g 1) < g 1 := by
          rw [← e0, min_eq_left h03.le]
          exact (h03.trans_le hP3).trans_le hg
        have hσ : σ omegaAddTwo < g 1 := by
          by_contra hc
          rw [min_eq_right (not_lt.mp hc)] at hlt
          exact lt_irrefl _ hlt
        rw [e0, min_eq_left hσ.le]
        have hσ2 : σ omegaAddTwo ≤ g 2 := by
          have : min (σ omegaAddTwo) (g 1) = σ omegaAddTwo := min_eq_left hσ.le
          rw [← this, ← e0, min_eq_left h03.le]
          exact h03.le.trans hP3
        have hc := hw.visibilityReplace_comm omegaAddTwo 2 hσ2 2 le_rfl
        rw [isSelfVisible_omegaAddTwo_two.visibilityReplace_eq] at hc
        exact hc.symm
      · rw [h03, min_self]
        exact hP.orderly 3
  -- the row of `r`
  have hyr : min (P 0) (P 4) = min (P 3) (P 4) := by
    obtain ⟨g', σ', hw', he'⟩ := hP.locality 4
    have f0 := he' ⟨0, hmem 4 0 (by decide)⟩
    have f3 := he' ⟨3, hmem 4 3 (by decide)⟩
    have f4 := he' ⟨4, hmem 4 4 le_rfl⟩
    change min (P 0) (P 4) = min (σ' low) (g' 1) at f0
    change min (P 3) (P 4) = min (σ' low) (g' 2) at f3
    change min (P 4) (P 4) = min (σ' omegaAddTwo) (g' 2) at f4
    rw [min_self] at f4
    have hg' : g' 2 ≤ g' 1 := hw'.antitone (by omega)
    have hX : min (σ' low) (g' 1) ≤ g' 2 := by
      rw [← f0]
      exact (min_le_right _ _).trans (f4 ▸ min_le_right _ _)
    rw [f0, f3]
    refine le_antisymm (le_min (min_le_left _ _) hX) (min_le_min le_rfl hg')
  refine ⟨funext fun d ↦ ?_, hsw, hyr, hsv⟩
  fin_cases d
  · rfl
  · exact h1
  · exact le_antisymm hzy hyz
  · rfl
  · rfl

end OwnerPartner

namespace FieldAdmission

/-! ### The clause -/

/-- The **frontier** of a context face: the owner capped at the replacement at `2` of the lost
top. -/
noncomputable def frontier (L : Fin 5 → Label.{u}) : Label.{u} :=
  min (L 3) (visibilityReplace 2 2 (L 4))

/-- **The LOW clause at the field `b`** on a state of the seed: if the donor face `R` is below `b`
on the designated cells `Lo`, every designated top is at least `b` and at least the frontier of the
context face `L`. -/
def LowAt (Lo Tops : Finset (Fin 5)) (L R : Fin 5 → Label.{u}) (b : Label.{u}) : Prop :=
  Lo.sup R < b → ∀ t ∈ Tops, max b (frontier L) ≤ R t

/-- The designation at the twisted donor: `e'`, `r'` below the top. -/
abbrev loU : Finset (Fin 5) := {1, 4}

/-- The designation at the twisted donor: the tops `z'`, `o'`. -/
abbrev topsU : Finset (Fin 5) := {2, 3}

/-- The designation at the self donor: `e'` below the top. -/
abbrev loSelf : Finset (Fin 5) := {1}

/-- The designation at the self donor: the tops `z'`, `o'`, `r'`. -/
abbrev topsSelf : Finset (Fin 5) := {2, 3, 4}

variable {Lo Tops : Finset (Fin 5)}

/-- Capping a minimum caps both arguments. -/
theorem min_min_cap (x y h : Label.{u}) : min (min x y) h = min (min x h) (min y h) := by
  rw [min_assoc, min_assoc, min_left_comm h y h, min_self, min_left_comm]

theorem frontier_of_isSelfVisible {L : Fin 5 → Label.{u}} (h4 : IsSelfVisible 2 (L 4)) :
    frontier L = min (L 3) (L 4) := by
  rw [frontier, h4.visibilityReplace_eq]

/-- The clause holds at the field `⊥`-state. -/
theorem lowAt_bot : LowAt Lo Tops (fun _ ↦ (⊥ : Label.{u})) (fun _ ↦ ⊥) ⊥ :=
  fun h ↦ absurd h (not_lt.mpr bot_le)

/-- A state whose designated tops are `⊤` satisfies the clause at every field. -/
theorem lowAt_of_forall_eq_top {L R : Fin 5 → Label.{u}} {b : Label.{u}}
    (h : ∀ t ∈ Tops, R t = ⊤) : LowAt Lo Tops L R b :=
  fun _ t ht ↦ (h t ht).symm ▸ le_top

/-- **Images**: under a monotone map fixing `⊥` with values self-visible at `2`, the image of an
admitted state satisfies the clause at the image of the field. -/
theorem lowAt_comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) (hσ0 : σ ⊥ = ⊥)
    (hsv : ∀ x, IsSelfVisible 2 (σ x)) {L R : Fin 5 → Label.{u}} {b : Label.{u}}
    (h : LowAt Lo Tops L R b) :
    LowAt Lo Tops (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) (σ b) := by
  intro hlt t ht
  have hlt' : Lo.sup R < b := by
    by_contra hc
    refine hlt.not_ge ?_
    have hc' : b ≤ Lo.sup R := not_lt.mp hc
    rcases Lo.eq_empty_or_nonempty with he | hne
    · subst he
      rw [Finset.sup_empty, le_bot_iff] at hc'
      rw [hc', hσ0]
      exact bot_le
    · obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup Lo hne R
      exact (hσ (hc'.trans hdeq.le)).trans
        (Finset.le_sup (f := fun z ↦ σ (R z)) hd)
  refine le_trans ?_ (hσ (h hlt' t ht))
  rw [hσ.map_max]
  refine max_le_max le_rfl ?_
  rw [frontier, frontier, (hsv (L 4)).visibilityReplace_eq, hσ.map_min]
  exact min_le_min le_rfl (hσ (le_visibilityReplace (by omega) _))

/-- **What the clause decides**: with the context face at the labels of the input (`o`, `r` at
`⊤`), a state whose low maximum is below the field has every designated top at `⊤`. -/
theorem eq_top_of_lowAt {R : Fin 5 → Label.{u}} {b : Label.{u}}
    (h : LowAt Lo Tops (lab ⊤ ⊤ ⊤) R b) (hlt : Lo.sup R < b) : ∀ t ∈ Tops, R t = ⊤ := by
  intro t ht
  have := h hlt t ht
  have hF : frontier (lab ⊤ ⊤ ⊤ : Fin 5 → Label.{u}) = ⊤ := by
    rw [frontier_of_isSelfVisible (isSelfVisible_top 2)]
    rfl
  rw [hF, max_top_right] at this
  exact top_le_iff.mp this

/-- **The mixed state is excluded at every field above `r'`**: the context at the labels of the
input with the donor `(⊤, ⊥, ⊤, c, v)`, `c < ⊤`. -/
theorem not_lowAt_mixed {c v b : Label.{u}} (hc : c < ⊤) (hvb : v < b) :
    ¬ LowAt loU topsU (lab ⊤ ⊤ ⊤) (lab ⊤ c v) b := fun h ↦ by
  have hlt : loU.sup (lab ⊤ c v) < b := by
    have : loU.sup (lab ⊤ c v : Fin 5 → Label.{u}) = v := by
      simp [loU, lab]
    rw [this]
    exact hvb
  have := eq_top_of_lowAt h hlt 3 (by simp [topsU])
  exact hc.ne this

/-! ### The provisions -/

/-- **A field admission of states** for the context lawfulness `C` and the donor lawfulness `D`:
it holds at the `⊥`-state, passes to images, and has the lift provisions from both coatoms at every
cap `h` self-visible at `2`, carrying a field self-visible at `2` agreeing with the given field
capped at `h`. -/
structure IsFieldAdmission (C D : (Fin 5 → Label.{u}) → Prop)
    (Adm : (Fin 5 → Label.{u}) → (Fin 5 → Label.{u}) → Label.{u} → Prop) : Prop where
  bot : Adm (fun _ ↦ ⊥) (fun _ ↦ ⊥) ⊥
  comp {σ : Label.{u} → Label.{u}} (hσ : Monotone σ) (hσ0 : σ ⊥ = ⊥)
    (hsv : ∀ x, IsSelfVisible 2 (σ x)) {L R : Fin 5 → Label.{u}} {b : Label.{u}}
    (h : Adm L R b) : Adm (fun z ↦ σ (L z)) (fun z ↦ σ (R z)) (σ b)
  context {h b : Label.{u}} (hh : IsSelfVisible 2 h) (hb : IsSelfVisible 2 b)
    {L R f : Fin 5 → Label.{u}} (hL : C L) (hR : D R) (hy : L 0 = R 0) (hadm : Adm L R b)
    (hf : C f) (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, D W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (R d) h) ∧ IsSelfVisible 2 b' ∧ min b' h = min b h ∧ Adm f W b'
  donor {h b : Label.{u}} (hh : IsSelfVisible 2 h) (hb : IsSelfVisible 2 b)
    {L R f : Fin 5 → Label.{u}} (hL : C L) (hR : D R) (hy : L 0 = R 0) (hadm : Adm L R b)
    (hf : D f) (hfR : ∀ d, min (f d) h = min (R d) h) :
    ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, C W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (L d) h) ∧ IsSelfVisible 2 b' ∧ min b' h = min b h ∧ Adm W f b'

/-- The designated cells of a served face below the field capped at `h` carry the given face. -/
private theorem sup_lt_of_agree {W R : Fin 5 → Label.{u}} {b h : Label.{u}}
    (hWR : ∀ d, min (W d) h = min (R d) h) (hlt : Lo.sup W < min b h) : Lo.sup R < b := by
  have hb0 : ⊥ < min b h := bot_le.trans_lt hlt
  have hbb : (⊥ : Label.{u}) < b := hb0.trans_le (min_le_left _ _)
  refine (Finset.sup_lt_iff hbb).mpr fun d hd ↦ ?_
  have hWd : W d < min b h := (Finset.sup_lt_iff hb0).mp hlt d hd
  have hRd : R d = W d := Label.eq_of_min_eq_of_lt (hWR d) (hWd.trans_le (min_le_right _ _))
  rw [hRd]
  exact hWd.trans_le (min_le_left _ _)

/-- **The provision from the context coatom**, given the facts it uses about the context faces:
the served donor face is `(f y, ⊥, f y, o', r')` with `o'`, `r'` those of the donor below `h`, and
`max h (frontier f)`, `max h o'` at or above it; the field is capped at `h`. -/
theorem contextProvision (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) {h b : Label.{u}}
    (hh : IsSelfVisible 2 h) (hb : IsSelfVisible 2 b) {L R f : Fin 5 → Label.{u}}
    (hL4 : IsSelfVisible 2 (L 4)) (hR : S.{u}.rows.IsLawful R) (hy : L 0 = R 0)
    (hadm : LowAt Lo Tops L R b) (hf0 : IsSelfVisible 1 (f 0))
    (hf3 : IsSelfVisible 2 (f 3)) (hf4 : IsSelfVisible 2 (f 4)) (hfF : min (f 3) (f 4) ≤ f 0)
    (hfL : ∀ d, min (f d) h = min (L d) h) :
    ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, S.{u}.rows.IsLawful W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (R d) h) ∧ IsSelfVisible 2 b' ∧ min b' h = min b h ∧
      LowAt Lo Tops f W b' := by
  obtain ⟨hRe, hw'a, has'⟩ := eq_lab_of_isLawful hR
  set a := R 0
  set w' := R 3
  set s' := R 4
  set F := min (f 3) (f 4) with hFdef
  have ha : min (f 0) h = min a h := (hfL 0).trans (by rw [hy])
  have hfa_lt (hah : a < h) : f 0 = a := Label.eq_of_min_eq_of_lt ha.symm hah
  have hfa_ge (hah : h ≤ a) : h ≤ f 0 := le_of_min_eq_of_le ha hah
  have hFL : min F h = min (frontier L) h := by
    rw [frontier_of_isSelfVisible hL4, hFdef, min_min_cap, hfL 3, hfL 4,
      ← min_min_cap]
  have hR1 : R 1 = ⊥ := by rw [hRe]; rfl
  have hR2 : R 2 = a := by rw [hRe]; rfl
  have hw'sv : IsSelfVisible 2 w' := hR.orderly 3
  have hs'sv : IsSelfVisible 2 s' := hR.orderly 4
  set w2 := if w' < h then w' else max h F with hw2def
  set s2 := if s' < h then s' else max h w2 with hs2def
  have hw2a : w2 ≤ f 0 := by
    by_cases hw : w' < h
    · rw [hw2def, ite_eq_left hw]
      by_cases hah : a < h
      · rw [hfa_lt hah]; exact hw'a
      · exact hw.le.trans (hfa_ge (not_lt.mp hah))
    · rw [hw2def, ite_eq_right hw]
      exact max_le (hfa_ge ((not_lt.mp hw).trans hw'a)) hfF
  have hw2sv : IsSelfVisible 2 w2 := by
    rw [hw2def]; split_ifs
    exacts [hw'sv, hh.max (hf3.min hf4)]
  have hs2sv : IsSelfVisible 2 s2 := by
    rw [hs2def]; split_ifs
    exacts [hs'sv, hh.max hw2sv]
  -- if `r'` is at least `h` and `o'` below it, the root is `o'`
  have hroot (hs : h ≤ s') (hw : w' < h) : a = w' := by
    have e : min a s' = w' := by rw [has', min_eq_left (hw.le.trans hs)]
    by_contra hne
    rcases le_total a s' with has | has
    · rw [min_eq_left has] at e; exact hne e
    · rw [min_eq_right has] at e; exact absurd (e ▸ hs) (not_le.mpr hw)
  have hlaw : min (f 0) s2 = min w2 s2 := by
    by_cases hs : s' < h
    · rw [hs2def, ite_eq_left hs]
      by_cases hw : w' < h
      · rw [hw2def, ite_eq_left hw]
        by_cases hah : a < h
        · rw [hfa_lt hah]; exact has'
        · have hfa := hfa_ge (not_lt.mp hah)
          rw [min_eq_right (hs.le.trans hfa)]
          rw [min_eq_right (hs.le.trans (not_lt.mp hah))] at has'
          exact has'
      · rw [hw2def, ite_eq_right hw, min_eq_right (hs.le.trans (le_max_left _ _)),
          min_eq_right (hs.le.trans (hfa_ge ((not_lt.mp hw).trans hw'a)))]
    · have hs' := not_lt.mp hs
      rw [hs2def, ite_eq_right hs]
      by_cases hw2h : h ≤ w2
      · rw [max_eq_right hw2h, min_eq_right hw2a, min_self]
      · have hw : w' < h := by
          by_contra hw
          rw [hw2def, ite_eq_right hw] at hw2h
          exact hw2h (le_max_left _ _)
        have haw := hroot hs' hw
        have hw2 : w2 = w' := by rw [hw2def, ite_eq_left hw]
        rw [max_eq_left (not_le.mp hw2h).le, hw2, hfa_lt (haw ▸ hw), haw]
  have hagree (d : Fin 5) : min (lab (f 0) w2 s2 d) h = min (R d) h := by
    fin_cases d
    · exact ha
    · change min ⊥ h = min (R 1) h; rw [hR1]
    · change min (f 0) h = min (R 2) h; rw [hR2]; exact ha
    · change min w2 h = min w' h
      by_cases hw : w' < h
      · rw [hw2def, ite_eq_left hw]
      · rw [hw2def, ite_eq_right hw, min_eq_right (le_max_left _ _), min_eq_right (not_lt.mp hw)]
    · change min s2 h = min s' h
      by_cases hs : s' < h
      · rw [hs2def, ite_eq_left hs]
      · rw [hs2def, ite_eq_right hs, min_eq_right (le_max_left _ _), min_eq_right (not_lt.mp hs)]
  refine ⟨lab (f 0) w2 s2, min b h,
    isLawful_lab hf0 hw2sv hs2sv hw2a hlaw, rfl, hagree, hb.min hh, by rw [min_assoc, min_self],
    fun hlt t ht ↦ ?_⟩
  have horig := hadm (sup_lt_of_agree hagree hlt) t ht
  rw [frontier_of_isSelfVisible hf4]
  by_cases hRt : R t < h
  · have hWt : lab (f 0) w2 s2 t = R t := Label.eq_of_min_eq_of_lt (hagree t).symm hRt
    rw [hWt]
    have hFt : F = frontier L := by
      have hfr : frontier L < h := ((le_max_right _ _).trans horig).trans_lt hRt
      exact Label.eq_of_min_eq_of_lt hFL.symm hfr
    refine max_le ((min_le_left _ _).trans ((le_max_left _ _).trans horig)) ?_
    change F ≤ R t
    rw [hFt]
    exact (le_max_right _ _).trans horig
  · have hRt' := not_lt.mp hRt
    have hWt : h ≤ lab (f 0) w2 s2 t := le_of_min_eq_of_le (hagree t) hRt'
    refine max_le ((min_le_right _ _).trans hWt) ?_
    change F ≤ lab (f 0) w2 s2 t
    rcases hTops t ht with rfl | rfl | rfl
    · exact hfF
    · change F ≤ w2
      rw [hw2def, ite_eq_right (not_lt.mpr hRt')]
      exact le_max_right _ _
    · change F ≤ s2
      rw [hs2def, ite_eq_right (not_lt.mpr hRt')]
      by_cases hw : w' < h
      · have haw := hroot hRt' hw
        exact hfF.trans ((hfa_lt (haw ▸ hw)).le.trans ((haw ▸ hw).le.trans (le_max_left _ _)))
      · rw [hw2def, ite_eq_right hw]
        exact (le_max_right _ _).trans (le_max_right _ _)

/-- **The provision from the donor coatom**, given lawfulness of the served context face: the
context face capped at `h` at `o` and `r`, with the root of the donor face; the field is capped at
`h`. -/
theorem donorProvision {C : (Fin 5 → Label.{u}) → Prop} {h b : Label.{u}}
    (hh : IsSelfVisible 2 h) (hb : IsSelfVisible 2 b) {L R f : Fin 5 → Label.{u}}
    (hLe : L = lab (L 0) (L 3) (L 4)) (hL4 : IsSelfVisible 2 (L 4)) (hy : L 0 = R 0)
    (hadm : LowAt Lo Tops L R b) (hfR : ∀ d, min (f d) h = min (R d) h)
    (hW : C (lab (f 0) (min (L 3) h) (min (L 4) h))) :
    ∃ W : Fin 5 → Label.{u}, ∃ b' : Label.{u}, C W ∧ W 0 = f 0 ∧
      (∀ d, min (W d) h = min (L d) h) ∧ IsSelfVisible 2 b' ∧ min b' h = min b h ∧
      LowAt Lo Tops W f b' := by
  have ha : min (f 0) h = min (L 0) h := (hfR 0).trans (by rw [hy])
  have hagree (d : Fin 5) : min (lab (f 0) (min (L 3) h) (min (L 4) h) d) h = min (L d) h := by
    fin_cases d
    · exact ha
    · change min ⊥ h = min (L 1) h; rw [hLe]; rfl
    · change min (f 0) h = min (L 2) h; rw [hLe]; exact ha
    · change min (min (L 3) h) h = min (L 3) h; rw [min_assoc, min_self]
    · change min (min (L 4) h) h = min (L 4) h; rw [min_assoc, min_self]
  refine ⟨_, min b h, hW, rfl, hagree, hb.min hh, by rw [min_assoc, min_self],
    fun hlt t ht ↦ ?_⟩
  have horig := hadm (sup_lt_of_agree hfR hlt) t ht
  have hFW : frontier (lab (f 0) (min (L 3) h) (min (L 4) h)) ≤ min (frontier L) h := by
    rw [frontier_of_isSelfVisible (hL4.min hh), frontier_of_isSelfVisible hL4]
    change min (min (L 3) h) (min (L 4) h) ≤ _
    rw [← min_min_cap]
  by_cases hRt : R t < h
  · rw [Label.eq_of_min_eq_of_lt (hfR t).symm hRt]
    exact max_le ((min_le_left _ _).trans ((le_max_left _ _).trans horig))
      (hFW.trans ((min_le_left _ _).trans ((le_max_right _ _).trans horig)))
  · have hft : h ≤ f t := le_of_min_eq_of_le (hfR t) (not_lt.mp hRt)
    exact max_le ((min_le_right _ _).trans hft) (hFW.trans ((min_le_right _ _).trans hft))

/-! ### The field admission at `T` and at `t2` -/

/-- **The clause is a field admission at the input `T`** (context and donor on the scheme of `T`),
for every designation with the designated tops among `z'`, `o'`, `r'`. -/
theorem isFieldAdmission_T (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) :
    IsFieldAdmission S.{u}.rows.IsLawful S.{u}.rows.IsLawful (LowAt Lo Tops) where
  bot := lowAt_bot
  comp hσ hσ0 hsv _ _ _ h := lowAt_comp hσ hσ0 hsv h
  context := fun {h b} hh hb {L R f} hL hR hy hadm hf hfL ↦ by
    obtain ⟨-, hfwa, -⟩ := eq_lab_of_isLawful hf
    exact contextProvision hTops hh hb (hL.orderly 4) hR hy hadm (hf.orderly 0)
      (hf.orderly 3) (hf.orderly 4) ((min_le_left _ _).trans hfwa) hfL
  donor := fun {h b} hh hb {L R f} hL hR hy hadm hf hfR ↦ by
    obtain ⟨hLe, hwa, has⟩ := eq_lab_of_isLawful hL
    refine donorProvision hh hb hLe (hL.orderly 4) hy hadm hfR ?_
    have ha : min (f 0) h = min (L 0) h := (hfR 0).trans (by rw [hy])
    refine isLawful_lab (hf.orderly 0) ((hL.orderly 3).min hh) ((hL.orderly 4).min hh) ?_ ?_
    · by_cases hah : L 0 < h
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah]
        exact (min_le_left _ _).trans hwa
      · exact (min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah))
    · by_cases hah : L 0 < h
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_min_cap]
      · have hf0 := le_of_min_eq_of_le ha (not_lt.mp hah)
        rw [min_eq_right ((min_le_right _ _).trans hf0), ← min_min_cap,
          ← has, min_comm (L 0), min_assoc, min_eq_right (not_lt.mp hah)]

/-- **The clause is a field admission at the input `t2`** (context on the scheme of `t2`, donor on
that of `T`), for every designation with the designated tops among `z'`, `o'`, `r'`: the
owner-as-partner clause fails there (`OwnerPartner.not_capProvision_context`). -/
theorem isFieldAdmission_t2 (hTops : ∀ t ∈ Tops, t = 2 ∨ t = 3 ∨ t = 4) :
    IsFieldAdmission OwnerPartner.S2.{u}.rows.IsLawful S.{u}.rows.IsLawful (LowAt Lo Tops) where
  bot := lowAt_bot
  comp hσ hσ0 hsv _ _ _ h := lowAt_comp hσ hσ0 hsv h
  context := fun {h b} hh hb {L R f} hL hR hy hadm hf hfL ↦ by
    obtain ⟨-, hfsw, -, -⟩ := OwnerPartner.eq_lab2_of_isLawful hf
    refine contextProvision hTops hh hb (hL.orderly 4) hR hy hadm (hf.orderly 0)
      (hf.orderly 3) (hf.orderly 4) ?_ hfL
    rw [min_comm]
    exact hfsw.trans (min_le_left _ _)
  donor := fun {h b} hh hb {L R f} hL hR hy hadm hf hfR ↦ by
    obtain ⟨hLe, hsw, has, hsv⟩ := OwnerPartner.eq_lab2_of_isLawful hL
    refine donorProvision hh hb hLe (hL.orderly 4) hy hadm hfR ?_
    have ha : min (f 0) h = min (L 0) h := (hfR 0).trans (by rw [hy])
    refine OwnerPartner.isLawful_lab2 (hf.orderly 0) ((hL.orderly 3).min hh)
      ((hL.orderly 4).min hh) ?_ ?_ ?_
    · by_cases hah : L 0 < h
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc]
        exact hsv.min hh
      · rw [min_eq_right ((min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah)))]
        exact (hL.orderly 3).min hh
    · by_cases hah : L 0 < h
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_min_cap, ← min_assoc]
        exact min_le_min_right _ hsw
      · rw [min_eq_right ((min_le_right _ _).trans (le_of_min_eq_of_le ha (not_lt.mp hah)))]
        exact min_le_right _ _
    · by_cases hah : L 0 < h
      · rw [Label.eq_of_min_eq_of_lt ha.symm hah, ← min_assoc, has, min_min_cap]
      · have hf0 := le_of_min_eq_of_le ha (not_lt.mp hah)
        rw [min_eq_right ((min_le_right _ _).trans hf0), ← min_min_cap,
          ← has, min_comm (L 0), min_assoc, min_eq_right (not_lt.mp hah)]

/-! ### Both donors at `T`, and the twisted donor at `t2` -/

theorem topsU_sub : ∀ t ∈ topsU, t = 2 ∨ t = 3 ∨ t = 4 := by decide

theorem topsSelf_sub : ∀ t ∈ topsSelf, t = 2 ∨ t = 3 ∨ t = 4 := by decide

/-- **One clause at `T` for both donors**: the twisted donor's designation and the self donor's
designation give field admissions at `T`, and the actual states are admitted at the field `⊤`. -/
theorem isFieldAdmission_T_both (v : Label.{u}) :
    IsFieldAdmission S.{u}.rows.IsLawful S.{u}.rows.IsLawful (LowAt loU topsU) ∧
      IsFieldAdmission S.{u}.rows.IsLawful S.{u}.rows.IsLawful (LowAt loSelf topsSelf) ∧
      LowAt loU topsU (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v) ⊤ ∧
      LowAt loSelf topsSelf (lab ⊤ ⊤ ⊤ : Fin 5 → Label.{u}) (lab ⊤ ⊤ ⊤) ⊤ :=
  ⟨isFieldAdmission_T topsU_sub, isFieldAdmission_T topsSelf_sub,
    lowAt_of_forall_eq_top fun t ht ↦ by
      simp only [topsU, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> rfl,
    lowAt_of_forall_eq_top fun t ht ↦ by
      simp only [topsSelf, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> rfl⟩

/-- **The clause at `t2` with the twisted donor**: a field admission, with the actual state (the
labels of `t2`, the donor `(⊤, ⊥, ⊤, ⊤, v)`) admitted at the field `⊤`. -/
theorem isFieldAdmission_t2_U (v : Label.{u}) :
    IsFieldAdmission OwnerPartner.S2.{u}.rows.IsLawful S.{u}.rows.IsLawful (LowAt loU topsU) ∧
      LowAt loU topsU (lab ⊤ ⊤ ⊤) (lab ⊤ ⊤ v) ⊤ :=
  ⟨isFieldAdmission_t2 topsU_sub, lowAt_of_forall_eq_top fun t ht ↦ by
    simp only [topsU, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> rfl⟩

end FieldAdmission

end VaughtConjecture

end
