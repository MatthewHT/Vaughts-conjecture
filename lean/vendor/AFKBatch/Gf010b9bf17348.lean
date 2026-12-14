-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import AFKBatch.Ge357fa8249fd0
import AFKBatch.G2fbf0719f4b32


-- VaughtConjecture.MainTheorem.LowDisplayReadingRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayActual
-- import VaughtConjecture.MainTheorem.LowDisplayRoute

/-!
# LOW layers from the reading of the completed display, on a class of LOW families

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3) and Layer 6 ("Status:
the hypotheses of the main theorem"); semantic contract, items 4, 5 and 8.

**LOW layers and LOW displays on a class of LOW families** (`StageType.HasLowLayersOn`,
`StageType.HasLowDisplaysOn`).  The statements of `StageType.HasLowLayers` and
`StageType.HasLowDisplays` for the LOW families satisfying a predicate `S`.  The compiled chain of
`VaughtConjecture.MainTheorem.LowDisplayRoute` is pointwise in the family, so LOW layers on `S`
give LOW displays on `S` (`StageType.HasLowLayersOn.hasLowDisplaysOn`, compiled in this
repository); on the class of all LOW families this is `StageType.HasLowDisplays`
(`StageType.HasLowDisplaysOn.hasLowDisplays`).

**The reading of a LOW family** (`StageType.LowReadingFamily`; decided at limit stages by
`StageType.lowReadingFamily_iff`).  For a LOW family
`(t', tb)` at `K = g + 1 ≤ k` with a donor top `z` of grade `K`: the reading
(`ProfileTower.LowReading`) of the completed display over the levels from the grade `0` at `g`
(`ProfileTower.lvlZero`) and the LOW layer at `K`, which is a good level
(`ProfileTower.Lvl.Good.lowNext`, from the capped lift `ProfileTower.Lvl.Good.cappedLift_lowS_seed`
with no open hypothesis).  The reading asks only for the labels: a lawful labelling at the stage
extending the glued labels with a separator of the LOW catalogue labelled by a proper label and
`⊤`.

**LOW layers on the class of the reading** (`StageType.hasLowLayersOn_lowReading`, compiled in
this repository).  On the class `StageType.LowReadingClass` of the LOW families with a donor top
of grade `K`, `K ≤ k`, and the reading, LOW layers exist: the completed display is legal, its
faces are the context and the donor literally, and it carries the LOW layer of
`ProfileTower.isLowLayer_lowDisplay`.  Hence LOW displays on that class
(`StageType.hasLowDisplaysOn_lowReading`).

**The reading holds exactly when the faces are `⊥` above `K`** (`StageType.lowReadingFamily_iff`,
compiled in this repository).  At a stage that is zero or a limit, for a LOW family with a donor top
of grade `K` and `K ≤ k`: the reading implies that every cell of the context and of the donor
of grade in `(K, k]` is labelled `⊥` (`StageType.LowReadingFamily.label_eq_bot`, from
`ProfileTower.LowReading.face_label_eq_bot`: the canonical levels above the controllers read every
controller of positive cutoff as `⊥`), and conversely (`StageType.lowReadingFamily_of_bot`, from
`ProfileTower.lowReading_of_bot`: the actual labels, the decoded row of the controller of the
actual profile, with its partner as the separator).  On a LOW family with `K < k` and a cell of
grade in `(K, k]` not labelled `⊥` the reading fails (`StageType.not_lowReadingFamily`).

**(R2) on the class of the faces `⊥` above `K`** (`StageType.hasLowLayersOn_lowBot`,
`StageType.hasLowDisplaysOn_lowBot`, compiled in this repository).  On the class
`StageType.LowBotClass` (a donor top of grade `K`, `K ≤ k`, and the context and the donor
labelled `⊥` at every grade in `(K, k]`; no condition on labels when `K = k`), LOW layers and LOW
displays exist; with the donors whose tops avoid the new point
(`StageType.exists_isLowDisplay_of_forall_top_root`), LOW displays exist on the union
(`StageType.hasLowDisplaysOn_lowBot_or_root`).

**Status.**  `StageType.HasLowDisplays` is proved (`StageType.hasLowDisplays_of_padded`, in
`VaughtConjecture.MainTheorem.LowPaddedRoute`, through the padded tower).  Outside the union of this
file the LOW families left are those with a donor top through the new point but none of grade `K`
(`StageType.LowStepTieLow`), those with `K = k + 1` (the grade of a LOW family is positive,
`StageType.IsLowFamily.grade_pos`), and those with a label other than `⊥` above `K < k`, for which
the completed display carries no separator labelled `⊤` (`StageType.not_lowReadingFamily`).  The
acquisition of (R2) can produce such families; for them a level above the LOW layer reading the
actual state suffices (`ProfileTower.ReadsActualOn.exists_isLowLayer_all`).

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.StageType

open Finset Label

/-! ### LOW layers and LOW displays on a class of LOW families -/

section Class

variable (S : ∀ (α : Ordinal.{u}) (_ k : ℕ) (t' _ : StageType.{u} α (k + 1)),
  StageType.{u} α k → Fin t'.card → Fin t'.card → Prop)

/-- **LOW layers on a class `S` of LOW families**: the statement of `StageType.HasLowLayers` for
the LOW families in `S`. -/
def HasLowLayersOn : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r → S α K k t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some t')
        (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) (G : Finset Label.{u})
        (entry : Fin D.card → LowField D → Label.{u}) (s : LowField D → Label.{u})
        (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧ D.label hi = ⊤ ∧
          IsLowLayer K h₁ h₂ o r G entry s lo hi

/-- **LOW displays on a class `S` of LOW families**: the statement of `StageType.HasLowDisplays`
for the LOW families in `S`. -/
def HasLowDisplaysOn : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r → S α K k t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (a : Label.{u}), AtStage α a ∧ IsLowDisplay t' tb D a

variable {S}

/-- **LOW layers on a class give LOW displays on it**: the controller reading of the LOW layer
(`StageType.IsLowLayer.isControllerReading`), the separated display
(`StageType.IsSeparatedLowDisplay.of_controllerReading`), and a threshold at the stage
(`StageType.exists_isLowDisplay_of_separated`). -/
theorem HasLowLayersOn.hasLowDisplaysOn (h : HasLowLayersOn S) : HasLowDisplaysOn S := by
  intro α K k t' tb p o r hα hF hS
  obtain ⟨D, h₁, h₂, G, entry, s, lo, hi, hD, hlo, hhi, hL⟩ := h t' tb p o r hα hF hS
  have hs := hF.isSourceGapContextAt
  have hr : t'.toCellScheme.grade r ≤ K := hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost
  obtain ⟨a, ha, hDa⟩ := exists_isLowDisplay_of_separated hα
    (IsSeparatedLowDisplay.of_controllerReading hs hF.topGrade_donor hD h₁ h₂ hlo hhi
      (congrArg Prod.snd hL.gradedIndex_lo).le (congrArg Prod.snd hL.gradedIndex_hi).le
      (hL.isControllerReading hs.grade_owner.le hr hF.topGrade_donor))
  exact ⟨D, a, ha, hDa⟩

/-- On the class of all LOW families, LOW displays on the class are `StageType.HasLowDisplays`. -/
theorem HasLowDisplaysOn.hasLowDisplays (h : HasLowDisplaysOn.{u} fun _ _ _ _ _ _ _ _ ↦ True) :
    HasLowDisplays.{u} :=
  fun _ _ _ t' tb p o r hα hF ↦ h t' tb p o r hα hF trivial

end Class

/-! ### The reading of a LOW family -/

variable {α : Ordinal.{u}} {k : ℕ}

/-- **The grade of a LOW family is positive**: it is the grade of the owner, and grades of cells
are positive. -/
theorem IsLowFamily.grade_pos {K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k}
    {o r : Fin t'.card} (hF : IsLowFamily K t' tb p o r) : 0 < K :=
  hF.isSourceGapContextAt.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o

/-- **The reading of a LOW family** (at a stage that is zero or a limit, for a LOW family with a
donor top of grade `K` and `K ≤ k`, it holds exactly when the two faces are `⊥` above `K`:
`StageType.lowReadingFamily_iff`): for every decomposition `K = g + 1`, `k = g + 1 + j`
and every donor top `z` of grade `K`, the reading (`ProfileTower.LowReading`) of the completed
display over the levels from the grade `0` at `g` and the LOW layer at `K` of the seed of the
family; the LOW layer is a good level by `ProfileTower.Lvl.Good.lowNext`. -/
def LowReadingFamily (K : ℕ) (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card) : Prop :=
  ∀ (hF : IsLowFamily K t' tb p o r) (g j : ℕ) (hK : K = g + 1) (hk : k = g + 1 + j)
    (z : Fin tb.card) (hz : tb.label z = ⊤) (hzK : tb.toCellScheme.grade z = K), by
    subst hK hk
    exact ProfileTower.LowReading
      (I := Seed.ofCoatoms hF.isLegal_private hF.isLegal_donor hF.face_private hF.face_donor) o r
      (ProfileTower.lvlZero _ g) (ProfileTower.lvlZero_good g (by omega))
      ((ProfileTower.lvlZero_good g (by omega)).lowNext (by omega) hF.isSourceGapContextAt
        hF.topGrade_donor hz hzK)

/-- **The class of the reading**: the LOW families with a donor top of grade `K`, `K ≤ k`, and
the reading (`StageType.LowReadingFamily`). -/
def LowReadingClass (α : Ordinal.{u}) (K k : ℕ) (t' tb : StageType.{u} α (k + 1))
    (p : StageType.{u} α k) (o r : Fin t'.card) : Prop :=
  (∃ z, tb.label z = ⊤ ∧ tb.toCellScheme.grade z = K) ∧ K ≤ k ∧
    LowReadingFamily K t' tb p o r

/-- **LOW layers on the class of the reading** (`ProfileTower.LowReading.exists_isLowLayer`). -/
theorem hasLowLayersOn_lowReading : HasLowLayersOn.{u} LowReadingClass := by
  intro α K k t' tb p o r _ hF ⟨⟨z, hz, hzK⟩, hKk, hread⟩
  have hK0 := hF.grade_pos
  obtain ⟨g, rfl⟩ : ∃ g, K = g + 1 := ⟨K - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = g + 1 + j := ⟨k - (g + 1), by omega⟩
  exact ProfileTower.LowReading.exists_isLowLayer (hread hF g j rfl rfl z hz hzK)

/-- **LOW displays on the class of the reading.** -/
theorem hasLowDisplaysOn_lowReading : HasLowDisplaysOn.{u} LowReadingClass :=
  hasLowLayersOn_lowReading.hasLowDisplaysOn

/-! ### The reading forces `⊥` above `K` -/

variable {K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The reading forces `⊥` above `K`**: on a LOW family with a donor top of grade `K` and
`K ≤ k`, the reading implies that every cell of the context and of the donor of grade in
`(K, k]` is labelled `⊥` (`ProfileTower.LowReading.face_label_eq_bot`). -/
theorem LowReadingFamily.label_eq_bot (hF : IsLowFamily K t' tb p o r)
    (hread : LowReadingFamily K t' tb p o r) {z : Fin tb.card} (hz : tb.label z = ⊤)
    (hzK : tb.toCellScheme.grade z = K) (hKk : K ≤ k) :
    (∀ x : Fin t'.card, K < t'.toCellScheme.grade x → t'.toCellScheme.grade x ≤ k →
      t'.label x = ⊥) ∧
    ∀ x : Fin tb.card, K < tb.toCellScheme.grade x → tb.toCellScheme.grade x ≤ k →
      tb.label x = ⊥ := by
  have hK0 := hF.grade_pos
  obtain ⟨g, rfl⟩ : ∃ g, K = g + 1 := ⟨K - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = g + 1 + j := ⟨k - (g + 1), by omega⟩
  exact ProfileTower.LowReading.face_label_eq_bot (hread hF g j rfl rfl z hz hzK)

/-- **The reading fails above `K`**: on a LOW family with a donor top of grade `K`, `K ≤ k`,
and a cell of the context or of the donor of grade in `(K, k]` not labelled `⊥`, the reading of
the completed display fails. -/
theorem not_lowReadingFamily (hF : IsLowFamily K t' tb p o r) {z : Fin tb.card}
    (hz : tb.label z = ⊤) (hzK : tb.toCellScheme.grade z = K) (hKk : K ≤ k)
    (hne : (∃ x : Fin t'.card, K < t'.toCellScheme.grade x ∧ t'.toCellScheme.grade x ≤ k ∧
      t'.label x ≠ ⊥) ∨
      ∃ x : Fin tb.card, K < tb.toCellScheme.grade x ∧ tb.toCellScheme.grade x ≤ k ∧
        tb.label x ≠ ⊥) :
    ¬ LowReadingFamily K t' tb p o r := fun hread ↦ by
  obtain ⟨h₁, h₂⟩ := hread.label_eq_bot hF hz hzK hKk
  rcases hne with ⟨x, hxK, hxk, hx⟩ | ⟨x, hxK, hxk, hx⟩
  · exact hx (h₁ x hxK hxk)
  · exact hx (h₂ x hxK hxk)

/-! ### The reading holds exactly when the faces are `⊥` above `K` -/

variable (α) in
/-- **The class of the faces `⊥` above `K`**: the LOW families with a donor top of grade `K`,
`K ≤ k`, and every cell of the context and of the donor of grade in `(K, k]` labelled `⊥`
(no condition when `K = k`). -/
def LowBotClass (K k : ℕ) (t' tb : StageType.{u} α (k + 1)) (_ : StageType.{u} α k)
    (_ _ : Fin t'.card) : Prop :=
  (∃ z, tb.label z = ⊤ ∧ tb.toCellScheme.grade z = K) ∧ K ≤ k ∧
    (∀ x : Fin t'.card, K < t'.toCellScheme.grade x → t'.toCellScheme.grade x ≤ k →
      t'.label x = ⊥) ∧
    ∀ x : Fin tb.card, K < tb.toCellScheme.grade x → tb.toCellScheme.grade x ≤ k →
      tb.label x = ⊥

/-- **The faces `⊥` above `K` give the reading**, at a stage that is zero or a limit
(`ProfileTower.lowReading_of_bot`). -/
theorem lowReadingFamily_of_bot (hα : Order.IsSuccPrelimit α)
    (hl : ∀ x : Fin t'.card, K < t'.toCellScheme.grade x → t'.toCellScheme.grade x ≤ k →
      t'.label x = ⊥)
    (hr : ∀ x : Fin tb.card, K < tb.toCellScheme.grade x → tb.toCellScheme.grade x ≤ k →
      tb.label x = ⊥) : LowReadingFamily K t' tb p o r := by
  intro hF g j hK hk z hz hzK
  subst hK hk
  exact ProfileTower.lowReading_of_bot hα hF.isSourceGapContextAt hF.topGrade_donor _ _
    (ProfileTower.amalgam_label_eq_bot (I := Seed.ofCoatoms hF.isLegal_private hF.isLegal_donor
      hF.face_private hF.face_donor) hl hr)

/-- **The reading holds exactly when the faces are `⊥` above `K`**: at a stage that is zero or a
limit, for a LOW family with a donor top of grade `K` and `K ≤ k`
(`StageType.LowReadingFamily.label_eq_bot`, `StageType.lowReadingFamily_of_bot`). -/
theorem lowReadingFamily_iff (hα : Order.IsSuccPrelimit α) (hF : IsLowFamily K t' tb p o r)
    {z : Fin tb.card} (hz : tb.label z = ⊤) (hzK : tb.toCellScheme.grade z = K) (hKk : K ≤ k) :
    LowReadingFamily K t' tb p o r ↔
      (∀ x : Fin t'.card, K < t'.toCellScheme.grade x → t'.toCellScheme.grade x ≤ k →
        t'.label x = ⊥) ∧
      ∀ x : Fin tb.card, K < tb.toCellScheme.grade x → tb.toCellScheme.grade x ≤ k →
        tb.label x = ⊥ :=
  ⟨fun h ↦ h.label_eq_bot hF hz hzK hKk, fun ⟨hl, hr⟩ ↦ lowReadingFamily_of_bot hα hl hr⟩

/-- **LOW layers on the class of the faces `⊥` above `K`**: the completed display over the LOW
layer with the actual labels (`StageType.hasLowLayersOn_lowReading`,
`StageType.lowReadingFamily_of_bot`). -/
theorem hasLowLayersOn_lowBot : HasLowLayersOn.{u} LowBotClass := by
  intro α K k t' tb p o r hα hF ⟨htop, hKk, hl, hr⟩
  exact hasLowLayersOn_lowReading t' tb p o r hα hF
    ⟨htop, hKk, lowReadingFamily_of_bot hα.isSuccPrelimit hl hr⟩

/-- **LOW displays on the class of the faces `⊥` above `K`**: (R2) for these LOW families. -/
theorem hasLowDisplaysOn_lowBot : HasLowDisplaysOn.{u} LowBotClass :=
  hasLowLayersOn_lowBot.hasLowDisplaysOn

/-- **LOW displays on the class of the faces `⊥` above `K` or of the donors without new tops**:
`StageType.hasLowDisplaysOn_lowBot`, and the exact pinned extension when every donor top avoids
the new point (`StageType.exists_isLowDisplay_of_forall_top_root`). -/
theorem hasLowDisplaysOn_lowBot_or_root :
    HasLowDisplaysOn.{u} fun α K k t' tb p o r ↦ LowBotClass α K k t' tb p o r ∨
      ∀ x, tb.label x = ⊤ → Fin.last k ∉ tb.toCellScheme.scope x := by
  intro α K k t' tb p o r hα hF hS
  rcases hS with hS | hS
  · exact hasLowDisplaysOn_lowBot t' tb p o r hα hF hS
  · exact exists_isLowDisplay_of_forall_top_root hα hF.isLegal_private hF.face_private
      ⟨hF.isLegal_donor, hF.face_donor⟩ hS

end VaughtConjecture.StageType

end

-- VaughtConjecture.Continuation.LowStepLowRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStepLow
-- import VaughtConjecture.MainTheorem.LowDisplayReadingRoute

/-!
# LOW displays on the faces `⊥` above the grade, for every donor

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3) and Layer 6 ("Status:
the hypotheses of the main theorem"); semantic contract, items 4, 5 and 8.

With the tie case for every LOW family (`StageType.IsLowFamily.lowStepTie`), the LOW layer over a
good level is a good level for every donor (`ProfileTower.Lvl.Good.lowNext'`).  The class
`StageType.LowBotClass` asked for a donor top of grade `K` only to make the LOW layer a good
level; the class `StageType.LowBotAllClass` drops it: the LOW families with `K ≤ k` and the
context and the donor labelled `⊥` at every grade in `(K, k]`.

**(R2) on the class of the faces `⊥` above `K`, for every donor**
(`StageType.hasLowLayersOn_lowBotAll`, `StageType.hasLowDisplaysOn_lowBotAll`, compiled in this
repository): the completed display over the LOW layer with the actual labels
(`ProfileTower.lowReading_of_bot`, `ProfileTower.LowReading.exists_isLowLayer`).  Its union with
the donors whose tops avoid the new point (`StageType.hasLowDisplaysOn_lowBotAll_or_root`) remains
on the research branch `research/port-low-padded`.

**Status.**  `StageType.HasLowDisplays` is proved (`StageType.hasLowDisplays_of_padded`, in
`VaughtConjecture.MainTheorem.LowPaddedRoute`, through the padded tower).  The LOW families left
outside the class of this file are those with `K = k + 1` and those with a label other than `⊥` at a
grade in `(K, k]`, `K < k` (for which the completed display carries no separator labelled `⊤`,
`StageType.not_lowReadingFamily`).  The donors without a top of grade `K` are no longer a separate
case.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.StageType

open Finset Label

variable (α : Ordinal.{u}) in
/-- **The class of the faces `⊥` above `K`, for every donor**: the LOW families with `K ≤ k` and
every cell of the context and of the donor of grade in `(K, k]` labelled `⊥` (no condition when
`K = k`). -/
def LowBotAllClass (K k : ℕ) (t' tb : StageType.{u} α (k + 1)) (_ : StageType.{u} α k)
    (_ _ : Fin t'.card) : Prop :=
  K ≤ k ∧
    (∀ x : Fin t'.card, K < t'.toCellScheme.grade x → t'.toCellScheme.grade x ≤ k →
      t'.label x = ⊥) ∧
    ∀ x : Fin tb.card, K < tb.toCellScheme.grade x → tb.toCellScheme.grade x ≤ k →
      tb.label x = ⊥

/-- The class of the faces `⊥` above `K` with a donor top of grade `K` is contained in the class
for every donor. -/
theorem LowBotClass.lowBotAllClass {α : Ordinal.{u}} {K k : ℕ} {t' tb : StageType.{u} α (k + 1)}
    {p : StageType.{u} α k} {o r : Fin t'.card} (h : LowBotClass α K k t' tb p o r) :
    LowBotAllClass α K k t' tb p o r :=
  h.2

/-- **LOW layers on the class of the faces `⊥` above `K`, for every donor**: the completed display
over the LOW layer, a good level by `ProfileTower.Lvl.Good.lowNext'`, with the actual labels
(`ProfileTower.lowReading_of_bot`). -/
theorem hasLowLayersOn_lowBotAll : HasLowLayersOn.{u} LowBotAllClass := by
  intro α K k t' tb p o r hα hF ⟨hKk, hl, hr⟩
  have hK0 := hF.grade_pos
  obtain ⟨g, rfl⟩ : ∃ g, K = g + 1 := ⟨K - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = g + 1 + j := ⟨k - (g + 1), by omega⟩
  exact ProfileTower.LowReading.exists_isLowLayer
    (ProfileTower.lowReading_of_bot
      (I := Seed.ofCoatoms hF.isLegal_private hF.isLegal_donor hF.face_private hF.face_donor)
      hα.isSuccPrelimit hF.isSourceGapContextAt hF.topGrade_donor
      (ProfileTower.lvlZero_good g (by omega))
      ((ProfileTower.lvlZero_good g (by omega)).lowNext' (by omega) hF.isSourceGapContextAt
        hF.topGrade_donor)
      (ProfileTower.amalgam_label_eq_bot hl hr))

/-- **LOW displays on the class of the faces `⊥` above `K`, for every donor**: (R2) for these LOW
families. -/
theorem hasLowDisplaysOn_lowBotAll : HasLowDisplaysOn.{u} LowBotAllClass :=
  hasLowLayersOn_lowBotAll.hasLowDisplaysOn

end VaughtConjecture.StageType

end

-- VaughtConjecture.Continuation.LowFullGradeAll
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowFullGradeDisplay
-- import VaughtConjecture.Continuation.LowStepLowRoute

/-!
# LOW displays at the full grade, for every donor

Roadmap, Layer 3 ((R2), the LOW construction at the grade `K = k + 1`).

The tie case of the LOW step holds at every LOW family (`StageType.IsLowFamily.lowStepTie`: the
tops of the donor raised through a cell labelled `⊤` at their largest grade), so the LOW layer at
the grade `k + 1` needs no donor top of that grade:

* `ProfileTower.Lvl.Good.cappedLift_lowS_seed_top'`: the capped lift from either coatom into the
  LOW layer at the grade `m + 1` for the seed's designations, for every donor;
* `ProfileTower.Lvl.Good.lowNext_top'`: that layer is a good level;
* `StageType.LowFullGradeAllClass` (`K = k + 1`, no other condition),
  `StageType.hasLowLayersOn_fullGradeAll`, `StageType.hasLowDisplaysOn_fullGradeAll`: (R2) for
  every LOW family whose owner has full grade.

## References

The LOW layer is the step of [AFK26] at the owner's grade; the display is that of [Kni26, §4.3].
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The capped lift from either coatom into the LOW layer at the grade `m + 1`, for the LOW
designations of the seed, for every donor** (`ProfileTower.Lvl.Good.cappedLift_lowS_of_tie_top`
with the tie case of every LOW family, `StageType.IsLowFamily.lowStepTie`). -/
theorem Lvl.Good.cappedLift_lowS_seed_top' {L : Lvl I m} (hL : L.Good)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS (lowCat I (m + 1) (lowN I (m + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).rows.CappedLift
      (X := (univ.erase x, m + 1)) (Y := ((univ : Finset (Fin (m + 2))), m + 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  refine hL.cappedLift_lowS_of_tie_top hs htb
    (StageType.IsLowFamily.lowStepTie (hF := ⟨I.isLegal_left, I.isLegal_right,
      I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩)) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    exact ⟨_, rfl, faceCell_right_mem_below (mem_filter.mp ht).2.2⟩
  · rintro f ⟨t, ht, rfl⟩
    exact ⟨_, rfl, faceCell_right_mem_below (StageType.topGrade_le_iff.mp htb t ht)⟩
  · intro i hi hl hit
    obtain ⟨y, rfl⟩ := StageType.exists_faceCell_eq_of_last_notMem I.restrictFace_face_left hl
    rw [StageType.faceCell_faceCell I.restrictFace_left I.restrictFace_right
      I.restrictFace_face_left I.restrictFace_face_right y]
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · rw [StageType.label_faceCell, ← StageType.label_faceCell I.restrictFace_face_left y]
      exact hit
    · rw [StageType.grade_faceCell, ← StageType.grade_faceCell I.restrictFace_face_left y]
      exact hi
  · exact fun f hf ↦ hf
  · exact fun t ht ↦ ⟨t, ht, rfl⟩
  · exact fun t ht htK ↦ mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht, htK⟩, rfl⟩

/-- **The LOW layer at the grade `m + 1` is a good level, for every donor**
(`ProfileTower.Lvl.Good.catNext_succ`, `ProfileTower.Lvl.Good.cappedLift_lowS_seed_top'`). -/
theorem Lvl.Good.lowNext_top' {L : Lvl I m} (hL : L.Good) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1) :
    (L.catNext (lowPred (m + 1) (lowN I (m + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).Good :=
  hL.catNext_succ le_rfl lowPred_withCut_bot fun _ hx ↦ hL.cappedLift_lowS_seed_top' hs htb hx

end VaughtConjecture.ProfileTower

namespace VaughtConjecture.StageType

open Finset

variable (α : Ordinal.{u}) in
/-- **The class of the full grade, for every donor**: the LOW families with `K = k + 1`. -/
def LowFullGradeAllClass (K k : ℕ) (t' _ : StageType.{u} α (k + 1)) (_ : StageType.{u} α k)
    (_ _ : Fin t'.card) : Prop :=
  K = k + 1

/-- **LOW layers on the class of the full grade, for every donor**
(`ProfileTower.exists_isLowLayer_top` over the good level at the grade `k`, its LOW layer good by
`ProfileTower.Lvl.Good.lowNext_top'`). -/
theorem hasLowLayersOn_fullGradeAll : HasLowLayersOn.{u} LowFullGradeAllClass := by
  intro α K k t' tb p o r hα hF hKk
  subst hKk
  exact ProfileTower.exists_isLowLayer_top
    (I := Seed.ofCoatoms hF.isLegal_private hF.isLegal_donor hF.face_private hF.face_donor)
    hα.isSuccPrelimit (ProfileTower.lvlZero_good k le_rfl) hF.isSourceGapContextAt
    hF.topGrade_donor ((ProfileTower.lvlZero_good k le_rfl).lowNext_top' hF.isSourceGapContextAt
      hF.topGrade_donor)

/-- **LOW displays on the class of the full grade, for every donor**: (R2) for every LOW family
whose owner has full grade. -/
theorem hasLowDisplaysOn_fullGradeAll : HasLowDisplaysOn.{u} LowFullGradeAllClass :=
  hasLowLayersOn_fullGradeAll.hasLowDisplaysOn

end VaughtConjecture.StageType

end

-- VaughtConjecture.MainTheorem.LowDisplayComposition
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowFullGradeAll
-- import VaughtConjecture.MainTheorem.LowDisplayRoute

/-!
# LOW displays for the LOW families with `K ≥ k`

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3) and Layer 6 ("Status:
the hypotheses of the main theorem"); semantic contract, items 4, 5 and 8.

The owner of a LOW family `(t', tb)` on `k + 1` points has grade `K ≤ k + 1`
(`StageType.IsLowFamily.grade_le_succ`).  The two cases with `K ≥ k` are compiled here with no
hypothesis (`StageType.hasLowDisplaysOn_ge`):

* `K = k + 1` (the owner of full grade): `StageType.hasLowDisplaysOn_fullGradeAll`;
* `K = k`: `StageType.hasLowDisplaysOn_eq`, from `StageType.hasLowDisplaysOn_lowBotAll` (there is
  no grade in `(K, k]`, so the faces are vacuously `⊥` there).

The case `K < k` is the padded tower (`StageType.hasLowDisplaysOn_lt`); every LOW family has a
LOW display (`StageType.hasLowDisplays_of_padded`, through the separated LOW displays,
`VaughtConjecture.MainTheorem.LowPaddedRoute`).
The earlier conditional forms of this file, from the lifts of the state tower
(`StageType.hasLowDisplays_of_stateTowerLifts`) and from the steps for states above the
controllers (`StageType.hasLowDisplays_of_stateStepsAbove`), whose conclusion
`StageType.HasLowDisplays` is now proved with no hypothesis, remain on the research branch
`research/port-low-padded`.

## References

The LOW construction is that of [AFK26]; the displays and generalized saturation are those of
[Kni26, §4.3].
-/

universe u

namespace VaughtConjecture.StageType

open Finset Label

variable {α : Ordinal.{u}} {k : ℕ}

/-- **The owner of a LOW family has grade at most `k + 1`.** -/
theorem IsLowFamily.grade_le_succ {K : ℕ} {t' tb : StageType.{u} α (k + 1)}
    {p : StageType.{u} α k} {o r : Fin t'.card} (hF : IsLowFamily K t' tb p o r) : K ≤ k + 1 :=
  hF.isSourceGapContextAt.grade_owner ▸ t'.grade_le o

/-- **LOW displays at `K = k`, for every family**: there is no grade in `(K, k]`
(`StageType.hasLowDisplaysOn_lowBotAll`). -/
theorem hasLowDisplaysOn_eq : HasLowDisplaysOn.{u} fun _ K k _ _ _ _ _ ↦ K = k := by
  intro α K k t' tb p o r hα hF hKk
  subst hKk
  exact hasLowDisplaysOn_lowBotAll t' tb p o r hα hF
    ⟨le_rfl, fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _),
      fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩

/-- **LOW displays at `K ≥ k`, for every family** (`K = k + 1`:
`StageType.hasLowDisplaysOn_fullGradeAll`; `K = k`: `StageType.hasLowDisplaysOn_eq`). -/
theorem hasLowDisplaysOn_ge : HasLowDisplaysOn.{u} fun _ K k _ _ _ _ _ ↦ k ≤ K := by
  intro α K k t' tb p o r hα hF hkK
  rcases Nat.lt_or_eq_of_le (hF.grade_le_succ) with hlt | heq
  · exact hasLowDisplaysOn_eq t' tb p o r hα hF (by omega)
  · exact hasLowDisplaysOn_fullGradeAll t' tb p o r hα hF heq

end VaughtConjecture.StageType

end

-- VaughtConjecture.MainTheorem.LowPaddedRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowPaddedReading
-- import VaughtConjecture.MainTheorem.LowDisplayComposition

/-!
# LOW displays for every LOW family, through the padded tower

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3) and Layer 6 ("Status:
the hypotheses of the main theorem"); semantic contract, items 4, 5 and 8.

**LOW layers and LOW displays at `K < k`** (`StageType.hasLowLayersOn_lt`,
`StageType.hasLowDisplaysOn_lt`, compiled in this repository).  For a LOW family `(t', tb)` with
`K = g + 1 < k = g + J + 2`, the padded tower of the LOW clause over the proper donor fields of
every grade, over the levels from the grade `0` at `g` on the seed of the family, reads the actual
state (`ProfileTower.exists_isLowLayer_pTower`): its lifts are the steps for states at every grade
from `K` to `k` (`ProfileTower.stateCatStep_lowAll_seed`).  The display is legal, its faces are
the private context and the donor with their labels, and its LOW layer at `K` has a separator
labelled by a proper label and `⊤`.

**LOW displays for every LOW family** (`StageType.hasLowDisplays_of_padded`, compiled in this
repository).  The statement is `StageType.HasLowDisplays`, with no hypothesis.  So are its
stronger forms, through which it is proved: LOW layers (`StageType.hasLowLayers_of_padded`:
`K < k` by the padded tower, `K = k` by `StageType.hasLowLayersOn_eq`, `K = k + 1` by
`StageType.hasLowLayersOn_fullGradeAll`), controlled LOW displays
(`StageType.hasControlledLowDisplays_of_padded`) and separated LOW displays
(`StageType.hasSeparatedLowDisplays_of_padded`).  The LOW displays at `K ≥ k` also hold directly
(`StageType.hasLowDisplaysOn_ge`).

**The chain to (R2)** (compiled in this repository): the bounded coatom form for the source-gap
contexts with the lost point last (`Realization.boundedCoatomCutoffDetermination_sourceGapLast`)
and (R2) for receiving models (`Realization.receivingResidualReceiving_of_padded`), through
`Realization.BoundedCoatomCutoffDetermination.of_hasLowDisplays` and
`Realization.receivingResidualReceiving_of_hasLowDisplays`.

**The main theorem with (R2) from the padded tower**
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded`, compiled in this repository):
conditional on (R4) for receiving models and (R3) for receiving models.  Both are proved in
`VaughtConjecture.MainTheorem.GrowthLevelRoute` (`Expansion.receivingStableCappedReceiving_levels`
and `Realization.hollowReceiving_levels`).

## References

The LOW displays serve the proof of [AFK26, Theorem 4.29] for the legal templates of
[AFK26, Definition 4.27], in the version of 5 October 2026; the displays and generalized
saturation are those of [Kni26, §4.3].  In the current draft and the published v1 the
corresponding statements are Theorem 4.36, that `σ[L]` has `ℵ₁` countable models up to
isomorphism and no perfect set of non-isomorphic countable models (Theorem 4.29 of the earlier
version states that the system `K[L]` is a Knight system), and Definition 4.29, which adds to the
pairs `(c, Σ)` of the earlier Definition 4.27 a labelling `p`, lawful with respect to `Σ`, and
relaxes the range bound `i ≤ g(d)` to `i ≤ g(d) + 1`.
-/

universe u w

namespace VaughtConjecture.StageType

open Finset Label

/-- **LOW layers on the LOW families with `K < k`** (`ProfileTower.exists_isLowLayer_pTower` on the
seed of the family), with no condition on the labels of the faces above `K`. -/
theorem hasLowLayersOn_lt : HasLowLayersOn.{u} fun _ K k _ _ _ _ _ ↦ K < k := by
  intro α K k t' tb p o r hα hF hKk
  have hK0 := hF.grade_pos
  obtain ⟨g, rfl⟩ : ∃ g, K = g + 1 := ⟨K - 1, by omega⟩
  obtain ⟨J, rfl⟩ : ∃ J, k = g + J + 2 := ⟨k - (g + 2), by omega⟩
  exact ProfileTower.exists_isLowLayer_pTower
    (I := Seed.ofCoatoms hF.isLegal_private hF.isLegal_donor hF.face_private hF.face_donor)
    hα.isSuccPrelimit hF.isSourceGapContextAt hF.topGrade_donor

/-- **LOW displays on the LOW families with `K < k`.** -/
theorem hasLowDisplaysOn_lt : HasLowDisplaysOn.{u} fun _ K k _ _ _ _ _ ↦ K < k :=
  hasLowLayersOn_lt.hasLowDisplaysOn

/-- **LOW layers on the LOW families with `K = k`** (`StageType.hasLowLayersOn_lowBotAll`; there is
no grade in `(K, k]`, so the faces are vacuously `⊥` there). -/
theorem hasLowLayersOn_eq : HasLowLayersOn.{u} fun _ K k _ _ _ _ _ ↦ K = k := by
  intro α K k t' tb p o r hα hF hKk
  subst hKk
  exact hasLowLayersOn_lowBotAll t' tb p o r hα hF
    ⟨le_rfl, fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _),
      fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩

/-- **LOW layers for every LOW family**: `K < k` through the padded tower
(`StageType.hasLowLayersOn_lt`), `K = k` by `StageType.hasLowLayersOn_eq`, `K = k + 1` by
`StageType.hasLowLayersOn_fullGradeAll`. -/
theorem hasLowLayers_of_padded : HasLowLayers.{u} := by
  intro α K k t' tb p o r hα hF
  rcases lt_trichotomy K k with hlt | heq | hgt
  · exact hasLowLayersOn_lt t' tb p o r hα hF hlt
  · exact hasLowLayersOn_eq t' tb p o r hα hF heq
  · exact hasLowLayersOn_fullGradeAll t' tb p o r hα hF
      (show K = k + 1 by have := hF.grade_le_succ; omega)

/-- **Controlled LOW displays for every LOW family** (`StageType.hasLowLayers_of_padded`,
`StageType.HasLowLayers.hasControlledLowDisplays`). -/
theorem hasControlledLowDisplays_of_padded : HasControlledLowDisplays.{u} :=
  hasLowLayers_of_padded.hasControlledLowDisplays

/-- **Separated LOW displays for every LOW family**
(`StageType.HasControlledLowDisplays.hasSeparatedLowDisplays`). -/
theorem hasSeparatedLowDisplays_of_padded : HasSeparatedLowDisplays.{u} :=
  hasControlledLowDisplays_of_padded.hasSeparatedLowDisplays

/-- **LOW displays for every LOW family**: the separated LOW displays
(`StageType.HasSeparatedLowDisplays.hasLowDisplays`). -/
theorem hasLowDisplays_of_padded : HasLowDisplays.{u} :=
  hasSeparatedLowDisplays_of_padded.hasLowDisplays

end VaughtConjecture.StageType

namespace VaughtConjecture.Realization

/-- **The bounded coatom form for the source-gap contexts with the lost point last**
(`Realization.BoundedCoatomCutoffDetermination.of_hasLowDisplays` with
`StageType.hasLowDisplays_of_padded`). -/
theorem boundedCoatomCutoffDetermination_sourceGapLast :
    BoundedCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h :=
  BoundedCoatomCutoffDetermination.of_hasLowDisplays StageType.hasLowDisplays_of_padded

/-- **(R2) for receiving models** (`Realization.receivingResidualReceiving_of_hasLowDisplays` with
`StageType.hasLowDisplays_of_padded`). -/
theorem receivingResidualReceiving_of_padded : ReceivingResidualReceiving.{u, w} :=
  receivingResidualReceiving_of_hasLowDisplays StageType.hasLowDisplays_of_padded

end VaughtConjecture.Realization

namespace VaughtConjecture.MainTheorem

open FirstOrder Language baseLanguage Realization StageType Expansion

/-- **The thin `ℵ₁` spectrum with (R2) from the padded tower**
(`StageType.hasLowDisplays_of_padded`): conditional on (R4) for receiving models (`hR4`) and (R3)
for receiving models (`hhol`), both proved in `VaughtConjecture.MainTheorem.GrowthLevelRoute`
(`Expansion.receivingStableCappedReceiving_levels`, `Realization.hollowReceiving_levels`). -/
theorem densitySentence_hasThinAlephOneSpectrum_of_padded
    (hR4 : ReceivingStableCappedReceiving.{0})
    (hhol : HollowReceiving.{0, 0} IsReceivingCoverHollowAtBlock) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_lowDisplays hR4 hasLowDisplays_of_padded hhol

end VaughtConjecture.MainTheorem

end

-- VaughtConjecture.MainTheorem.GrowthLevelRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.LevelCarrierContract
-- import VaughtConjecture.MainTheorem.GrowthRelabelStable
-- import VaughtConjecture.MainTheorem.LowPaddedRoute

/-!
# The main theorem through the replicated levels

Roadmap, Layer 3 ((R3) and (R4)) and Layer 6 ("Status: the hypotheses of the main theorem").

These theorems were merged to `main` in the pull request "Growth carriers from re-rendered levels"
(commit `8030d62`), after review, with CI passing on the exact head commit and the standard-axiom
audit.  The route composes compiled statements only:

* the carrier contract at the seed position, `StageType.hasLadderGrowthCarriersStableAtSeed_levels`
  (`VaughtConjecture.MainTheorem.LevelCarrierContract`, from the replicated top level), with no
  hypothesis;
* its transport to every context,
  `StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriersStable`, and (R3) from it,
  `StageType.HasLadderGrowthCarriersStableAtSeed.hasLadderGrowthCarriers`;
* (R3) for receiving models (`Realization.hollowReceiving_levels`), through recognition from the
  ladder (`StageType.HasLadderGrowthCarriers.hasRecognizingGrowthCarriers`), exact carriers
  (`StageType.HasRecognizingGrowthCarriers.hasExactGrowthCarriers`) and
  `Realization.receivingHollowReceiving_of_hasExactGrowthCarriers_pos`;
* (R4) for receiving models (`Expansion.receivingStableCappedReceiving_levels`), through
  `StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers` and
  `Expansion.ReceivingStableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin`;
* (R2) for receiving models from the padded tower
  (`Realization.receivingResidualReceiving_of_padded`, inside
  `MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded`).

The thin `ℵ₁` spectrum of the density sentence is then
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels`, with no hypothesis.

On all countable carriers, the same three proofs instantiate
`MainTheorem.vaughtCounterexample_allCarriers_of_receivingModels'`:
`MainTheorem.vaughtCounterexample_allCarriers` (a countable relational language and a sentence),
and `MainTheorem.vaughtCounterexample_allCarriers_densitySentence` (the same statement for the
sentence `baseLanguage.densitySentence` itself, with its absence of finite models,
`MainTheorem.infinite_of_realize_densitySentence`).  Satisfaction is `Sentenceω.Realize` on the
carrier and isomorphism is `Language.Equiv`.  The carriers are those of an arbitrary universe `w`;
`MainTheorem.exists_mem_modelsOf_densitySentence_equiv` instantiates the statement at a universe
variable.

**Dependency record.**  The review scope is the whole import closure of this module.  Along the
compiled chain:

| Declarations | Record |
| --- | --- |
| `StageType.hasLadderGrowthCarriersStableAtSeed_levels` | about the levels |
| `Seed.lvRep_isLegalBelowFullGrade_seedChoice'` (`SeedLevelTopFacts`) | about the levels |
| `Seed.hasExtendingLabelLevel_rep` (`LevelExtendingLabel`) | about the levels |
| `Seed.exists_lvRepCarrier` (`LevelCarrier`) | about the levels |
| `Seed.seedHeightLevel`, `Seed.seedBlockBound'` (`SeedLevelChoice`) | about the levels |
| `StageType.hasLadderGrowthCarriersStable_of_seed` (relabelling) | construction-free |
| `StageType.HasLadderGrowthCarriers.hasRecognizingGrowthCarriers` | construction-free |
| `StageType.HasRecognizingGrowthCarriers.hasExactGrowthCarriers` | construction-free |
| `Realization.receivingHollowReceiving_of_hasExactGrowthCarriers_pos` | construction-free |
| `StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers` | construction-free |
| `ReceivingStableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin` | construction-free |
| `MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded` ((R2)) | construction-free |

"About the levels" means the statement or its proof names the replicated levels of
`VaughtConjecture.MainTheorem.ReplicatedLevel` and the modules above it; "construction-free" means
the statement quantifies over every carrier and the proof does not name a construction.  The
levels also use facts of the attachment from the earlier replicated scheme (the attachment cells
and admission predicate of `VaughtConjecture.MainTheorem.ReplicatedCompletion`, the compressed
labels of `VaughtConjecture.MainTheorem.ReplicatedLabel`, the mirror of
`VaughtConjecture.Extension.AttachmentMirror`, the lifts of
`VaughtConjecture.Extension.ReplicatedAttachedLift`).

## References

The growth construction is that of [Kni26, §4].
-/

universe u w

namespace VaughtConjecture

open StageType Realization MainTheorem FirstOrder Language baseLanguage

/-- **(R3) for receiving models through the replicated levels** (merged after review, commit
`8030d62`): the carrier contract at the seed position
(`StageType.hasLadderGrowthCarriersStableAtSeed_levels`) gives ladder carriers, hence recognizing
and exact carriers, hence (R3)
(`Realization.receivingHollowReceiving_of_hasExactGrowthCarriers_pos`). -/
theorem Realization.hollowReceiving_levels :
    HollowReceiving.{u, w} IsReceivingCoverHollowAtBlock :=
  receivingHollowReceiving_of_hasExactGrowthCarriers_pos
    (hasLadderGrowthCarriersStableAtSeed_levels.hasLadderGrowthCarriers
      |>.hasRecognizingGrowthCarriers |>.hasExactGrowthCarriers)

/-- **(R4) for receiving models through the replicated levels** (merged after review, commit
`8030d62`): the carrier contract at the seed position, transported to every context, gives stable
growth carriers at every block (`StageType.HasLadderGrowthCarriersStable.hasStableGrowthCarriers`),
hence (R4)
(`Expansion.ReceivingStableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin`). -/
theorem Expansion.receivingStableCappedReceiving_levels :
    Expansion.ReceivingStableCappedReceiving.{w} :=
  Expansion.ReceivingStableCappedReceiving.of_hasStableGrowthCarriers_gradedCapMargin fun ξ _ ↦
    hasLadderGrowthCarriersStableAtSeed_levels.hasLadderGrowthCarriersStable
      |>.hasStableGrowthCarriers ξ

/-- **The thin `ℵ₁` spectrum of the density sentence through the replicated levels** (merged after
review, commit `8030d62`): `MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded` ((R2) for
receiving models from the padded tower) with (R4) `Expansion.receivingStableCappedReceiving_levels`
and (R3) `Realization.hollowReceiving_levels`. -/
theorem MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_padded Expansion.receivingStableCappedReceiving_levels
    Realization.hollowReceiving_levels

/-! ### All countable carriers -/

/-- **A thin uncountable infinitary class on all countable carriers**, with no hypothesis:
`MainTheorem.vaughtCounterexample_allCarriers_of_receivingModels'` with (R4)
`Expansion.receivingStableCappedReceiving_levels`, (R2)
`Realization.receivingResidualReceiving_of_padded` and (R3) `Realization.hollowReceiving_levels`.
There are a countable relational language and a sentence of `L_{ω₁,ω}` whose models coded on `ℕ`
have exactly `ℵ₁` isomorphism classes with no perfect set of pairwise nonisomorphic ones, whose
countable models on the carriers of the universe `w` also have exactly `ℵ₁` isomorphism classes,
for which the library's perfect-set dichotomy on all coded tiers fails, and every countable model
of which, on a carrier in `w`, is isomorphic to a coded one.  The sentence is
`baseLanguage.densitySentence`; `MainTheorem.vaughtCounterexample_allCarriers_densitySentence`
states this for it by name, together with its absence of finite models. -/
theorem MainTheorem.vaughtCounterexample_allCarriers :
    ∃ (L : Language.{0, 1}) (_ : L.IsRelational) (_ : Countable (Σ n, L.Relations n))
      (φ : L.Sentenceω), HasThinAlephOneSpectrum φ ∧
        HasThinAlephOneSpectrumOnCountableCarriers.{w} φ ∧ ¬ φ.PerfectSetDichotomyAllCountable ∧
        ∀ (M : Type w) [L.Structure M] [Countable M], φ.Realize M →
          ∃ c : StructureSpace L, c ∈ ModelsOf φ ∧
            Nonempty (@Language.Equiv L M ℕ _ c.toStructure) :=
  vaughtCounterexample_allCarriers_of_receivingModels'
    Expansion.receivingStableCappedReceiving_levels Realization.receivingResidualReceiving_of_padded
    Realization.hollowReceiving_levels

/-- **The density sentence on all countable carriers**, with no hypothesis: the statement of
`MainTheorem.vaughtCounterexample_allCarriers` for the sentence `baseLanguage.densitySentence`,
together with its absence of finite models on the carriers of `w`
(`MainTheorem.infinite_of_realize_densitySentence`).  The spectrum on `ℕ` is
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_receivingModels'` with the same three
proofs as `MainTheorem.vaughtCounterexample_allCarriers`; the isomorphism with a coded model is
`MainTheorem.exists_mem_modelsOf_densitySentence_equiv_of_capToModel` with
`MainTheorem.capToModel`. -/
theorem MainTheorem.vaughtCounterexample_allCarriers_densitySentence :
    HasThinAlephOneSpectrum densitySentence.{0} ∧
      HasThinAlephOneSpectrumOnCountableCarriers.{w} densitySentence.{0} ∧
      ¬ densitySentence.{0}.PerfectSetDichotomyAllCountable ∧
      (∀ (M : Type w) [baseLanguage.{0}.Structure M], densitySentence.Realize M → Infinite M) ∧
      ∀ (M : Type w) [baseLanguage.{0}.Structure M] [Countable M], densitySentence.Realize M →
        ∃ c : StructureSpace baseLanguage.{0}, c ∈ ModelsOf densitySentence.{0} ∧
          Nonempty (@Language.Equiv baseLanguage.{0} M ℕ _ c.toStructure) :=
  have hs := densitySentence_hasThinAlephOneSpectrum_of_receivingModels'
    Expansion.receivingStableCappedReceiving_levels Realization.receivingResidualReceiving_of_padded
    Realization.hollowReceiving_levels
  have hinf (M : Type w) [baseLanguage.{0}.Structure M] (h : densitySentence.Realize M) :
      Infinite M :=
    infinite_of_realize_densitySentence h
  have hred (M : Type w) [baseLanguage.{0}.Structure M] [Countable M]
      (h : densitySentence.Realize M) :
      ∃ c : StructureSpace baseLanguage.{0}, c ∈ ModelsOf densitySentence.{0} ∧
        Nonempty (@Language.Equiv baseLanguage.{0} M ℕ _ c.toStructure) :=
    exists_mem_modelsOf_densitySentence_equiv_of_capToModel capToModel h
  ⟨hs, hs.onCountableCarriers hred,
    hs.not_perfectSetDichotomyAllCountable fun M _ _ h ↦ hinf M h, hinf, hred⟩

/-- **A countable model on a carrier in any universe is isomorphic to a coded model**: the last
clause of `MainTheorem.vaughtCounterexample_allCarriers_densitySentence` at the universe variable
`v`, for a countable model `M : Type v` of the density sentence, with no hypothesis.  It is the
compile test that the statement on all countable carriers holds in every carrier universe. -/
theorem MainTheorem.exists_mem_modelsOf_densitySentence_equiv.{v} (M : Type v)
    [baseLanguage.{0}.Structure M] [Countable M] (h : densitySentence.Realize M) :
    ∃ c : StructureSpace baseLanguage.{0}, c ∈ ModelsOf densitySentence.{0} ∧
      Nonempty (@Language.Equiv baseLanguage.{0} M ℕ _ c.toStructure) :=
  vaughtCounterexample_allCarriers_densitySentence.{v}.2.2.2.2 M h

end VaughtConjecture

end
