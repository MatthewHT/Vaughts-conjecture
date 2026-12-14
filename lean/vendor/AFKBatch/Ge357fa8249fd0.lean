-- Modified for the finitary Vaught project. Combined upstream modules in sections and adjusted imports.
-- See vendor/README.md for provenance and licensing.
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import AFKBatch.G6501b5f622da2
import AFKBatch.G9f2121f25062a
import AFKBatch.G00a8ce34eb7c1
import AFKBatch.G2fbf0719f4b32
import AFKBatch.Gede2e8602cda1
import AFKBatch.G348036b02106f
import AFKBatch.Gdd578a1b86c7f
import AFKBatch.Ge511a2af664c6


-- VaughtConjecture.Continuation.H2OwnerOne
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import Mathlib.Data.Fin.VecNotation
-- import Mathlib.Tactic.FinCases
-- import VaughtConjecture.Continuation.H2One
-- import VaughtConjecture.Continuation.H2Two
-- import VaughtConjecture.Continuation.SourceGapOwnerPartnerObstruction

/-!
# Owner lowering at grade `1` on two points

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved: a refutation at a legal context and the weakened provision that
replaces it.

Owner lowering at the grade `1` (`FieldAdmission.OwnerLowering … o r 1 …`) is the hypothesis
`hOL` of `H2.stateAdmission_one`.  This file shows that it does **not** follow from legality and
the source-gap clauses at grade `1`.

**The obstruction** (`H2.le_frontierAt_one`, `H2.not_ownerLowering_one_of_label_ne_top`).  In a
source-gap context of grade `1` the owner `o` and the lost top `r` are labelled `⊤`, so locality of
the label of the context at the owner forces every cell `a` of grade `1` labelled below `⊤` to be
read by the owner below the lost top.  In every lawful labelling `W`, locality at the owner then
gives `min (W a) (W o) ≤ min (W r) (W o)`, and when the owner is the only cell of its graded index,
availability gives `W a ≤ W o`; so the frontier `min (W o) (W r)` is at least `W a`.  For a cell
`a` of the common face, `W a` is prescribed by the donor face; a donor face with a value above the
cap there forbids a frontier at most the cap, and owner lowering fails.  The strict source gaps
constrain only the cells labelled `⊤`, so they do not exclude such a cell.  The proof of
`FieldAdmission.ownerLowering_of_isLegal` avoids this by capping the cells of the top grade `K`,
which at `K = 1` include the cells of grade `1` of the common face.

**The instance** (`OwnerGradeOne.ctx`, `OwnerGradeOne.isLegal_ctx`).  On two points with the
interval plan, four cells:

| cell | scope  | grade | row on the cells `0`–`2`  | label |
|------|--------|-------|---------------------------|-------|
| 0    | `{0}`  | 1     | `(2, ω + 2, ω·2 + 2)`     | `⊥`   |
| 1    | `{1}`  | 1     | the same                  | `⊤`   |
| 2    | `univ` | 1     | the same                  | `⊤`   |
| 3    | `univ` | 2     | `⊥`                       | `⊥`   |

The lawful labellings are `(a, b, c, ⊥)` with `a ≤ b ≤ c` self-visible at `1`
(`OwnerGradeOne.isLawful_lab`, `OwnerGradeOne.conditions_univ`).  With owner `2`, lost top `1` and
lost point `1`, it is a source-gap context of grade `1` along every root on the point `0`
(`OwnerGradeOne.isSourceGapContextAt_ctx`): the gap at the owner is `ω + 2 < ω·2 + 2`, and every
cell labelled `⊤` contains the lost point.

**The refutation** (`OwnerGradeOne.not_ownerLowering_one`,
`OwnerGradeOne.exists_not_ownerLowering_one`).  The face on `{0}` is the cell `0` alone; its
labelling `(1)` is lawful, so it extends to a lawful labelling of every legal donor with this face
(bountifulness at the cap `⊥`).  At the cap `⊥` that donor face agrees on the root with every
context face, and its value `1` at the cell `0`, labelled `⊥` in the context, is above the cap.  So
owner lowering at the grade `1` fails at this legal context **for every legal donor** with the same
root face, the context itself among them.  What is refuted is the clause `OwnerLowering … 1 …` at
this context; donor raising and the other inputs of `H2.stateAdmission_one` are not addressed.
The refutations of this file concern the full labellings (`rows.IsLawful`); the engine of top
grade `1` runs on the grade-`1` faces (`H2.LawfulOne`), between which the clause is an admission of
states at both contexts (not compiled in this library).

**Owner lowering below the designated tops** (`H2.OwnerLoweringBelow`,
`H2.selfLow_isStateAdmissionGap_of_below`, `H2.stateAdmission_one_of_below`).  The donor provision
of the clause uses owner lowering only through the designated tops: below the cap the frontier of
the lowered face is that of the context face (agreement capped at `h`), and at or above the cap it
must be at most the designated top.  So owner lowering may be weakened to owner lowering below the
designated tops: the frontier of the lowered face at most every designated top `t` of the donor
face at least `h` with `visibilityReplace K K (Lo.sup g) < g t`.  With it in place of owner
lowering, the clause is an admission of states under donor raising with the gap
(`H2.DonorRaisingGap`).  At the context above, with itself as donor and the designated tops among
the cells `1` and `2`, donor raising and owner lowering below the designated tops hold
(`OwnerGradeOne.donorRaising_ctx`, `OwnerGradeOne.ownerLoweringBelow_ctx`), so the clause is an
admission of states there (`OwnerGradeOne.isStateAdmission_ctx`) although owner lowering fails.

**The clause is not an admission at every context of grade `1`** (`OwnerGradeOneTop.ctx`,
`OwnerGradeOneTop.not_isStateAdmission_designated`).  A second legal context on two points, with the
root cell `0` labelled `⊤` and a cell `3` of graded index `(univ, 2)`, labelled `⊥`, whose row reads
every cell at `2`: in every lawful labelling the cell `3` lies below the lost top `1` (locality at
`3`, the grade of `1` being below that of `3`), the lost top below the root cell, and the root cell
below the owner.  At a cap `h` with finite part `1` (here `h = 1`), a context face at least `h` at
the cell `3` forces every face agreeing with it capped at `h` to be at least `h` at `3`, hence at
least `h + 1` there (the cell `3` is self-visible at `2`), hence above `h` at the lost top and at
the owner.  A donor face with the lost top at exactly `h` and the cell `3` at `⊥` then admits no
lowered face with frontier at most its lost top.  With the designation of the clause at two points
(the designated cells the cells labelled below `⊤`, the designated tops containing every cell
labelled `⊤` of grade at most `1`, off the root and not determined by the root), the donor provision
of the clause fails at the cap `1`: the clause is **not an admission of states** at this legal
context with itself as donor, and owner lowering below the designated tops fails there.  So no form
of owner lowering serves at grade `1` in general; the root cell here is labelled `⊤`, so the cells
of the root are not all designated cells.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

/-! ### The obstruction at grade `1` -/

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-- **The frontier at grade `1` is at least every cell labelled below `⊤`** of grade `1`, in every
lawful labelling `f` of a source-gap context of grade `1` whose owner is the only cell of its
graded index.  The label of the context is `⊤` at the owner and at the lost top, so locality of
the label at the owner reads such a cell `a` below the lost top; locality of `f` at the owner then
gives `min (f a) (f o) ≤ min (f r) (f o)`, and availability gives `f a ≤ f o`. -/
theorem le_frontierAt_one {k n : ℕ} {t' : StageType.{u} α k} {g₀ : Fin n ↪ Fin k} {l : Fin k}
    {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt 1 g₀ l o r)
    (honly : ∀ u, t'.toCellScheme.gradedIndex u = t'.toCellScheme.gradedIndex o → u = o)
    {f : Fin t'.card → Label.{u}} (hf : t'.rows.IsLawful f) {a : Fin t'.card}
    (ha : t'.label a ≠ ⊤) (hga : t'.toCellScheme.grade a = 1) :
    f a ≤ frontierAt o r 1 f := by
  have hgr1 : t'.toCellScheme.grade r ≤ 1 := hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost
  have hgr : t'.toCellScheme.grade r = 1 :=
    le_antisymm hgr1 (t'.isWellFormed.isWellFormed.grade_pos r)
  have hbelow (d : Fin t'.card) (hd : t'.toCellScheme.grade d ≤ 1) :
      d ∈ t'.toCellScheme.below (t'.toCellScheme.gradedIndex o) :=
    (CellScheme.mem_below _).mpr ⟨show t'.toCellScheme.scope d ⊆ t'.toCellScheme.scope o by
      rw [hs.scope_owner]; exact subset_univ _,
      show t'.toCellScheme.grade d ≤ t'.toCellScheme.grade o by rw [hs.grade_owner]; exact hd⟩
  set x := t'.rows.row o ⟨r, hbelow r hgr1⟩
  set y := t'.rows.row o ⟨a, hbelow a hga.le⟩
  -- the label of the context reads `a` below the lost top
  have hyx : y ≤ x := by
    obtain ⟨g, σ, hw, he⟩ := t'.isLawful.locality o
    have er := he ⟨r, hbelow r hgr1⟩
    have ea := he ⟨a, hbelow a hga.le⟩
    change min (t'.label r) (t'.label o) = min (σ x) (g (t'.toCellScheme.grade r)) at er
    change min (t'.label a) (t'.label o) = min (σ y) (g (t'.toCellScheme.grade a)) at ea
    rw [hs.label_lost, hs.label_owner, min_self, eq_comm, _root_.min_eq_top] at er
    rw [hs.label_owner, min_top_right, hga, ← hgr, er.2, min_top_right] at ea
    by_contra hxy
    exact ha (ea.trans (top_le_iff.mp (er.1 ▸ hw.monotone (not_le.mp hxy).le)))
  -- locality and availability at the owner
  have hloc := (hf.locality o).le_of_le (d := ⟨a, hbelow a hga.le⟩) (d' := ⟨r, hbelow r hgr1⟩)
    hyx (by rw [hgr, hga])
  change min (f a) (f o) ≤ min (f r) (f o) at hloc
  obtain ⟨u, hu, hau⟩ := hf.availability a o (by rw [hs.scope_owner]; exact subset_univ _)
    (hga.trans hs.grade_owner.symm)
  rw [honly u hu] at hau
  rw [min_eq_left hau] at hloc
  exact le_min hau ((hloc.trans (min_le_left _ _)).trans (le_visibilityReplace (by omega) _))

/-- **Owner lowering at grade `1` fails** at a source-gap context of grade `1` whose owner is the
only cell of its graded index, as soon as a cell `i` of the common face of grade `1`, labelled
below `⊤`, takes in some lawful donor face a value above a cap `h` at which the donor face agrees
on the face with some lawful context face: a lowered context face has the value of the donor face
at `i`, which is at most the frontier (`H2.le_frontierAt_one`), which would be at most `h`. -/
theorem not_ownerLowering_one_of_label_ne_top {k n m n' : ℕ} {t' : StageType.{u} α k}
    {g₀ : Fin n' ↪ Fin k} {l : Fin k} {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt 1 g₀ l o r)
    (honly : ∀ u, t'.toCellScheme.gradedIndex u = t'.toCellScheme.gradedIndex o → u = o)
    {f : Fin n ↪ Fin k} {s : StageType.{u} α n} (ht : restrictFace f t' = some s)
    {tb : StageType.{u} α m} {gb : Fin n ↪ Fin m} (htb : restrictFace gb tb = some s)
    {i : Fin s.card} (hi : s.label i ≠ ⊤) (hgi : s.toCellScheme.grade i = 1) {h : Label.{u}}
    (hh : IsSelfVisible 1 h) {L : Fin t'.card → Label.{u}} (hL : t'.rows.IsLawful L)
    {G : Fin tb.card → Label.{u}} (hG : tb.rows.IsLawful G)
    (hroot : ∀ j, min (G (faceCell htb j)) h = min (L (faceCell ht j)) h)
    (hlt : h < G (faceCell htb i)) :
    ¬ OwnerLowering (faceCell ht) (faceCell htb) o r 1 t'.rows.IsLawful tb.rows.IsLawful := by
  intro hOL
  obtain ⟨W, hW, hWr, -, hF⟩ := hOL hh hL hG hroot
  have hle := le_frontierAt_one hs honly hW (a := faceCell ht i)
    (by rw [label_faceCell]; exact hi) (by rw [grade_faceCell]; exact hgi)
  rw [hWr i] at hle
  exact absurd (hle.trans hF) (not_le.mpr hlt)

/-! ### Owner lowering below the designated tops -/

section Below

variable {ιC ιD ιR : Type*} {rc : ιR → ιC} {rd : ιR → ιD} {K : ℕ}

variable (rc rd) in
/-- **Owner lowering below the designated tops** `Tops`: a lawful context face and a lawful donor
face `g` agreeing with it on the root capped at `h` give a lawful context face with the root of
the donor face, agreeing with the context face capped at `h`, whose frontier is at most every
designated top `t` of `g` at least `h` and above the replaced maximum of the designated cells `Lo`
(`visibilityReplace K K (Lo.sup g) < g t`, the antecedent of `H2.SelfLowG`).  It follows from owner
lowering (`H2.ownerLoweringBelow_of_ownerLowering`) and is what the donor provision of the clause
uses. -/
def OwnerLoweringBelow (o r : ιC) (K : ℕ) (C : (ιC → Label.{u}) → Prop)
    (D : (ιD → Label.{u}) → Prop) (Lo Tops : Finset ιD) : Prop :=
  ∀ {h : Label.{u}}, IsSelfVisible K h → ∀ {L : ιC → Label.{u}} {g : ιD → Label.{u}}, C L → D g →
    (∀ x, min (g (rd x)) h = min (L (rc x)) h) →
    ∃ W : ιC → Label.{u}, C W ∧ (∀ x, W (rc x) = g (rd x)) ∧ (∀ d, min (W d) h = min (L d) h) ∧
      ∀ t ∈ Tops, h ≤ g t → visibilityReplace K K (Lo.sup g) < g t → frontierAt o r K W ≤ g t

/-- Owner lowering gives owner lowering below every designation. -/
theorem ownerLoweringBelow_of_ownerLowering {o r : ιC} {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} (hOL : OwnerLowering rc rd o r K C D) (Lo Tops : Finset ιD) :
    OwnerLoweringBelow rc rd o r K C D Lo Tops := fun hh _ _ hL hg hroot ↦ by
  obtain ⟨W, hW, hWr, hWL, hWF⟩ := hOL hh hL hg hroot
  exact ⟨W, hW, hWr, hWL, fun _ _ ht _ ↦ hWF.trans ht⟩

/-- **The clause is an admission of states** under the order law at the owner, the frontier bound
at the root cells `A`, donor raising with the gap, and owner lowering below the designated tops (in
place of owner lowering, `H2.selfLow_isStateAdmissionGap`).  Below the cap the frontier of the
lowered face is that of the context face, by agreement capped at `h`; at or above the cap it is at
most the designated top. -/
theorem selfLow_isStateAdmissionGap_of_below {o r : ιC} {C : (ιC → Label.{u}) → Prop}
    {D : (ιD → Label.{u}) → Prop} {Lo Tops : Finset ιD} (A : Set ιR)
    (hCo : ∀ f, C f → IsSelfVisible K (f o))
    (hCF : ∀ f, C f → ∀ a ∈ A, frontierAt o r K f ≤ f (rc a))
    (hDR : DonorRaisingGap rc rd K C D A Lo Tops)
    (hOL : OwnerLoweringBelow rc rd o r K C D Lo Tops) :
    IsStateAdmission rc rd K C D (SelfLowG o r K Lo Tops) where
  bot := fun _ _ h ↦ absurd h (by simp)
  comp := fun {σ} hσ hσ0 hc {L R} h t ht hlt ↦ by
    have hlt' : visibilityReplace K K (Lo.sup R) < R t := by
      by_contra hcon
      refine hlt.not_ge ?_
      have hc' : R t ≤ visibilityReplace K K (Lo.sup R) := not_lt.mp hcon
      calc σ (R t) ≤ σ (visibilityReplace K K (Lo.sup R)) := hσ hc'
        _ = visibilityReplace K K (σ (Lo.sup R)) := hc _
        _ ≤ visibilityReplace K K (Lo.sup fun z ↦ σ (R z)) :=
          monotone_visibilityReplace le_rfl (le_sup_comp hσ0 R)
    have := hσ (h t ht hlt')
    refine le_trans (le_of_eq ?_) this
    rw [frontierAt, frontierAt, hσ.map_min, hc]
  context := fun {h} hh {L f R} hL hR hy hadm hf hfL ↦ by
    have hroot (x : ιR) : min (f (rc x)) h = min (R (rd x)) h := by rw [hfL, hy]
    have hsv : IsSelfVisible K (frontierAt o r K f) :=
      (hCo f hf).min (visibilityReplace_self_visibilityReplace le_rfl (f r))
    have hgap : ∀ t ∈ Tops, visibilityReplace K K (Lo.sup R) < R t →
        min (frontierAt o r K f) h ≤ R t := fun t ht hlt ↦ by
      rw [frontierAt_cap (o := o) (r := r) hh hfL]
      exact (min_le_left _ _).trans (hadm t ht hlt)
    obtain ⟨W, hW, hWr, hWR, hWt⟩ := hDR hh hsv hR hf hroot (hCF f hf) hgap
    refine ⟨W, hW, hWr, hWR, fun t ht hlt ↦ ?_⟩
    by_cases hRt : R t < h
    · have hWt' : W t = R t := Label.eq_of_min_eq_of_lt (hWR t).symm hRt
      rw [hWt'] at hlt ⊢
      have hsup := sup_eq_of_lt_cap (Lo := Lo) hWR hRt hlt
      have horig := hadm t ht (by rw [hsup]; exact hlt)
      have hFF : frontierAt o r K f = frontierAt o r K L :=
        Label.eq_of_min_eq_of_lt (frontierAt_cap (o := o) (r := r) hh hfL).symm (horig.trans_lt hRt)
      rw [hFF]
      exact horig
    · rcases hWt t ht (not_lt.mp hRt) with h1 | h1
      · exact h1
      · exact absurd hlt (not_lt.mpr h1)
  donor := fun {h} hh {L R f} hL hR hy hadm hf hfR ↦ by
    have hroot (x : ιR) : min (f (rd x)) h = min (L (rc x)) h := by rw [hfR, hy]
    obtain ⟨W, hW, hWr, hWL, hWF⟩ := hOL hh hL hf hroot
    refine ⟨W, hW, hWr, hWL, fun t ht hlt ↦ ?_⟩
    by_cases hRt : R t < h
    · have hft : f t = R t := Label.eq_of_min_eq_of_lt (hfR t).symm hRt
      rw [hft] at hlt ⊢
      have hsup := sup_eq_of_lt_cap (Lo := Lo) hfR hRt hlt
      have horig := hadm t ht (by rw [hsup]; exact hlt)
      have hFW : frontierAt o r K W = frontierAt o r K L :=
        Label.eq_of_min_eq_of_lt (frontierAt_cap (o := o) (r := r) hh hWL).symm
          (horig.trans_lt hRt)
      rw [hFW]
      exact horig
    · have hft : h ≤ f t := by
        have e := hfR t
        rw [min_eq_right (not_lt.mp hRt)] at e
        exact min_eq_right_iff.mp e
      exact hWF t ht hft hlt

end Below

/-- **The state-level provisions at grade `1`**, from donor raising with the gap and owner lowering
below the designated tops at the grade `1` (both hypotheses); owner lowering itself
(`H2.stateAdmission_one`) fails at some legal contexts (`OwnerGradeOne.not_ownerLowering_one`). -/
theorem stateAdmission_one_of_below {t' : StageType.{u} α 2} {n : ℕ}
    {g : Fin n ↪ Fin 1} {l : Fin 2} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt 1 (g.trans Fin.castSuccEmb) l o r) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α 2}
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)}
    {A : Set (Fin p.card)}
    (hA : ∀ a ∈ A, p.label a = ⊤ ∧ l ∉ t'.toCellScheme.scope (StageType.faceCell hp a))
    (hDR : DonorRaisingGap (StageType.faceCell hp) (StageType.faceCell htbp) 1 t'.rows.IsLawful
      tb.rows.IsLawful A Lo Tops)
    (hOL : OwnerLoweringBelow (StageType.faceCell hp) (StageType.faceCell htbp) o r 1
      t'.rows.IsLawful tb.rows.IsLawful Lo Tops) :
    IsStateAdmission (StageType.faceCell hp) (StageType.faceCell htbp) 1 t'.rows.IsLawful
      tb.rows.IsLawful (SelfLowG o r 1 Lo Tops) := by
  refine selfLow_isStateAdmissionGap_of_below A (fun f hf ↦ ?_) (fun f hf a ha ↦ ?_) hDR hOL
  · have := hf.orderly o
    rwa [hs.grade_owner] at this
  · exact hs.frontier_le hf ((StageType.label_faceCell hp a).trans (hA a ha).1) (hA a ha).2

end VaughtConjecture.H2

namespace VaughtConjecture.OwnerGradeOne

open Finset Label CellScheme StageType FieldAdmission
open SeparatedInstance (omegaAddTwo)
open SeparationObstruction (low low_lt_omegaAddTwo)
open OwnerPartner (high omegaAddTwo_lt_high transformsTo_threeLevel_step)
open scoped Ordinal

/-! ### The display -/

/-- The cells on `Fin 2`, with faces the intervals: `0` of scope `{0}`, `1` of scope `{1}`, `2` of
scope `univ`, all of grade `1`, and `3` of scope `univ` and grade `2`. -/
def cells : CellScheme (Fin 4) (Fin 2) :=
  ⟨univ, Geometry.intervalPlan univ, ![{0}, {1}, univ, univ], ![1, 1, 1, 2]⟩

/-- The value read at a cell: `2` at `0`, `ω + 2` at `1`, `ω·2 + 2` at `2`, `⊥` at `3`. -/
noncomputable def val : Fin 4 → Label.{u} := ![low, omegaAddTwo, high, ⊥]

/-- The rows: the dead cell `3` reads `⊥`; every other cell reads `val`. -/
noncomputable def rowValue (s t : Fin 4) : Label.{u} := if s = 3 then ⊥ else val t

/-- The scheme of the display. -/
noncomputable abbrev S : Scheme.{u} 2 := ⟨4, cells, ⟨fun s d ↦ rowValue s d.1⟩⟩

/-- The labelling `(a, b, c, ⊥)`. -/
noncomputable def lab (a b c : Label.{u}) : Fin 4 → Label.{u} := ![a, b, c, ⊥]

private theorem isSelfVisible_low : IsSelfVisible 1 low.{u} :=
  (isSelfVisible_natCast 2).mpr (by decide)

private theorem isSelfVisible_omegaAddTwo : IsSelfVisible 1 omegaAddTwo.{u} :=
  isSelfVisible_coe_add Ordinal.isSuccLimit_omega0.isSuccPrelimit (by omega)

private theorem isSelfVisible_high' : IsSelfVisible 1 high.{u} :=
  OwnerPartner.isSelfVisible_high.mono (by omega)

/-- Every cell other than `3` has grade `1`. -/
private theorem grade_eq_one : ∀ d : Fin 4, d ≠ 3 → cells.grade d = 1 := by decide

/-- The cells below a cell other than `3` are among `0`–`2`. -/
private theorem ne_three_of_le : ∀ s d : Fin 4, s ≠ 3 →
    cells.gradedIndex d ≤ cells.gradedIndex s → d ≠ 3 := by decide

/-- **Lawful sections**: `(a, b, c, ⊥)` is lawful for `a ≤ b ≤ c` self-visible at `1`. -/
theorem isLawful_lab {a b c : Label.{u}} (ha : IsSelfVisible 1 a) (hb : IsSelfVisible 1 b)
    (hc : IsSelfVisible 1 c) (hab : a ≤ b) (hbc : b ≤ c) : S.{u}.rows.IsLawful (lab a b c) where
  orderly d := by
    fin_cases d
    exacts [ha, hb, hc, isSelfVisible_bot _]
  locality s := by
    by_cases hs : s = 3
    · subst hs
      convert TransformsTo.bot _ _ using 1
      funext d
      -- the transformed section at the dead cell `3`
      change min _ (lab a b c 3) = ⊥
      simp [lab]
    · have hm : IsSelfVisible 1 (lab a b c s) := by
        fin_cases s
        exacts [ha, hb, hc, absurd rfl hs]
      refine transformsTo_threeLevel_step (K := 1)
        (fun d : cells.below (cells.gradedIndex s) ↦ (grade_eq_one d.1
          (ne_three_of_le s d.1 hs d.2)).le) (ha.min hm) (hb.min hm) (hc.min hm)
        (min_le_min_right _ hab) (min_le_min_right _ hbc) fun ⟨d, hd⟩ ↦ ?_
      have hd3 := ne_three_of_le s d hs hd
      right
      -- the row of `s` at `d` is `val d`
      change (rowValue s d = low ∧ _) ∨ (rowValue s d = omegaAddTwo ∧ _) ∨
        (rowValue s d = high ∧ _)
      simp only [rowValue, hs, ite_false]
      fin_cases d
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hd3
  availability s t hst hg := by
    have key : ∀ s t : Fin 4, cells.scope s ⊆ cells.scope t → cells.grade s = cells.grade t →
        ∃ u : Fin 4, cells.gradedIndex u = cells.gradedIndex t ∧
          (u = s ∨ (s ≠ 3 ∧ u = 2)) := by decide
    obtain ⟨u, hu, hu'⟩ := key s t hst hg
    refine ⟨u, hu, ?_⟩
    rcases hu' with rfl | ⟨h3, rfl⟩
    · exact le_rfl
    · fin_cases s
      · exact hab.trans hbc
      · exact hbc
      · exact le_rfl
      · exact absurd rfl h3

/-- A lawful section gives lawful labellings below every pair. -/
theorem isLawfulBelow_of_isLawful {w : Fin 4 → Label.{u}} (h : S.{u}.rows.IsLawful w)
    (X : Finset (Fin 2) × ℕ) : S.{u}.rows.IsLawfulBelow X (fun d ↦ w d) :=
  CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun d _ ↦ h.orderly d, fun s _ ↦ h.locality s, fun s t _ hst hg ↦ h.availability s t hst hg⟩

/-- **Lawful sections below `(univ, 1)`**, necessary conditions: self-visible at `1` at `0`–`2`,
and `0` at most `1` at most `2`.  Availability puts `0` and `1` below the cell `2`, the only cell
of graded index `(univ, 1)`, which reads `0` below `1`. -/
theorem conditions_univ {w : Fin 4 → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun d ↦ w d)) :
    IsSelfVisible 1 (w 0) ∧ IsSelfVisible 1 (w 1) ∧ IsSelfVisible 1 (w 2) ∧ w 0 ≤ w 1 ∧
      w 1 ≤ w 2 := by
  obtain ⟨ho, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  have m : ∀ i : Fin 4, i ≠ 3 → cells.gradedIndex i ≤ ((univ : Finset (Fin 2)), 1) := by decide
  have only2 : ∀ u : Fin 4, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
  have below2 : ∀ i : Fin 4, i ≠ 3 → cells.gradedIndex i ≤ cells.gradedIndex 2 := by decide
  -- availability: every cell `i ≠ 3` lies below the cell `2`
  have hav (i : Fin 4) (hi : i ≠ 3) : w i ≤ w 2 := by
    obtain ⟨u, hu, hle⟩ := ha i 2 (m 2 (by decide)) ((below2 i hi).1) (by
      revert i; decide)
    rwa [only2 u hu] at hle
  -- locality at `2`: the row reads `0` below `1`
  have h01 := (hl 2 (m 2 (by decide))).le_of_le (d := ⟨0, below2 0 (by decide)⟩)
    (d' := ⟨1, below2 1 (by decide)⟩)
    (by
      -- the row of `2` is `val`
      change rowValue 2 0 ≤ rowValue 2 1
      simp only [rowValue, show (2 : Fin 4) ≠ 3 by decide, ite_false]
      exact low_lt_omegaAddTwo.le)
    (by rw [grade_eq_one 1 (by decide), grade_eq_one 0 (by decide)])
  change min (w 0) (w 2) ≤ min (w 1) (w 2) at h01
  rw [min_eq_left (hav 0 (by decide)), min_eq_left (hav 1 (by decide))] at h01
  exact ⟨ho 0 (m 0 (by decide)), ho 1 (m 1 (by decide)), ho 2 (m 2 (by decide)), h01,
    hav 1 (by decide)⟩

/-- A section below `X`, extended by `⊥`, is lawful below `X`. -/
private theorem isLawfulBelow_extendBot {X : Finset (Fin 2) × ℕ} {q : cells.below X → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow X q) :
    S.{u}.rows.IsLawfulBelow X (fun d ↦ CellScheme.Rows.extendBot X q d) := by
  convert hq using 1
  funext d
  exact CellScheme.Rows.extendBot_of_mem q d.2

/-- **The capped lift from `({0}, 1)` to `(univ, 1)`**: the prescription `x` at `0` lifts to
`(x, max b x, max c x, ⊥)`, for `(a, b, c)` the ambient labels. -/
private theorem cappedLift_zero
    (h : (({0} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨-, hv1, hv2, hq01, hq12⟩ := conditions_univ (isLawfulBelow_extendBot hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({0} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m0 : cells.gradedIndex 0 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  have hv0 : IsSelfVisible 1 (wp 0) := by
    rw [← hpw ⟨0, m0⟩]; exact hp.orderly ⟨0, m0⟩
  have hc0 : min (wq 0) c = min (wp 0) c := by
    have := hpq ⟨0, m0⟩; rwa [hqw, hpw] at this
  -- an ambient label at least the one at `0`, raised to the prescription
  have hmax {y : Label.{u}} (hy : wq 0 ≤ y) : min (max y (wp 0)) c = min y c := by
    rw [min_max_distrib_right, ← hc0, max_eq_left (min_le_min_right c hy)]
  refine ⟨fun d ↦ lab (wp 0) (max (wq 1) (wp 0)) (max (wq 2) (wp 0)) d,
    isLawfulBelow_of_isLawful (isLawful_lab hv0 (hv1.max hv0) (hv2.max hv0) (le_max_right _ _)
      (max_le_max hq12 le_rfl)) _, fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · exact hc0.symm
    · exact hmax hq01
    · exact hmax (hq01.trans hq12)
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 4, cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) → d = 0 := by
      decide
    obtain rfl := key d hd'
    rw [hpw]
    rfl

/-- **The capped lift from `({1}, 1)` to `(univ, 1)`**: the prescription `y` at `1` lifts to
`(min a y, y, max c y, ⊥)`, for `(a, b, c)` the ambient labels. -/
private theorem cappedLift_one
    (h : (({1} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨hv0, -, hv2, hq01, hq12⟩ := conditions_univ (isLawfulBelow_extendBot hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({1} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m1 : cells.gradedIndex 1 ≤ (({1} : Finset (Fin 2)), 1) := by decide
  have hv1 : IsSelfVisible 1 (wp 1) := by
    rw [← hpw ⟨1, m1⟩]; exact hp.orderly ⟨1, m1⟩
  have hc1 : min (wq 1) c = min (wp 1) c := by
    have := hpq ⟨1, m1⟩; rwa [hqw, hpw] at this
  -- the ambient label at `0`, lowered to the prescription
  have hmin : min (min (wq 0) (wp 1)) c = min (wq 0) c := by
    rw [inf_inf_distrib_right, ← hc1, min_eq_left (min_le_min_right c hq01)]
  -- the ambient label at `2`, raised to the prescription
  have hmax : min (max (wq 2) (wp 1)) c = min (wq 2) c := by
    rw [min_max_distrib_right, ← hc1, max_eq_left (min_le_min_right c hq12)]
  refine ⟨fun d ↦ lab (min (wq 0) (wp 1)) (wp 1) (max (wq 2) (wp 1)) d,
    isLawfulBelow_of_isLawful (isLawful_lab (hv0.min hv1) hv1 (hv2.max hv1) (min_le_right _ _)
      (le_max_right _ _)) _, fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · exact hmin
    · exact hc1.symm
    · exact hmax
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 4, cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) → d = 1 := by
      decide
    obtain rfl := key d hd'
    rw [hpw]
    rfl

/-- **The scheme of the display is legal.** -/
theorem isLegal_S : S.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ by
    have key : ∀ d : Fin 4, cells.scope d ∈ cells.faces ∧ 0 < cells.grade d ∧
        cells.grade d ≤ #(cells.scope d) := by decide
    exact key d⟩⟩
  isCoded s t := by
    have key : ∀ s d : Fin 4, rowValue.{u} s d = ⊥ ∨ rowValue.{u} s d = low ∨
        rowValue.{u} s d = omegaAddTwo ∨ rowValue.{u} s d = high := by
      intro s d
      fin_cases s <;> fin_cases d <;> simp [rowValue, val]
    -- the rows of `S` are `rowValue`
    change rowValue s t.1 < _
    rcases key s t.1 with h | h | h | h <;> rw [h]
    · exact WithBot.bot_lt_coe _
    · exact lt_omega0_sq_iff.mpr (.inr ⟨0, 2, by simp [low]⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨1, 2, by simp [omegaAddTwo]⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨2, 2, by simp [high]⟩)
  isConsistent s := by
    by_cases hs : s = 3
    · subst hs
      have hrow : S.{u}.rows.row 3 = fun _ ↦ ⊥ := by
        funext d
        -- the row of the dead cell is `⊥`
        change rowValue 3 d.1 = ⊥
        simp [rowValue]
      -- consistency at `3` is lawfulness of its row below its graded index
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex 3) (S.{u}.rows.row 3)
      rw [hrow]
      exact CellScheme.Rows.isLawfulBelow_const_bot _
    · have hrow : S.{u}.rows.row s = fun d ↦ lab low omegaAddTwo high d.1 := by
        funext ⟨d, hd⟩
        have hd3 := ne_three_of_le s d hs hd
        -- the row of `s` at `d` is `val d`
        change rowValue s d = _
        simp only [rowValue, hs, ite_false]
        fin_cases d <;> simp_all [val, lab]
      -- consistency at `s` is lawfulness of its row below its graded index
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex s) (S.{u}.rows.row s)
      rw [hrow]
      exact isLawfulBelow_of_isLawful (isLawful_lab isSelfVisible_low isSelfVisible_omegaAddTwo
        isSelfVisible_high' low_lt_omegaAddTwo.le omegaAddTwo_lt_high.le) _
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
        ∃ d : Fin 4, cells.gradedIndex d = (B, (j : ℕ)) := by decide
    exact key B ⟨j, by omega⟩ hj0 hjB

/-! ### The context -/

/-- **The context**: the scheme `S` labelled `⊥` at the cell `0` of the root face, `⊤` at the
cells `1` and `2`, and `⊥` at the dead cell. -/
noncomputable def ctx (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S
  label := lab ⊥ ⊤ ⊤
  isWellFormed := isLegal_S.isWellFormed
  isCoded := isLegal_S.isCoded
  isLawful := isLawful_lab (isSelfVisible_bot 1) (isSelfVisible_top 1) (isSelfVisible_top 1)
    bot_le le_rfl
  atStage d := by fin_cases d <;> simp [lab]

/-- The cells of the context, by their index. -/
abbrev cellC (α : Ordinal.{u}) (i : Fin 4) : Fin (ctx α).card := i

/-- **The context is legal.** -/
theorem isLegal_ctx (α : Ordinal.{u}) : (ctx α).IsLegal := isLegal_S

/-- The face `{0}` is a face of the context. -/
theorem mem_faces_castSuccEmb (α : Ordinal.{u}) :
    univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (ctx α).toCellScheme.faces := by
  -- the faces of the context are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide +kernel

/-- The root face of the context: its face on `{0}`, the cell `0`. -/
noncomputable def face (α : Ordinal.{u}) : StageType.{u} α 1 :=
  (ctx α).comap Fin.castSuccEmb (mem_faces_castSuccEmb α)

theorem restrictFace_ctx (α : Ordinal.{u}) :
    restrictFace Fin.castSuccEmb (ctx α) = some (face α) := restrictFace_of_mem _ _ _

/-- The row of the context at two of the cells `0`–`2`. -/
private theorem rowAt_ctx (α : Ordinal.{u}) (s d : Fin 4) (hs : s ≠ 3)
    (hd : cells.gradedIndex d ≤ cells.gradedIndex s) :
    (ctx α).rowAt (cellC α s) (cellC α d) = val d := by
  rw [Scheme.rowAt_of_mem (show cellC α d ∈ (ctx α).toCellScheme.below
    ((ctx α).toCellScheme.gradedIndex (cellC α s)) from hd)]
  -- the rows of the context are `rowValue`
  change rowValue s d = _
  simp [rowValue, hs]

/-- **The context is a source-gap context of grade `1`** along every root on the point `0`, with
lost point `1`, owner the cell `2` and lost top the cell `1`. -/
theorem isSourceGapContextAt_ctx (α : Ordinal.{u}) {n : ℕ} (g : Fin n ↪ Fin 1) :
    (ctx α).IsSourceGapContextAt 1 (g.trans Fin.castSuccEmb) 1 (cellC α 2) (cellC α 1) where
  notMem_range := by
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last (g i)).ne hi
  topGrade_eq := by
    refine le_antisymm (topGrade_le_iff.mpr
      (show ∀ d : Fin 4, lab ⊥ ⊤ ⊤ d = ⊤ → cells.grade d ≤ 1 from fun d hd ↦ ?_)) ?_
    · -- the cells labelled `⊤` are `1` and `2`, of grade `1`
      by_cases hd3 : d = 3
      · subst hd3
        simp [lab] at hd
      · exact (grade_eq_one d hd3).le
    · exact grade_le_topGrade (t := ctx α) (d := cellC α 2) rfl
  scope_owner := rfl
  grade_owner := rfl
  label_owner := rfl
  label_lost := rfl
  mem_scope_lost := by
    change (1 : Fin 2) ∈ cells.scope 1
    decide
  gap_owner := by
    rw [rowAt_ctx α 2 1 (by decide) (by decide), rowAt_ctx α 2 2 (by decide) le_rfl]
    change visibilityReplace 1 1 omegaAddTwo < high
    rw [isSelfVisible_omegaAddTwo]
    exact omegaAddTwo_lt_high
  gap_retained a ha hla := by
    -- every cell labelled `⊤` contains the lost point
    change lab ⊥ ⊤ ⊤ a = ⊤ at ha
    change (1 : Fin 2) ∉ cells.scope a at hla
    have key : ∀ a : Fin 4, (1 : Fin 2) ∉ cells.scope a → a = 0 := by decide
    obtain rfl := key a hla
    simp [lab] at ha

/-! ### The refutation -/

/-- The owner `2` is the only cell of its graded index `(univ, 1)`. -/
theorem eq_two_of_gradedIndex (α : Ordinal.{u}) (u : Fin (ctx α).card)
    (hu : (ctx α).toCellScheme.gradedIndex u = (ctx α).toCellScheme.gradedIndex (cellC α 2)) :
    u = cellC α 2 := by
  have key : ∀ u : Fin 4, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
  exact key u hu

/-- **Owner lowering at the grade `1` fails at the context for every legal donor** with the same
root face: the root face `(1)` at the cell `0` (labelled `⊥` in the context) is lawful, so it
extends to a lawful donor face (bountifulness at the cap `⊥`); at the cap `⊥` it agrees on the root
with every context face, and its value `1` at the cell `0` is above the cap
(`H2.not_ownerLowering_one_of_label_ne_top`).  This concerns the full labellings (`rows.IsLawful`);
between the grade-`1` faces (`H2.LawfulOne`) the clause is an admission of states at this context
(`OwnerGradeOne.isStateAdmission_oneFace`). -/
theorem not_ownerLowering_one (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) {m : ℕ} {tb : StageType.{u} α m}
    (htb : tb.IsLegal) {gb : Fin 1 ↪ Fin m} (htbp : restrictFace gb tb = some p) :
    ¬ OwnerLowering (faceCell hp) (faceCell htbp) (cellC α 2) (cellC α 1) 1
      (ctx α).rows.IsLawful tb.rows.IsLawful := by
  have h1 : IsSelfVisible 1 (1 : Label.{u}) := isSelfVisible_one.mpr le_rfl
  have hL : (ctx α).rows.IsLawful (lab 1 1 1) := isLawful_lab h1 h1 h1 le_rfl le_rfl
  obtain ⟨G, hG, hGr⟩ := exists_isLawful_extend_of_restrictFace htb htbp
    (isLawful_comp_faceCell hp hL)
  obtain ⟨z, hz⟩ := exists_faceCell_eq_of_last_notMem hp (s := cellC α 0) (by
    change Fin.last 1 ∉ cells.scope 0
    decide)
  refine H2.not_ownerLowering_one_of_label_ne_top (isSourceGapContextAt_ctx α
    (Function.Embedding.refl (Fin 1))) (eq_two_of_gradedIndex α) hp htbp (i := z)
    ?_ ?_ (isSelfVisible_bot 1) hL hG (fun _ ↦ by simp) ?_
  · rw [← label_faceCell hp, hz]
    simp [ctx, lab]
  · rw [← grade_faceCell hp, hz]
    rfl
  · rw [hGr z, hz]
    simp [lab]

/-- **Owner lowering at the grade `1` is not a consequence of legality and the source-gap
clauses**: there are a legal stage type `t'` on two points, a source-gap context of grade `1` in
it along a root on the point `0`, and its face `p` on `{0}`, with owner lowering at the grade `1`
false for every legal donor with root face `p` (the donor `t'` among them). -/
theorem exists_not_ownerLowering_one (α : Ordinal.{u}) :
    ∃ (t' : StageType.{u} α 2) (o r : Fin t'.card) (p : StageType.{u} α 1)
      (hp : restrictFace Fin.castSuccEmb t' = some p), t'.IsLegal ∧
      t'.IsSourceGapContextAt 1 ((Function.Embedding.refl (Fin 1)).trans Fin.castSuccEmb) 1 o r ∧
      ∀ {m : ℕ} {tb : StageType.{u} α m}, tb.IsLegal → ∀ {gb : Fin 1 ↪ Fin m}
        (htbp : restrictFace gb tb = some p),
        ¬ OwnerLowering (faceCell hp) (faceCell htbp) o r 1 t'.rows.IsLawful tb.rows.IsLawful :=
  ⟨ctx α, cellC α 2, cellC α 1, face α, restrictFace_ctx α, isLegal_ctx α,
    isSourceGapContextAt_ctx α _, fun htb _ htbp ↦ not_ownerLowering_one α _ htb htbp⟩

/-! ### The clause is still an admission at the context -/

/-- The dead cell `3` is `⊥` in every lawful labelling. -/
theorem eq_bot_three {w : Fin 4 → Label.{u}} (hw : S.{u}.rows.IsLawful w) : w 3 = ⊥ :=
  hw.eq_bot_of_row_self_eq_bot 3 (by
    -- the row of the dead cell is `⊥`
    change rowValue 3 3 = ⊥
    simp [rowValue])

/-- The face on `{0}` is the cell `0`. -/
theorem faceCell_eq_zero (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) (x : Fin p.card) :
    faceCell hp x = cellC α 0 := by
  have key : ∀ d : Fin 4, Fin.last 1 ∉ cells.scope d → d = 0 := by decide
  exact key _ (last_notMem_scope_faceCell hp x)

/-- **Owner lowering below the designated tops holds at the context** with the context itself as
donor, for the designated tops among the cells `1` and `2`: the lowered face is
`(y, max (min b h) y, max (min c h) y, ⊥)` for `y` the root value of the donor face and `(a, b, c)`
the context face, with frontier at most `max h y`, and `y` is at most every top of the donor
face. -/
theorem ownerLoweringBelow_ctx (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) (Lo : Finset (Fin (ctx α).card))
    {Tops : Finset (Fin (ctx α).card)} (hTops : ∀ t ∈ Tops, t = cellC α 1 ∨ t = cellC α 2) :
    H2.OwnerLoweringBelow (faceCell hp) (faceCell hp) (cellC α 2) (cellC α 1) 1
      (ctx α).rows.IsLawful (ctx α).rows.IsLawful Lo Tops := by
  intro h hh L g hL hg hroot
  obtain ⟨-, hL1, hL2, hL01, hL12⟩ := conditions_univ (isLawfulBelow_of_isLawful hL _)
  obtain ⟨hg0, -, -, hg01, hg12⟩ := conditions_univ (isLawfulBelow_of_isLawful hg _)
  obtain ⟨z, hz⟩ := exists_faceCell_eq_of_last_notMem hp (s := cellC α 0) (by
    change Fin.last 1 ∉ cells.scope 0
    decide)
  have h0 : min (g (cellC α 0)) h = min (L (cellC α 0)) h := by
    have := hroot z
    rwa [hz] at this
  -- a context label at least the one at `0`, capped at `h` and raised to the root value
  have hraise {v : Label.{u}} (hv : L (cellC α 0) ≤ v) :
      min (max (min v h) (g (cellC α 0))) h = min v h := by
    rw [min_max_distrib_right, min_assoc, min_self, h0, max_eq_left (min_le_min_right h hv)]
  refine ⟨lab (g (cellC α 0)) (max (min (L (cellC α 1)) h) (g (cellC α 0)))
      (max (min (L (cellC α 2)) h) (g (cellC α 0))),
    isLawful_lab hg0 ((hL1.min hh).max hg0) ((hL2.min hh).max hg0) (le_max_right _ _)
      (max_le_max (min_le_min_right _ hL12) le_rfl), fun x ↦ ?_, fun d ↦ ?_, fun t ht hht _ ↦ ?_⟩
  · rw [faceCell_eq_zero α hp x]
    rfl
  · have key : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases key d with rfl | rfl | rfl | rfl
    · exact h0
    · exact hraise hL01
    · exact hraise (hL01.trans hL12)
    · change min ⊥ h = min (L (cellC α 3)) h
      rw [eq_bot_three hL]
  · have hgt : g (cellC α 0) ≤ g t := by
      rcases hTops t ht with rfl | rfl
      exacts [hg01, hg01.trans hg12]
    exact (min_le_left _ _).trans (max_le ((min_le_right _ _).trans hht) hgt)

/-- The raised donor label: `max (max (min y h) x) (c if h ≤ y)`. -/
private noncomputable def raise (h c x y : Label.{u}) : Label.{u} :=
  max (max (min y h) x) (if h ≤ y then c else ⊥)

private theorem raise_cap {h c x y y₀ : Label.{u}} (hy : y₀ ≤ y)
    (h0 : min x h = min y₀ h) : min (raise h c x y) h = min y h := by
  unfold raise
  split_ifs with hhy
  · rw [min_eq_right hhy, min_eq_right]
    exact (min_eq_right hhy ▸ le_max_left (min y h) x).trans (le_max_left _ _)
  · have hyh : y < h := not_le.mp hhy
    have hx : x = y₀ := Label.eq_of_min_eq_of_lt h0.symm (hy.trans_lt hyh)
    have hmin : min y h = y := min_eq_left hyh.le
    rw [max_bot_right, hx, hmin, max_eq_left hy, hmin]

private theorem raise_mono {h c x y y' : Label.{u}} (hy : y ≤ y') :
    raise h c x y ≤ raise h c x y' := by
  unfold raise
  refine max_le_max (max_le_max (min_le_min_right _ hy) le_rfl) ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hy) h2
  · exact bot_le
  · exact le_rfl

private theorem isSelfVisible_raise {h c x y : Label.{u}} (hh : IsSelfVisible 1 h)
    (hc : IsSelfVisible 1 c) (hx : IsSelfVisible 1 x) (hy : IsSelfVisible 1 y) :
    IsSelfVisible 1 (raise h c x y) := by
  unfold raise
  refine ((hy.min hh).max hx).max ?_
  split_ifs
  exacts [hc, isSelfVisible_bot _]

/-- **Donor raising holds at the context** with the context itself as donor, for the designated
tops among the cells `1` and `2` and every set of root cells: the raised donor face is
`(x, raise b, raise c, ⊥)` for `x` the root value of the context face and `(a, b, c)` the donor
face, where `raise y = max (max (min y h) x) (c if h ≤ y)`. -/
theorem donorRaising_ctx (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) (A : Set (Fin p.card))
    {Tops : Finset (Fin (ctx α).card)} (hTops : ∀ t ∈ Tops, t = cellC α 1 ∨ t = cellC α 2) :
    DonorRaising (faceCell hp) (faceCell hp) 1 (ctx α).rows.IsLawful (ctx α).rows.IsLawful A
      Tops := by
  intro h c hh hc R f hR hf hroot _
  obtain ⟨-, hR1, hR2, hR01, hR12⟩ := conditions_univ (isLawfulBelow_of_isLawful hR _)
  obtain ⟨hf0, -, -, -, -⟩ := conditions_univ (isLawfulBelow_of_isLawful hf _)
  obtain ⟨z, hz⟩ := exists_faceCell_eq_of_last_notMem hp (s := cellC α 0) (by
    change Fin.last 1 ∉ cells.scope 0
    decide)
  have h0 : min (f (cellC α 0)) h = min (R (cellC α 0)) h := by
    have := hroot z
    rwa [hz] at this
  set x := f (cellC α 0)
  refine ⟨lab x (raise h c x (R (cellC α 1))) (raise h c x (R (cellC α 2))),
    isLawful_lab hf0 (isSelfVisible_raise hh hc hf0 hR1) (isSelfVisible_raise hh hc hf0 hR2)
      ((le_max_right _ _).trans (le_max_left _ _)) (raise_mono hR12), fun y ↦ ?_, fun d ↦ ?_,
    fun t ht hht ↦ ?_⟩
  · rw [faceCell_eq_zero α hp y]
    rfl
  · have key : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases key d with rfl | rfl | rfl | rfl
    · exact h0
    · exact raise_cap hR01 h0
    · exact raise_cap (hR01.trans hR12) h0
    · change min ⊥ h = min (R (cellC α 3)) h
      rw [eq_bot_three hR]
  · have hc' (y : Label.{u}) (hy : h ≤ y) : c ≤ raise h c x y := by
      unfold raise
      split_ifs
      exact le_max_right _ _
    rcases hTops t ht with rfl | rfl
    exacts [hc' _ hht, hc' _ hht]

/-- **The clause is an admission of states at the context** with the context itself as donor, for
every designation with the designated tops among the cells `1` and `2`
(`H2.stateAdmission_one_of_below`), although owner lowering at the grade `1` fails there
(`OwnerGradeOne.not_ownerLowering_one`). -/
theorem isStateAdmission_ctx (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) {Lo Tops : Finset (Fin (ctx α).card)}
    (hTops : ∀ t ∈ Tops, t = cellC α 1 ∨ t = cellC α 2) :
    H2.IsStateAdmission (faceCell hp) (faceCell hp) 1 (ctx α).rows.IsLawful
      (ctx α).rows.IsLawful (H2.SelfLowG (cellC α 2) (cellC α 1) 1 Lo Tops) :=
  H2.stateAdmission_one_of_below (isSourceGapContextAt_ctx α (Function.Embedding.refl _)) hp hp
    (A := ∅) (fun _ h ↦ h.elim)
    (H2.donorRaisingGap_of_V (H2.donorRaisingV_of (donorRaising_ctx α hp _ hTops)))
    (ownerLoweringBelow_ctx α hp Lo hTops)

end VaughtConjecture.OwnerGradeOne

/-! ### A context where the clause is not an admission at grade `1` -/

namespace VaughtConjecture.OwnerGradeOneTop

open Finset Label CellScheme StageType FieldAdmission
open SeparatedInstance (omegaAddTwo)
open SeparationObstruction (low low_lt_omegaAddTwo)
open OwnerPartner (high omegaAddTwo_lt_high transformsTo_threeLevel_step)
open OwnerGradeOne (cells)
open scoped Ordinal

/-- The value read at a cell of grade `1`: `ω + 2` at `0`, `2` at `1`, `ω·2 + 2` at `2`. -/
noncomputable def val : Fin 4 → Label.{u} := ![omegaAddTwo, low, high, ⊥]

/-- The rows: the cell `3` of grade `2` reads every cell at `2`; every other cell reads `val`. -/
noncomputable def rowValue (s t : Fin 4) : Label.{u} := if s = 3 then low else val t

/-- The scheme of the display. -/
noncomputable abbrev S : Scheme.{u} 2 := ⟨4, cells, ⟨fun s d ↦ rowValue s d.1⟩⟩

/-- The labelling `(x, y, z, w)`. -/
noncomputable def lab (x y z w : Label.{u}) : Fin 4 → Label.{u} := ![x, y, z, w]

private theorem isSelfVisible_low (k : ℕ) (hk : k ≤ 2) : IsSelfVisible k low.{u} :=
  (isSelfVisible_natCast 2).mpr hk

private theorem isSelfVisible_omegaAddTwo : IsSelfVisible 1 omegaAddTwo.{u} :=
  isSelfVisible_coe_add Ordinal.isSuccLimit_omega0.isSuccPrelimit (by omega)

private theorem isSelfVisible_high' : IsSelfVisible 1 high.{u} :=
  OwnerPartner.isSelfVisible_high.mono (by omega)

private theorem grade_eq_one : ∀ d : Fin 4, d ≠ 3 → cells.grade d = 1 := by decide

private theorem ne_three_of_le : ∀ s d : Fin 4, s ≠ 3 →
    cells.gradedIndex d ≤ cells.gradedIndex s → d ≠ 3 := by decide

/-- **Lawful sections**: `(x, y, z, w)` is lawful for `w ≤ y ≤ x ≤ z`, with `x`, `y`, `z`
self-visible at `1` and `w` at `2`. -/
theorem isLawful_lab {x y z w : Label.{u}} (hx : IsSelfVisible 1 x) (hy : IsSelfVisible 1 y)
    (hz : IsSelfVisible 1 z) (hw : IsSelfVisible 2 w) (hwy : w ≤ y) (hyx : y ≤ x)
    (hxz : x ≤ z) : S.{u}.rows.IsLawful (lab x y z w) where
  orderly d := by
    fin_cases d
    exacts [hx, hy, hz, hw]
  locality s := by
    by_cases hs : s = 3
    · subst hs
      refine transformsTo_threeLevel_step (K := 2) (a := w) (b := w) (c := w)
        (fun d : cells.below (cells.gradedIndex 3) ↦ d.2.2) hw hw hw le_rfl le_rfl
        fun ⟨d, hd⟩ ↦ ?_
      right; left
      -- the row of `3` reads `2` everywhere, and `w` is below every label
      refine ⟨by simp [rowValue], ?_⟩
      change min (lab x y z w d) (lab x y z w 3) = w
      have key : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
      rcases key d with rfl | rfl | rfl | rfl
      · exact min_eq_right (hwy.trans hyx)
      · exact min_eq_right hwy
      · exact min_eq_right (hwy.trans (hyx.trans hxz))
      · exact min_self _
    · have hm : IsSelfVisible 1 (lab x y z w s) := by
        fin_cases s
        exacts [hx, hy, hz, absurd rfl hs]
      refine transformsTo_threeLevel_step (K := 1)
        (fun d : cells.below (cells.gradedIndex s) ↦ (grade_eq_one d.1
          (ne_three_of_le s d.1 hs d.2)).le) (hy.min hm) (hx.min hm) (hz.min hm)
        (min_le_min_right _ hyx) (min_le_min_right _ hxz) fun ⟨d, hd⟩ ↦ ?_
      have hd3 := ne_three_of_le s d hs hd
      right
      -- the row of `s` at `d` is `val d`
      change (rowValue s d = low ∧ _) ∨ (rowValue s d = omegaAddTwo ∧ _) ∨
        (rowValue s d = high ∧ _)
      simp only [rowValue, hs, ite_false]
      fin_cases d
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hd3
  availability s t hst hg := by
    have key : ∀ s t : Fin 4, cells.scope s ⊆ cells.scope t → cells.grade s = cells.grade t →
        ∃ u : Fin 4, cells.gradedIndex u = cells.gradedIndex t ∧
          (u = s ∨ (s ≠ 3 ∧ u = 2)) := by decide
    obtain ⟨u, hu, hu'⟩ := key s t hst hg
    refine ⟨u, hu, ?_⟩
    rcases hu' with rfl | ⟨h3, rfl⟩
    · exact le_rfl
    · fin_cases s
      · exact hxz
      · exact hyx.trans hxz
      · exact le_rfl
      · exact absurd rfl h3

/-- A lawful section gives lawful labellings below every pair. -/
theorem isLawfulBelow_of_isLawful {w : Fin 4 → Label.{u}} (h : S.{u}.rows.IsLawful w)
    (X : Finset (Fin 2) × ℕ) : S.{u}.rows.IsLawfulBelow X (fun d ↦ w d) :=
  CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun d _ ↦ h.orderly d, fun s _ ↦ h.locality s, fun s t _ hst hg ↦ h.availability s t hst hg⟩

/-- **Lawful sections below `(univ, 1)`**, necessary conditions: self-visible at `1` at `0`–`2`,
and `1` at most `0` at most `2` (availability at the only cell `2` of graded index `(univ, 1)`,
which reads `1` below `0`). -/
theorem conditions_univ {w : Fin 4 → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 1) (fun d ↦ w d)) :
    IsSelfVisible 1 (w 0) ∧ IsSelfVisible 1 (w 1) ∧ IsSelfVisible 1 (w 2) ∧ w 1 ≤ w 0 ∧
      w 0 ≤ w 2 := by
  obtain ⟨ho, hl, ha⟩ := CellScheme.Rows.isLawfulBelow_iff_forall.mp hq
  have m : ∀ i : Fin 4, i ≠ 3 → cells.gradedIndex i ≤ ((univ : Finset (Fin 2)), 1) := by decide
  have only2 : ∀ u : Fin 4, cells.gradedIndex u = cells.gradedIndex 2 → u = 2 := by decide
  have below2 : ∀ i : Fin 4, i ≠ 3 → cells.gradedIndex i ≤ cells.gradedIndex 2 := by decide
  have hav (i : Fin 4) (hi : i ≠ 3) : w i ≤ w 2 := by
    obtain ⟨u, hu, hle⟩ := ha i 2 (m 2 (by decide)) ((below2 i hi).1) (by
      revert i; decide)
    rwa [only2 u hu] at hle
  have h10 := (hl 2 (m 2 (by decide))).le_of_le (d := ⟨1, below2 1 (by decide)⟩)
    (d' := ⟨0, below2 0 (by decide)⟩)
    (by
      -- the row of `2` is `val`
      change rowValue 2 1 ≤ rowValue 2 0
      simp only [rowValue, show (2 : Fin 4) ≠ 3 by decide, ite_false]
      exact low_lt_omegaAddTwo.le)
    (by rw [grade_eq_one 1 (by decide), grade_eq_one 0 (by decide)])
  change min (w 1) (w 2) ≤ min (w 0) (w 2) at h10
  rw [min_eq_left (hav 1 (by decide)), min_eq_left (hav 0 (by decide))] at h10
  exact ⟨ho 0 (m 0 (by decide)), ho 1 (m 1 (by decide)), ho 2 (m 2 (by decide)), h10,
    hav 0 (by decide)⟩

/-- **The cell `3` lies below the cell `1`** in every lawful labelling: its row reads both at `2`,
and the grade of `1` is below that of `3`. -/
theorem le_one_of_isLawful {w : Fin 4 → Label.{u}} (hw : S.{u}.rows.IsLawful w) : w 3 ≤ w 1 := by
  have h := (hw.locality 3).le_of_le
    (d := ⟨3, cells.mem_below_gradedIndex 3⟩)
    (d' := ⟨1, show cells.gradedIndex 1 ≤ cells.gradedIndex 3 by decide⟩)
    (by
      -- the row of `3` is constantly `2`
      change rowValue 3 3 ≤ rowValue 3 1
      simp [rowValue])
    (by decide)
  change min (w 3) (w 3) ≤ min (w 1) (w 3) at h
  rw [min_self] at h
  exact h.trans (min_le_left _ _)

/-- A section below `X`, extended by `⊥`, is lawful below `X`. -/
private theorem isLawfulBelow_extendBot {X : Finset (Fin 2) × ℕ} {q : cells.below X → Label.{u}}
    (hq : S.{u}.rows.IsLawfulBelow X q) :
    S.{u}.rows.IsLawfulBelow X (fun d ↦ CellScheme.Rows.extendBot X q d) := by
  convert hq using 1
  funext d
  exact CellScheme.Rows.extendBot_of_mem q d.2

/-- **The capped lift from `({0}, 1)` to `(univ, 1)`**: the prescription `x` at `0` lifts to
`(x, min b x, max c x, ⊥)`, for `(a, b, c)` the ambient labels. -/
private theorem cappedLift_zero
    (h : (({0} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨-, hv1, hv2, hq10, hq02⟩ := conditions_univ (isLawfulBelow_extendBot hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({0} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m0 : cells.gradedIndex 0 ≤ (({0} : Finset (Fin 2)), 1) := by decide
  have hv0 : IsSelfVisible 1 (wp 0) := by
    rw [← hpw ⟨0, m0⟩]; exact hp.orderly ⟨0, m0⟩
  have hc0 : min (wq 0) c = min (wp 0) c := by
    have := hpq ⟨0, m0⟩; rwa [hqw, hpw] at this
  refine ⟨fun d ↦ lab (wp 0) (min (wq 1) (wp 0)) (max (wq 2) (wp 0)) ⊥ d,
    isLawfulBelow_of_isLawful (isLawful_lab hv0 (hv1.min hv0) (hv2.max hv0) (isSelfVisible_bot _)
      bot_le (min_le_right _ _) (le_max_right _ _)) _, fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · exact hc0.symm
    · change min (min (wq 1) (wp 0)) c = min (wq 1) c
      rw [inf_inf_distrib_right, ← hc0, min_eq_left (min_le_min_right c hq10)]
    · change min (max (wq 2) (wp 0)) c = min (wq 2) c
      rw [min_max_distrib_right, ← hc0, max_eq_left (min_le_min_right c hq02)]
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 4, cells.gradedIndex d ≤ (({0} : Finset (Fin 2)), 1) → d = 0 := by
      decide
    obtain rfl := key d hd'
    rw [hpw]
    rfl

/-- **The capped lift from `({1}, 1)` to `(univ, 1)`**: the prescription `y` at `1` lifts to
`(max a y, y, max c y, ⊥)`, for `(a, b, c)` the ambient labels. -/
private theorem cappedLift_one
    (h : (({1} : Finset (Fin 2)), 1) ≤ ((univ : Finset (Fin 2)), 1)) :
    S.{u}.rows.CappedLift h := by
  classical
  refine (CellScheme.Rows.cappedLift_iff_forall_exists h).mpr fun c hc p q hp hq hpq ↦ ?_
  obtain ⟨hv0, -, hv2, hq10, hq02⟩ := conditions_univ (isLawfulBelow_extendBot hq)
  set wq := CellScheme.Rows.extendBot ((univ : Finset (Fin 2)), 1) q
  set wp := CellScheme.Rows.extendBot (({1} : Finset (Fin 2)), 1) p
  have hqw : ∀ d, q d = wq d := fun d ↦ (CellScheme.Rows.extendBot_of_mem q d.2).symm
  have hpw : ∀ d, p d = wp d := fun d ↦ (CellScheme.Rows.extendBot_of_mem p d.2).symm
  have m1 : cells.gradedIndex 1 ≤ (({1} : Finset (Fin 2)), 1) := by decide
  have hv1 : IsSelfVisible 1 (wp 1) := by
    rw [← hpw ⟨1, m1⟩]; exact hp.orderly ⟨1, m1⟩
  have hc1 : min (wq 1) c = min (wp 1) c := by
    have := hpq ⟨1, m1⟩; rwa [hqw, hpw] at this
  refine ⟨fun d ↦ lab (max (wq 0) (wp 1)) (wp 1) (max (wq 2) (wp 1)) ⊥ d,
    isLawfulBelow_of_isLawful (isLawful_lab (hv0.max hv1) hv1 (hv2.max hv1) (isSelfVisible_bot _)
      bot_le (le_max_right _ _) (max_le_max hq02 le_rfl)) _, fun ⟨d, hd⟩ ↦ ?_,
    fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [hqw]
    have hd' : cells.gradedIndex d ≤ ((univ : Finset (Fin 2)), 1) := hd
    fin_cases d
    · change min (max (wq 0) (wp 1)) c = min (wq 0) c
      rw [min_max_distrib_right, ← hc1, max_eq_left (min_le_min_right c hq10)]
    · exact hc1.symm
    · change min (max (wq 2) (wp 1)) c = min (wq 2) c
      rw [min_max_distrib_right, ← hc1, max_eq_left (min_le_min_right c (hq10.trans hq02))]
    · exact absurd hd' (by decide)
  · have hd' : cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) := hd
    have key : ∀ d : Fin 4, cells.gradedIndex d ≤ (({1} : Finset (Fin 2)), 1) → d = 1 := by
      decide
    obtain rfl := key d hd'
    rw [hpw]
    rfl

/-- **The scheme of the display is legal.** -/
theorem isLegal_S : S.{u}.IsLegal where
  isWellFormed := ⟨rfl, ⟨inferInstance, Geometry.isPlan_intervalPlan _, fun d ↦ by
    have key : ∀ d : Fin 4, cells.scope d ∈ cells.faces ∧ 0 < cells.grade d ∧
        cells.grade d ≤ #(cells.scope d) := by decide
    exact key d⟩⟩
  isCoded s t := by
    have key : ∀ s d : Fin 4, rowValue.{u} s d = ⊥ ∨ rowValue.{u} s d = low ∨
        rowValue.{u} s d = omegaAddTwo ∨ rowValue.{u} s d = high := by
      intro s d
      fin_cases s <;> fin_cases d <;> simp [rowValue, val]
    -- the rows of `S` are `rowValue`
    change rowValue s t.1 < _
    rcases key s t.1 with h | h | h | h <;> rw [h]
    · exact WithBot.bot_lt_coe _
    · exact lt_omega0_sq_iff.mpr (.inr ⟨0, 2, by simp [low]⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨1, 2, by simp [omegaAddTwo]⟩)
    · exact lt_omega0_sq_iff.mpr (.inr ⟨2, 2, by simp [high]⟩)
  isConsistent s := by
    by_cases hs : s = 3
    · subst hs
      have hrow : S.{u}.rows.row 3 = fun d ↦ lab low low low low d.1 := by
        funext ⟨d, hd⟩
        -- the row of `3` is constantly `2`
        change rowValue 3 d = _
        fin_cases d <;> simp [rowValue, lab]
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex 3) (S.{u}.rows.row 3)
      rw [hrow]
      exact isLawfulBelow_of_isLawful (isLawful_lab (isSelfVisible_low 1 (by omega))
        (isSelfVisible_low 1 (by omega)) (isSelfVisible_low 1 (by omega))
        (isSelfVisible_low 2 le_rfl) le_rfl le_rfl le_rfl) _
    · have hrow : S.{u}.rows.row s = fun d ↦ lab omegaAddTwo low high ⊥ d.1 := by
        funext ⟨d, hd⟩
        have hd3 := ne_three_of_le s d hs hd
        -- the row of `s` at `d` is `val d`
        change rowValue s d = _
        simp only [rowValue, hs, ite_false]
        fin_cases d <;> simp_all [val, lab]
      change S.{u}.rows.IsLawfulBelow (cells.gradedIndex s) (S.{u}.rows.row s)
      rw [hrow]
      exact isLawfulBelow_of_isLawful (isLawful_lab isSelfVisible_omegaAddTwo
        (isSelfVisible_low 1 (by omega)) isSelfVisible_high' (isSelfVisible_bot _) bot_le
        low_lt_omegaAddTwo.le omegaAddTwo_lt_high.le) _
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
        ∃ d : Fin 4, cells.gradedIndex d = (B, (j : ℕ)) := by decide
    exact key B ⟨j, by omega⟩ hj0 hjB

/-! #### The context -/

/-- **The context**: the scheme `S` labelled `⊤` at the cells `0`–`2` (the root cell `0` among
them) and `⊥` at the cell `3` of grade `2`. -/
noncomputable def ctx (α : Ordinal.{u}) : StageType.{u} α 2 where
  toScheme := S
  label := lab ⊤ ⊤ ⊤ ⊥
  isWellFormed := isLegal_S.isWellFormed
  isCoded := isLegal_S.isCoded
  isLawful := isLawful_lab (isSelfVisible_top 1) (isSelfVisible_top 1) (isSelfVisible_top 1)
    (isSelfVisible_bot 2) bot_le le_rfl le_rfl
  atStage d := by fin_cases d <;> simp [lab]

/-- The cells of the context, by their index. -/
abbrev cellC (α : Ordinal.{u}) (i : Fin 4) : Fin (ctx α).card := i

/-- **The context is legal.** -/
theorem isLegal_ctx (α : Ordinal.{u}) : (ctx α).IsLegal := isLegal_S

/-- The face `{0}` is a face of the context. -/
theorem mem_faces_castSuccEmb (α : Ordinal.{u}) :
    univ.map (Fin.castSuccEmb : Fin 1 ↪ Fin 2) ∈ (ctx α).toCellScheme.faces := by
  -- the faces of the context are the interval plan
  change _ ∈ Geometry.intervalPlan univ
  decide +kernel

/-- The root face of the context: its face on `{0}`, the cell `0`. -/
noncomputable def face (α : Ordinal.{u}) : StageType.{u} α 1 :=
  (ctx α).comap Fin.castSuccEmb (mem_faces_castSuccEmb α)

theorem restrictFace_ctx (α : Ordinal.{u}) :
    restrictFace Fin.castSuccEmb (ctx α) = some (face α) := restrictFace_of_mem _ _ _

/-- The row of the context at two of the cells `0`–`2`. -/
private theorem rowAt_ctx (α : Ordinal.{u}) (s d : Fin 4) (hs : s ≠ 3)
    (hd : cells.gradedIndex d ≤ cells.gradedIndex s) :
    (ctx α).rowAt (cellC α s) (cellC α d) = val d := by
  rw [Scheme.rowAt_of_mem (show cellC α d ∈ (ctx α).toCellScheme.below
    ((ctx α).toCellScheme.gradedIndex (cellC α s)) from hd)]
  -- the rows of the context are `rowValue`
  change rowValue s d = _
  simp [rowValue, hs]

/-- **The context is a source-gap context of grade `1`** along every root on the point `0`, with
lost point `1`, owner the cell `2` and lost top the cell `1`: the owner reads the lost top at `2`,
the root top `0` at `ω + 2` and itself at `ω·2 + 2`. -/
theorem isSourceGapContextAt_ctx (α : Ordinal.{u}) {n : ℕ} (g : Fin n ↪ Fin 1) :
    (ctx α).IsSourceGapContextAt 1 (g.trans Fin.castSuccEmb) 1 (cellC α 2) (cellC α 1) where
  notMem_range := by
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last (g i)).ne hi
  topGrade_eq := by
    refine le_antisymm (topGrade_le_iff.mpr
      (show ∀ d : Fin 4, lab ⊤ ⊤ ⊤ ⊥ d = ⊤ → cells.grade d ≤ 1 from fun d hd ↦ ?_)) ?_
    · by_cases hd3 : d = 3
      · subst hd3
        simp [lab] at hd
      · exact (grade_eq_one d hd3).le
    · exact grade_le_topGrade (t := ctx α) (d := cellC α 2) rfl
  scope_owner := rfl
  grade_owner := rfl
  label_owner := rfl
  label_lost := rfl
  mem_scope_lost := by
    change (1 : Fin 2) ∈ cells.scope 1
    decide
  gap_owner := by
    rw [rowAt_ctx α 2 1 (by decide) (by decide), rowAt_ctx α 2 2 (by decide) le_rfl]
    change visibilityReplace 1 1 low < high
    rw [isSelfVisible_low 1 (by omega)]
    exact low_lt_omegaAddTwo.trans omegaAddTwo_lt_high
  gap_retained a ha hla := by
    change (1 : Fin 2) ∉ cells.scope a at hla
    have key : ∀ a : Fin 4, (1 : Fin 2) ∉ cells.scope a → a = 0 := by decide
    obtain rfl := key a hla
    rw [rowAt_ctx α 2 1 (by decide) (by decide), rowAt_ctx α 2 0 (by decide) (by decide)]
    change visibilityReplace 1 1 low < omegaAddTwo
    rw [isSelfVisible_low 1 (by omega)]
    exact low_lt_omegaAddTwo

/-- The face on `{0}` is the cell `0`. -/
theorem faceCell_eq_zero (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) (x : Fin p.card) :
    faceCell hp x = cellC α 0 := by
  have key : ∀ d : Fin 4, Fin.last 1 ∉ cells.scope d → d = 0 := by decide
  exact key _ (last_notMem_scope_faceCell hp x)

/-! #### The lost top cannot be lowered -/

/-- **The frontier is above `1`** in every lawful labelling `W` of the context with
`min (W 3) 1 = 1`: the cell `3` of grade `2` is then above `1` (it is self-visible at `2`), and it
lies below the lost top `1`, below the root cell `0` and below the owner `2`. -/
theorem one_lt_frontierAt (α : Ordinal.{u}) {W : Fin (ctx α).card → Label.{u}}
    (hW : (ctx α).rows.IsLawful W) (h3 : min (W (cellC α 3)) 1 = 1) :
    (1 : Label.{u}) < frontierAt (cellC α 2) (cellC α 1) 1 W := by
  obtain ⟨-, -, -, h10, h02⟩ := conditions_univ (isLawfulBelow_of_isLawful hW _)
  have h31 := le_one_of_isLawful hW
  have hsv : IsSelfVisible 2 (W (cellC α 3)) := hW.orderly (cellC α 3)
  have h1 : (1 : Label.{u}) ≤ W (cellC α 3) := min_eq_right_iff.mp h3
  have hne : W (cellC α 3) ≠ 1 := fun e ↦ by
    rw [e, isSelfVisible_one] at hsv
    omega
  have hlt : (1 : Label.{u}) < W (cellC α 3) := lt_of_le_of_ne h1 (Ne.symm hne)
  exact hlt.trans_le (le_min (h31.trans (h10.trans h02))
    (h31.trans (le_visibilityReplace (by omega) _)))

/-- The designated cells `Lo` within `{3}` have maximum `⊥` in a labelling `⊥` at `3`. -/
private theorem visibilityReplace_sup_eq_bot (α : Ordinal.{u}) {Lo : Finset (Fin (ctx α).card)}
    (hLo : ∀ x ∈ Lo, x = cellC α 3) {g : Fin (ctx α).card → Label.{u}}
    (hg3 : g (cellC α 3) = ⊥) : visibilityReplace 1 1 (Lo.sup g) = ⊥ := by
  rw [visibilityReplace_eq_bot_iff, ← le_bot_iff]
  exact Finset.sup_le fun x hx ↦ by rw [hLo x hx, hg3]

private theorem isSelfVisible_one' : IsSelfVisible 1 (1 : Label.{u}) :=
  isSelfVisible_one.mpr le_rfl

/-- **Owner lowering below the designated tops fails at the context**, with the context itself as
donor, for every designation with the lost top `1` designated and the designated cells `Lo` within
the cell `3`: at the cap `1`, with the context face `(2, 2, 2, 2)` and the donor face `(2, 1, 2,
⊥)`, the designated top `1` has value `1`, at least the cap and above the replaced maximum `⊥` of
`Lo`, while every lowered face is at least `1` capped at `3`, so its frontier is above `1`
(`OwnerGradeOneTop.one_lt_frontierAt`).  This concerns the full labellings (`rows.IsLawful`);
between the grade-`1` faces (`H2.LawfulOne`) the clause is an admission of states at this context
(`OwnerGradeOneTop.isStateAdmission_oneFace`). -/
theorem not_ownerLoweringBelow (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) {Lo Tops : Finset (Fin (ctx α).card)}
    (hLo : ∀ x ∈ Lo, x = cellC α 3) (h1 : cellC α 1 ∈ Tops) :
    ¬ H2.OwnerLoweringBelow (faceCell hp) (faceCell hp) (cellC α 2) (cellC α 1) 1
      (ctx α).rows.IsLawful (ctx α).rows.IsLawful Lo Tops := by
  intro hOL
  have hl1 := isSelfVisible_low.{u} 1 (by omega)
  have hl2 := isSelfVisible_low.{u} 2 le_rfl
  have hL : (ctx α).rows.IsLawful (lab low low low low) :=
    isLawful_lab hl1 hl1 hl1 hl2 le_rfl le_rfl le_rfl
  have h1l : (1 : Label.{u}) ≤ low := by simp [low]
  have hg : (ctx α).rows.IsLawful (lab low 1 low ⊥) :=
    isLawful_lab hl1 isSelfVisible_one' hl1 (isSelfVisible_bot 2) bot_le h1l le_rfl
  obtain ⟨W, hW, -, hWL, hWF⟩ := hOL isSelfVisible_one' hL hg fun x ↦ by
    rw [faceCell_eq_zero α hp x]
    rfl
  have hF := hWF (cellC α 1) h1 le_rfl
    ((visibilityReplace_sup_eq_bot α hLo (g := lab low 1 low ⊥) rfl).trans_lt
      (show (⊥ : Label.{u}) < 1 by simp))
  have h3 : min (W (cellC α 3)) 1 = 1 := (hWL (cellC α 3)).trans (min_eq_right h1l)
  exact absurd hF (not_le.mpr (one_lt_frontierAt α hW h3))

/-- **The clause is not an admission of states at the context** with the context itself as donor,
for every designation with the lost top `1` designated and the designated cells `Lo` within the cell
`3`: the donor provision fails at the cap `1` for the context face `(2, 2, 2, 2)`, the donor face
`(2, 2, 2, ⊥)` (a state of the clause: its frontier `2` is at most every designated top above the
replaced maximum `⊥` of `Lo`), and the served donor face `(2, 1, 2, ⊥)`.  This concerns the full
labellings (`rows.IsLawful`); between the grade-`1` faces (`H2.LawfulOne`) the clause is an
admission of states at this context (`OwnerGradeOneTop.isStateAdmission_oneFace`). -/
theorem not_isStateAdmission (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) {Lo Tops : Finset (Fin (ctx α).card)}
    (hLo : ∀ x ∈ Lo, x = cellC α 3) (h1 : cellC α 1 ∈ Tops) :
    ¬ H2.IsStateAdmission (faceCell hp) (faceCell hp) 1 (ctx α).rows.IsLawful
      (ctx α).rows.IsLawful (H2.SelfLowG (cellC α 2) (cellC α 1) 1 Lo Tops) := by
  intro hA
  have hl1 := isSelfVisible_low.{u} 1 (by omega)
  have hl2 := isSelfVisible_low.{u} 2 le_rfl
  have hL : (ctx α).rows.IsLawful (lab low low low low) :=
    isLawful_lab hl1 hl1 hl1 hl2 le_rfl le_rfl le_rfl
  have hR : (ctx α).rows.IsLawful (lab low low low ⊥) :=
    isLawful_lab hl1 hl1 hl1 (isSelfVisible_bot 2) bot_le le_rfl le_rfl
  have h1l : (1 : Label.{u}) ≤ low := by simp [low]
  have hf : (ctx α).rows.IsLawful (lab low 1 low ⊥) :=
    isLawful_lab hl1 isSelfVisible_one' hl1 (isSelfVisible_bot 2) bot_le h1l le_rfl
  have key : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  -- the context face and the donor face are a state of the clause
  have hadm : H2.SelfLowG (cellC α 2) (cellC α 1) 1 Lo Tops (lab low low low low)
      (lab low low low ⊥) := by
    intro t _ hlt
    have hfr : frontierAt (cellC α 2) (cellC α 1) 1 (lab low low low low) = low := by
      change min low (visibilityReplace 1 1 low) = low
      rw [hl1, min_self]
    rw [hfr]
    rcases key t with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact absurd ((visibilityReplace_sup_eq_bot α hLo (g := lab low low low ⊥) rfl).symm.trans_lt
        hlt) (show ¬ (⊥ : Label.{u}) < ⊥ from lt_irrefl _)
  obtain ⟨W, hW, -, hWL, hWadm⟩ := hA.donor isSelfVisible_one' hL hR
    (fun x ↦ by rw [faceCell_eq_zero α hp x]; rfl) hadm hf fun d ↦ by
      rcases key d with rfl | rfl | rfl | rfl
      · rfl
      · change min 1 1 = min low 1
        rw [min_self, min_eq_right h1l]
      · rfl
      · rfl
  have hF := hWadm (cellC α 1) h1
    ((visibilityReplace_sup_eq_bot α hLo (g := lab low 1 low ⊥) rfl).trans_lt
      (show (⊥ : Label.{u}) < 1 by simp))
  have h3 : min (W (cellC α 3)) 1 = 1 := (hWL (cellC α 3)).trans (min_eq_right h1l)
  exact absurd hF (not_le.mpr (one_lt_frontierAt α hW h3))

/-! #### The designation of the clause -/

/-- The cells labelled below `⊤` are the cell `3`. -/
theorem eq_three_of_label_ne_top (α : Ordinal.{u}) {x : Fin (ctx α).card}
    (hx : (ctx α).label x ≠ ⊤) : x = cellC α 3 := by
  have key : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases key x with h | h | h | h <;> subst h
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact absurd rfl hx
  · rfl

/-- The lost top `1` is not visible through the root face. -/
theorem one_notMem_visibleCells (α : Ordinal.{u}) :
    cellC α 1 ∉ (ctx α).toScheme.visibleCells Fin.castSuccEmb := by
  intro h
  obtain ⟨i, hi⟩ := Scheme.mem_visibleCells.mp h (show (1 : Fin 2) ∈ cells.scope 1 by decide)
  exact (Fin.castSucc_lt_last i).ne hi

/-- **The lost top `1` is not determined by the root**: `(2, 1, 2, ⊥)` and `(2, 2, 2, ⊥)` are
lawful, agree at the root cell `0` and differ at `1`. -/
theorem not_rootDet_one (α : Ordinal.{u}) : ¬ H2.RootDet (ctx α) (cellC α 1) := by
  intro hdet
  have hl1 := isSelfVisible_low.{u} 1 (by omega)
  have h1l : (1 : Label.{u}) ≤ low := by simp [low]
  have e := hdet (lab low 1 low ⊥) (lab low low low ⊥)
    (isLawful_lab hl1 isSelfVisible_one' hl1 (isSelfVisible_bot 2) bot_le h1l le_rfl)
    (isLawful_lab hl1 hl1 hl1 (isSelfVisible_bot 2) bot_le le_rfl le_rfl) fun y hy ↦ by
      have key : ∀ d : Fin 4, d ≠ 0 → (1 : Fin 2) ∈ cells.scope d := by decide
      by_cases hy0 : y = cellC α 0
      · rw [hy0]
        rfl
      · obtain ⟨i, hi⟩ := Scheme.mem_visibleCells.mp hy (key y hy0)
        exact absurd hi (Fin.castSucc_lt_last i).ne
  change (1 : Label.{u}) = low at e
  exact absurd e (by simp [low])

/-- **The designation of the clause at two points** (the cells of the donor labelled below `⊤` as
the designated cells, and among the designated tops every cell labelled `⊤` of grade at most `1`,
off the root and not determined by the root): the clause is not an admission of states at the
context with itself as donor, and owner lowering below the designated tops fails.  This concerns the
full labellings (`rows.IsLawful`); between the grade-`1` faces (`H2.LawfulOne`) the clause is an
admission of states at this context (`OwnerGradeOneTop.isStateAdmission_oneFace`). -/
theorem not_isStateAdmission_designated (α : Ordinal.{u}) {p : StageType.{u} α 1}
    (hp : restrictFace Fin.castSuccEmb (ctx α) = some p) {Lo Tops : Finset (Fin (ctx α).card)}
    (hLo : ∀ x ∈ Lo, (ctx α).label x ≠ ⊤)
    (hTops : ∀ x, (ctx α).label x = ⊤ → (ctx α).toCellScheme.grade x ≤ 1 →
      x ∉ (ctx α).toScheme.visibleCells Fin.castSuccEmb → ¬ H2.RootDet (ctx α) x → x ∈ Tops) :
    ¬ H2.IsStateAdmission (faceCell hp) (faceCell hp) 1 (ctx α).rows.IsLawful
        (ctx α).rows.IsLawful (H2.SelfLowG (cellC α 2) (cellC α 1) 1 Lo Tops) ∧
      ¬ H2.OwnerLoweringBelow (faceCell hp) (faceCell hp) (cellC α 2) (cellC α 1) 1
        (ctx α).rows.IsLawful (ctx α).rows.IsLawful Lo Tops := by
  have hLo' (x : Fin (ctx α).card) (hx : x ∈ Lo) : x = cellC α 3 :=
    eq_three_of_label_ne_top α (hLo x hx)
  have h1 := hTops (cellC α 1) rfl le_rfl (one_notMem_visibleCells α) (not_rootDet_one α)
  exact ⟨not_isStateAdmission α hp hLo' h1, not_ownerLoweringBelow α hp hLo' h1⟩

end VaughtConjecture.OwnerGradeOneTop

end

-- VaughtConjecture.Continuation.H2GeneralOwner
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2GeneralRaise
-- import VaughtConjecture.Continuation.H2OwnerOne

/-!
# h2 at every arity: owner lowering on the grade-`K` faces

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; below the full grade owner lowering below the designated tops
(`H2.OwnerLoweringBelowAt`) is a hypothesis.

**Owner lowering at the full grade** (`H2.ownerLoweringAt_full`): at `K = k + 1` the grade-`K`
faces are the lawful labellings (`H2.lawfulAt_iff_isLawful`), and owner lowering is
`FieldAdmission.ownerLowering_of_isLegal` (the capped lift from the root, which has grade at most
`k < K`, then the cap at `h` at the grade `K`); on one point (`k = 0`) there is no root and the cap
alone suffices.

**Below the full grade** (`K ≤ k`) the root has cells of grade `K`, which the cap at the grade `K`
would move; there owner lowering itself fails at some legal context (`OwnerGradeOne`), and the
named input is owner lowering below the designated tops (`H2.OwnerLoweringBelowAt`, in the form
`H2.OwnerLoweringBelow`).  `H2.hasRecCompletions_of_below` assembles it with the full grade.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-- When every cell has grade at most `K`, the grade-`K` faces are the lawful labellings. -/
theorem lawfulAt_iff_isLawful {m K : ℕ} {t : StageType.{u} α m}
    (hall : ∀ d, t.toCellScheme.grade d ≤ K) {W : Fin t.card → Label.{u}} :
    LawfulAt t K W ↔ t.rows.IsLawful W := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ ⟨hW.isLawfulBelow _, fun d hd ↦ absurd (hall d) hd⟩⟩
  exact hW.1.isLawful fun d ↦ ⟨subset_univ _, hall d⟩

/-- Owner lowering passes along equivalent classes of faces. -/
theorem ownerLowering_congr {ιC ιD ιR : Type*} {rc : ιR → ιC} {rd : ιR → ιD} {o r : ιC} {K : ℕ}
    {C C' : (ιC → Label.{u}) → Prop} {D D' : (ιD → Label.{u}) → Prop} (hC : ∀ f, C f ↔ C' f)
    (hD : ∀ f, D f ↔ D' f) (h : OwnerLowering rc rd o r K C D) :
    OwnerLowering rc rd o r K C' D' := by
  intro c hc L g hL hg hroot
  obtain ⟨W, hW, hWr, hWL, hWF⟩ := h hc ((hC L).mpr hL) ((hD g).mpr hg) hroot
  exact ⟨W, (hC W).mp hW, hWr, hWL, hWF⟩

/-- **Owner lowering on the grade-`K` faces at the full grade** `K = k + 1`. -/
theorem ownerLoweringAt_full {k n : ℕ} {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal)
    {g : Fin n ↪ Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt (k + 1) (g.trans Fin.castSuccEmb) (Fin.last k) o r)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
    {tb : StageType.{u} α (k + 1)} (htbp : restrictFace Fin.castSuccEmb tb = some p) :
    OwnerLowering (StageType.faceCell hp) (StageType.faceCell htbp) o r (k + 1)
      (LawfulAt t' (k + 1)) (LawfulAt tb (k + 1)) := by
  refine ownerLowering_congr (fun f ↦ (lawfulAt_iff_isLawful t'.grade_le).symm)
    (fun f ↦ (lawfulAt_iff_isLawful tb.grade_le).symm) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- one point: no root; cap the cells of the top grade at `h`
    have := isEmpty_card_zero p
    intro h hh L _ hL _ _
    refine ⟨fun d ↦ if t'.toCellScheme.grade d = 1 then min (L d) h else L d,
      hL.capTopGrade t'.grade_le hh, fun x ↦ isEmptyElim x, fun d ↦ ?_, ?_⟩
    · change min (if t'.toCellScheme.grade d = 1 then min (L d) h else L d) h = min (L d) h
      split_ifs
      · rw [min_assoc, min_self]
      · rfl
    · refine (min_le_left _ _).trans ?_
      simp only [hs.grade_owner, ite_true]
      exact min_le_right _ _
  · exact ownerLowering_of_isLegal hleg hp htbp hs.grade_owner hk (Nat.lt_succ_self k)
      t'.grade_le

/-- **Owner lowering below the designated tops on the grade-`K` faces, below the full grade**
(`K ≤ k`), at a source-gap context on `k + 1` points with the lost point last (a named input), in
the form `H2.OwnerLoweringBelow` of `VaughtConjecture.Continuation.H2OwnerOne`, for every
designation (non-top cells low, top cells of grade at most `K` off the root and not determined by
the root on the grade-`K` faces designated).  At `k = 1` it is owner lowering below the designated
tops between the grade-`1` faces (`H2.LawfulOne` is `H2.LawfulAt _ 1`).  Owner lowering itself
(`H2.OwnerLoweringAt`) fails at some legal context of grade `1`
(`OwnerGradeOne.not_ownerLowering_one`, on the lawful labellings; its obstruction is at cells of
grade `1`). -/
def OwnerLoweringBelowAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)), t'.IsLegal →
    ∀ (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r → K ≤ k →
    ∀ {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)}, tb.IsLegal →
      ∀ (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDetAt tb K x → x ∈ Tops) →
      OwnerLoweringBelow (StageType.faceCell hp) (StageType.faceCell htbp) o r K (LawfulAt t' K)
        (LawfulAt tb K) (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops

/-- **Completions with the reading property from owner lowering below the designated tops (below
the full grade) and the engine**: donor raising is `H2.donorRaisingAt`, owner lowering at the full
grade is `H2.ownerLoweringAt_full`, and the clause is an admission of states between the grade-`K`
faces (`H2.selfLow_isStateAdmissionGap_of_below`). -/
theorem hasRecCompletions_of_below {k : ℕ} (hOL : OwnerLoweringBelowAt.{u} k)
    (hEN : AdmittedCompletionsAt.{u} k) : HasRecCompletions.{u} k := by
  intro α K n t' hleg g o r hs p hp tb htbleg htbp Lo Tops hLo hLo' hTops _ hTops'
  refine hEN t' hleg g hs hp htbleg htbp hLo hTops ?_
  have hKk : K ≤ k + 1 := hs.grade_owner ▸ t'.grade_le o
  have hOLb : OwnerLoweringBelow (StageType.faceCell hp) (StageType.faceCell htbp) o r K
      (LawfulAt t' K) (LawfulAt tb K) (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops := by
    rcases Nat.lt_or_ge K (k + 1) with hlt | hge
    · exact hOL t' hleg g hs (Nat.lt_succ_iff.mp hlt) hp htbleg htbp hLo' hTops'
    · obtain rfl : K = k + 1 := le_antisymm hKk hge
      exact ownerLoweringBelow_of_ownerLowering (ownerLoweringAt_full hleg hs hp htbp) _ _
  refine selfLow_isStateAdmissionGap_of_below (rootTops' hp)
    (fun _ hf ↦ (frontier_le_lawfulAt hleg hs hf).1) (fun _ hf a ha ↦ ?_)
    (donorRaisingAt k t' hleg g hs hp htbleg htbp hLo' hTops') hOLb
  exact (frontier_le_lawfulAt hleg hs hf).2 _ ((StageType.label_faceCell hp a).trans ha.1) ha.2

/-- **h2 with the lost point last at every arity from owner lowering below the designated tops
(below the full grade) and the engine** on the grade-`K` faces. -/
theorem coatomCutoffDeterminationLast_of_below_engine (hOL : ∀ k, OwnerLoweringBelowAt.{u} k)
    (hEN : ∀ k, AdmittedCompletionsAt.{u} k) : CoatomCutoffDeterminationLast.{u} :=
  coatomCutoffDeterminationLast_of_hasRecCompletions fun k ↦
    hasRecCompletions_of_below (hOL k) (hEN k)

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.H2OwnerAt
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2GeneralOwner

/-!
# Owner lowering below the designated tops on the grade-`K` faces

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; the residual `H2.RootBelowTops` is a hypothesis.

On `k + 1` points with the lost point last, below the full grade (`K ≤ k`), the root (the cells of
the common face, which avoid the lost point) has cells of grade `K`, so the cap at the grade `K` of
`FieldAdmission.ownerLowering_of_isLegal` would move them.  Here the cap is taken only on the cells
through the lost point (`CellScheme.Rows.IsLawful.min_const_of_mem_scope`), after the capped lift
of the donor face's root at the cap `h` (bountifulness from the root face to `(univ, K)`).  The
owner has full scope, so it is capped, and the frontier is at most the cap.  Availability at the
capped cells asks that the cells avoiding the lost point, the root, be at most the cap; on the
grade-`K` faces the cells above `K` are `⊥`.  So the cap must lie between `h`, the replaced maximum
of the root of the donor face, and every designated top concerned.

* **The residual** (`H2.RootBelowTops`, a named condition on the donor faces): for every donor face
  and every designated top `t` at least `h` and above the replaced maximum of the designated cells
  below the top, the replaced maximum of the root is at most `t`.
* **The implication** (`H2.ownerLoweringBelow_of_rootBelowTops`, every arity `k + 1` and every
  `K ≤ k`; `H2.ownerLoweringBelowAt_of_rootBelowTopsAt`, the form `H2.OwnerLoweringBelowAt k`).
* **No root top** (`H2.rootBelowTops_of_forall_ne_top`): when no root cell of the donor is labelled
  `⊤`, every root cell is a designated cell below the top, and the residual holds.

The residual can fail only through root cells labelled `⊤`: a root top `a` of grade at most `K`
whose value in the donor face is above a designated top.  Then every lowered face has the value of
`a` at `a`, and availability bounds the frontier from below by it as soon as the owner and the lost
top are the only cells of graded indices above that of `a` (argued; on two points the lost top and
the owner share the graded index `(univ, 1)` at `K = 1`, so the configuration needs three points).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission

variable {α : Ordinal.{u}}

/-- **The root below the designated tops** (a named condition on the donor faces): for every cap
`h` self-visible at `K`, every donor face `g`, and every designated top `t` with `h ≤ g t` above the
replaced maximum of `Lo`, the replaced maximum of `g` on the root is at most `g t`. -/
def RootBelowTops {ιR ιD : Type*} [Fintype ιR] (rd : ιR → ιD) (K : ℕ)
    (D : (ιD → Label.{u}) → Prop) (Lo Tops : Finset ιD) : Prop :=
  ∀ {h : Label.{u}}, IsSelfVisible K h → ∀ {g : ιD → Label.{u}}, D g → ∀ t ∈ Tops, h ≤ g t →
    visibilityReplace K K (Lo.sup g) < g t →
      visibilityReplace K K (Finset.univ.sup fun x ↦ g (rd x)) ≤ g t

/-- **Owner lowering below the designated tops on the grade-`K` faces from the root below the
designated tops**, at a legal source-gap context of grade `K ≤ k` on `k + 1` points with the lost
point last: the capped lift of the root of the donor face at `h`, then the cap at
`max h (visibilityReplace K K (sup of the root))` on the cells through the lost point. -/
theorem ownerLoweringBelow_of_rootBelowTops {k n K : ℕ} {t' : StageType.{u} α (k + 1)}
    (hleg : t'.IsLegal) {g₀ : Fin n ↪ Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g₀.trans Fin.castSuccEmb) (Fin.last k) o r) (hKk : K ≤ k)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
    {tb : StageType.{u} α (k + 1)} (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {Lo Tops : Finset (Fin tb.card)}
    (hres : RootBelowTops (StageType.faceCell htbp) K (LawfulAt tb K) Lo Tops) :
    OwnerLoweringBelow (StageType.faceCell hp) (StageType.faceCell htbp) o r K (LawfulAt t' K)
      (LawfulAt tb K) Lo Tops := by
  classical
  intro h hh L g hL hg hroot
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  -- the root of the donor face, lawful on the common face
  have hetb := StageType.comap_toScheme_of_restrictFace htbp
  have het := StageType.comap_toScheme_of_restrictFace hp
  obtain ⟨hfm, -⟩ := (StageType.restrictFace_eq_some_iff (t := t') (f := Fin.castSuccEmb)).mp hp
  have hXle : Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), K) ≤
      ((univ : Finset (Fin (k + 1))), K) := ⟨subset_univ _, le_rfl⟩
  have hy : p.rows.IsLawfulBelow ((univ : Finset (Fin k)), K)
      (fun i ↦ g (StageType.faceCell htbp i)) :=
    (Scheme.isLawfulBelow_faceCell_iff hetb _ g).mpr (by exact hg.1.mono hXle)
  have hinj : Function.Injective (StageType.faceCell hp) := by
    intro i j hij
    have := (t'.toScheme.cellMap Fin.castSuccEmb).injective hij
    exact Fin.cast_injective _ this
  set x : Fin t'.card → Label.{u} := Function.extend (StageType.faceCell hp)
    (fun i ↦ g (StageType.faceCell htbp i)) (fun _ ↦ ⊥)
  have hx (i : Fin p.card) : x (StageType.faceCell hp i) = g (StageType.faceCell htbp i) :=
    hinj.extend_apply _ _ i
  have hpX : t'.rows.IsLawfulBelow
      (Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), K)) (fun d ↦ x d) := by
    refine (Scheme.isLawfulBelow_faceCell_iff het _ x).mp ?_
    convert hy using 2 with i
    exact hx i.1
  have hX : Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), K) ∈
      t'.toCellScheme.gradedFaces := ⟨hfm, hK0, by simpa using hKk⟩
  have hY : ((univ : Finset (Fin (k + 1))), K) ∈ t'.toCellScheme.gradedFaces :=
    ⟨t'.univ_mem_faces, hK0, by simp; omega⟩
  have hlift := (CellScheme.Rows.cappedLift_iff_forall_exists hXle).mp
    (hleg.isBountiful hX hY hXle) h hh (fun d ↦ x d) (fun d ↦ L d) hpX hL.1 (fun d ↦ ?_)
  rotate_left
  · have hvis : d.1 ∈ t'.toScheme.visibleCells Fin.castSuccEmb := by
      refine Scheme.mem_visibleCells.mpr fun y hy ↦ ?_
      have hy' : y ∈ (univ : Finset (Fin k)).map Fin.castSuccEmb := d.2.1 (mem_coe.mp hy)
      obtain ⟨i, -, hi⟩ := mem_map.mp hy'
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Scheme.exists_faceCell_eq het hvis
    change min (L d.1) h = min (x d.1) h
    rw [← hi]
    change min (L (StageType.faceCell hp i)) h = min (x (StageType.faceCell hp i)) h
    rw [hx]
    exact (hroot i).symm
  obtain ⟨q', hq', hq'L, hq'x⟩ := hlift
  -- the capped lift, `⊥` above `K`
  set W₁ : Fin t'.card → Label.{u} := fun d ↦
    if hd : d ∈ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K) then q' ⟨d, hd⟩
    else ⊥ with hW₁def
  have hW₁in {d : Fin t'.card} (hd : d ∈ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K)) :
      W₁ d = q' ⟨d, hd⟩ := dite_eq_left hd
  have hW₁out {d : Fin t'.card}
      (hd : d ∉ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K)) : W₁ d = ⊥ :=
    dite_eq_right hd
  have hW₁law : t'.rows.IsLawfulBelow ((univ : Finset (Fin (k + 1))), K) (fun d ↦ W₁ d) := by
    convert hq' using 1
    exact funext fun d ↦ hW₁in d.2
  have hW₁root (i : Fin p.card) :
      W₁ (StageType.faceCell hp i) = g (StageType.faceCell htbp i) := by
    by_cases hd : StageType.faceCell hp i ∈ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K)
    · rw [hW₁in hd]
      have hvX : StageType.faceCell hp i ∈ t'.toCellScheme.below
          (Prod.map (Finset.map Fin.castSuccEmb) id ((univ : Finset (Fin k)), K)) :=
        ⟨show t'.toCellScheme.scope (StageType.faceCell hp i) ⊆ _ by
          rw [StageType.scope_faceCell]; exact map_subset_map.mpr (subset_univ _), hd.2⟩
      exact (hq'x ⟨_, hvX⟩).trans (hx i)
    · rw [hW₁out hd]
      refine (hg.2 _ fun hle ↦ hd ⟨subset_univ _, ?_⟩).symm
      change t'.toCellScheme.grade (StageType.faceCell hp i) ≤ K
      rw [StageType.grade_faceCell] at hle ⊢
      exact hle
  -- the cap through the lost point
  obtain ⟨S, hSdef⟩ : ∃ S, S = Finset.univ.sup fun x ↦ g (StageType.faceCell htbp x) :=
    ⟨_, rfl⟩
  have hSle (z : Fin p.card) : g (StageType.faceCell htbp z) ≤ S := by
    rw [hSdef]
    exact Finset.le_sup (f := fun x ↦ g (StageType.faceCell htbp x)) (mem_univ z)
  obtain ⟨c, hcdef⟩ : ∃ c, c = max h (visibilityReplace K K S) := ⟨_, rfl⟩
  have hhc : h ≤ c := by rw [hcdef]; exact le_max_left _ _
  have hSc : S ≤ c := by
    rw [hcdef]; exact (le_visibilityReplace (by omega) S).trans (le_max_right _ _)
  have hc : IsSelfVisible K c := by
    rcases le_total h (visibilityReplace K K S) with hle | hle
    · rw [hcdef, max_eq_right hle]
      exact visibilityReplace_self_visibilityReplace le_rfl _
    · rw [hcdef, max_eq_left hle]
      exact hh
  have hroot_c : ∀ s : t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K),
      Fin.last k ∉ t'.toCellScheme.scope s.1 → W₁ s.1 ≤ c := fun s hsl ↦ by
    obtain ⟨z, hz⟩ := StageType.exists_faceCell_eq_of_last_notMem hp hsl
    rw [← hz, hW₁root]
    exact (hSle z).trans hSc
  have hWlaw : t'.rows.IsLawfulBelow ((univ : Finset (Fin (k + 1))), K) (fun d ↦
      if Fin.last k ∈ t'.toCellScheme.scope d.1 then min (W₁ d.1) c else W₁ d.1) :=
    CellScheme.Rows.isLawfulBelow_iff.mpr
      ((CellScheme.Rows.isLawfulBelow_iff.mp hW₁law).min_const_of_mem_scope (Fin.last k)
        (K := K) (fun d ↦ d.2.2) hc fun s _ _ _ hsl _ ↦ hroot_c s hsl)
  refine ⟨fun d ↦ if Fin.last k ∈ t'.toCellScheme.scope d then min (W₁ d) c else W₁ d,
    ⟨hWlaw, fun d hd ↦ ?_⟩, fun i ↦ ?_, fun d ↦ ?_, fun t ht hgt hlt ↦ ?_⟩
  · have hdo : d ∉ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K) := fun h' ↦ hd h'.2
    change (if Fin.last k ∈ t'.toCellScheme.scope d then min (W₁ d) c else W₁ d) = ⊥
    rw [hW₁out hdo]
    split_ifs
    · exact min_eq_left bot_le
    · rfl
  · change (if Fin.last k ∈ t'.toCellScheme.scope (StageType.faceCell hp i) then
      min (W₁ (StageType.faceCell hp i)) c else W₁ (StageType.faceCell hp i)) = _
    rw [ite_eq_right (StageType.last_notMem_scope_faceCell hp i), hW₁root]
  · have hW₁L : min (W₁ d) h = min (L d) h := by
      by_cases hd : d ∈ t'.toCellScheme.below ((univ : Finset (Fin (k + 1))), K)
      · rw [hW₁in hd]
        exact hq'L ⟨d, hd⟩
      · rw [hW₁out hd, hL.2 d fun h' ↦ hd ⟨subset_univ _, h'⟩]
    change min (if Fin.last k ∈ t'.toCellScheme.scope d then min (W₁ d) c else W₁ d) h = _
    split_ifs
    · rw [min_assoc, min_eq_right hhc, hW₁L]
    · exact hW₁L
  · have hco : c ≤ g t := by
      rw [hcdef]
      refine max_le hgt ?_
      have := hres hh hg t ht hgt hlt
      rwa [← hSdef] at this
    have hlo : Fin.last k ∈ t'.toCellScheme.scope o := by
      rw [hs.scope_owner]; exact mem_univ _
    refine (min_le_left _ _).trans ?_
    change (if Fin.last k ∈ t'.toCellScheme.scope o then min (W₁ o) c else W₁ o) ≤ g t
    rw [ite_eq_left hlo]
    exact (min_le_right _ _).trans hco

/-- **The root below the designated tops when no root cell is a top**: every root cell is then a
designated cell below the top (or `⊥` on the grade-`K` faces). -/
theorem rootBelowTops_of_forall_ne_top {k K : ℕ} {p : StageType.{u} α k}
    {tb : StageType.{u} α (k + 1)} (htbp : restrictFace Fin.castSuccEmb tb = some p)
    {Lo Tops : Finset (Fin tb.card)} (hLo : ∀ x, tb.label x ≠ ⊤ → x ∈ Lo)
    (hnt : ∀ x : Fin p.card, p.label x ≠ ⊤) :
    RootBelowTops (StageType.faceCell htbp) K (LawfulAt tb K)
      (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops := by
  intro h _ g hg t _ _ hlt
  refine (monotone_visibilityReplace le_rfl ?_).trans hlt.le
  refine Finset.sup_le fun x _ ↦ ?_
  by_cases hx : tb.toCellScheme.grade (StageType.faceCell htbp x) ≤ K
  · refine Finset.le_sup (f := g) (mem_filter.mpr ⟨hLo _ ?_, hx⟩)
    rw [StageType.label_faceCell]
    exact hnt x
  · rw [hg.2 _ hx]
    exact bot_le

/-- **The root below the designated tops at every legal context of arity `k + 1`** (a named
condition, in the binders of `H2.OwnerLoweringBelowAt`). -/
def RootBelowTopsAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)), t'.IsLegal →
    ∀ (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r → K ≤ k →
    ∀ {p : StageType.{u} α k} (_ : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)}, tb.IsLegal →
      ∀ (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDetAt tb K x → x ∈ Tops) →
      RootBelowTops (StageType.faceCell htbp) K (LawfulAt tb K)
        (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops

/-- **`H2.OwnerLoweringBelowAt k` from the root below the designated tops**, at every arity
`k + 1` (`H2.ownerLoweringBelow_of_rootBelowTops`). -/
theorem ownerLoweringBelowAt_of_rootBelowTopsAt {k : ℕ} (hres : RootBelowTopsAt.{u} k) :
    OwnerLoweringBelowAt.{u} k := by
  intro α K n t' hleg g o r hs hKk p hp tb htbleg htbp Lo Tops hLo hTops
  exact ownerLoweringBelow_of_rootBelowTops hleg hs hKk hp htbp
    (hres t' hleg g hs hKk hp htbleg htbp hLo hTops)

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.H2OwnerGeneral
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.H2OwnerAt

/-!
# Owner lowering below the designated tops on the grade-`K` faces at every arity

Roadmap, Layer 3 ((R2) of the table of 3.4: coatom cutoff determination at source-gap contexts,
`Realization.CoatomCutoffDetermination`, written **h2** in the names of this family of modules).
Every declaration is proved; at general arity the condition `H2.TopsAtLeastGradeAt` is a
hypothesis.

On `k + 1` points with the lost point last, below the full grade (`K ≤ k`), **owner lowering
below the designated tops on the grade-`K` faces** (`H2.OwnerLoweringBelowAt k`) holds with no
condition on the root of the donor faces (`H2.RootBelowTops` is not used), under the named
condition `H2.TopsAtLeastGrade` on the designated tops; at `k = 1` with no condition
(`H2.ownerLoweringBelowAt_one`).

**The lowered face at a cap `c > ⊥`** (`H2.exists_lowered_at_succ`, at every grade, the full grade
`K = k + 1` included; below the full grade `H2.exists_lowered_at`), self-visible at `K`, at least
`h` and at least every root cell not labelled `⊤`.  Let `W₁` be the capped lift at `h` from the
root of the donor face (bountifulness).  If its frontier is at most `c` it serves.  Otherwise the
owner is above `c`; with `c'` the next label self-visible at `K` above `c`
(`H2.exists_next_isSelfVisible`, nothing strictly between), `W₁` capped at `c'` has its largest
label at the owner.  Cap it at `c` at the cells read by the owner at most the **threshold**
`visibilityReplace K K (rowAt o r)` (`H2.capBelowAt`): a grade-`K` face
(`H2.lawfulAt_capBelowAt_of_max`) with frontier at most `c`, agreeing with the root of the donor
face capped at `c'` (root tops are read above the threshold by the strict source gaps; the other
root cells are below `c`).  The capped lift at `c'` from the root of the donor face with this face
as ambient restores the root exactly and keeps the frontier.  The capped face is lawful:
* at a capped cell, locality is that of the face capped at `c`;
* at a cell `s` not capped, the row of the owner is lawful (consistency), so its values below `s`,
  capped at its value at `s`, are a transformation `τ` of the row of `s`; the capped cells below
  `s` are those whose argument has `τ`-image at most the threshold, a set closed downward and
  invariant under replacement at every threshold up to the grade of `s`, and capping the shifter
  of `s` there gives a witness (`H2.isWitness_capBelowAt`, which needs `c > ⊥`);
* availability from a source `s` not capped is served by the cell serving it in the row of the
  owner, not capped, and above `s` since the face is a transformation of the row of the owner
  (the owner carries the largest label).

**The cap** (`H2.ownerLoweringBelow_of_topsAtLeastGrade`).  With the designated cells below the top
`Lo` (every cell not labelled `⊤`), take `c = max h (visibilityReplace K K (Lo.sup g))`, at most
every designated top concerned.  If it is `⊥` (so `h = ⊥` and the low maximum is `⊥`), take `c = K`,
the least label above `⊥` self-visible at `K`; it is at most every designated top concerned under
**`H2.TopsAtLeastGrade`**: every designated top above `⊥` of a donor face with low maximum `⊥` is
at least `K`.  This holds at `K = 1` (`H2.topsAtLeastGrade_one`) and when the designated tops have
grade `K` (`H2.topsAtLeastGrade_of_grade`).

The two claims are separate: **two-point owner lowering is unconditional**
(`H2.ownerLoweringBelowAt_one`); **general-arity owner lowering assumes `H2.TopsAtLeastGradeAt k`**
(`H2.ownerLoweringBelowAt_of_topsAtLeastGradeAt`).

**The residual** (argued; neither the refutation nor a legal instance is compiled in this library):
`h = ⊥`, low maximum `⊥`, and a designated top `t` of grade below `K` with `⊥ < g t < K`.  The
frontier, self-visible at `K`, must then be `⊥`.  Capping at `⊥` fails: if the owner reads the lost
top at `μ + j` and a root top at `μ + j'` in the same block (`j < K < j'`, so the strict gap `μ + K
< μ + j'` holds), a witness sending `μ + j` to `⊥` sends `μ + j'` to `⊥` (replacement at a threshold
above `j'`), so the lost top at `⊥` forces the root top or the owner to `⊥`; when the owner is the
only cell of its graded index above that root top of grade `K`, availability keeps the owner above
`⊥`.  So a context on three points with these readings and such a donor would refute owner lowering
below the designated tops there.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.H2

open Finset Label StageType FieldAdmission CellScheme

/-! ### Labels -/

/-- Replacement keeps a label above a bound self-visible at the threshold above it
(`Label.lt_visibilityReplace_of_lt`, moved from this namespace to
`VaughtConjecture.Label.Visibility`; this name forwards to it). -/
theorem lt_visibilityReplace_of_lt {k i : ℕ} (hi : i ≤ k) {θ y : Label.{u}}
    (hθ : IsSelfVisible k θ) (hy : θ < y) : θ < visibilityReplace k i y :=
  Label.lt_visibilityReplace_of_lt hi hθ hy

/-- **The next label self-visible at `K`**: above a label `⊥ < c < ⊤` self-visible at `K` there is a
label `c'` self-visible at `K` with nothing strictly between. -/
theorem exists_next_isSelfVisible {K : ℕ} {c : Label.{u}} (hc : IsSelfVisible K c)
    (hc0 : ⊥ < c) (hct : c ≠ ⊤) :
    ∃ c' : Label.{u}, IsSelfVisible K c' ∧ c < c' ∧ ∀ x, c < x → c' ≤ x := by
  induction c using recBotCoeTop with
  | bot => exact absurd hc0 (lt_irrefl _)
  | top => exact absurd rfl hct
  | coe μ =>
    obtain ⟨ν₀, hν₀, j, rfl⟩ := exists_eq_add_natCast_isSuccPrelimit μ
    have hjK : K ≤ j := (isSelfVisible_coe_add_natCast_iff hν₀).mp hc
    have hsucc : ν₀ + ((j + 1 : ℕ) : Ordinal.{u}) = Order.succ (ν₀ + (j : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one, add_assoc, Nat.cast_succ]
    refine ⟨((ν₀ + ((j + 1 : ℕ) : Ordinal.{u}) : Ordinal.{u}) : Label.{u}),
      isSelfVisible_coe_add hν₀ (by omega), ?_, fun x hx ↦ ?_⟩
    · rw [hsucc]
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Order.lt_succ _))
    · induction x using recBotCoeTop with
      | bot => exact absurd hx (not_lt_bot)
      | top => exact le_top
      | coe ν =>
        rw [hsucc]
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
          (Order.succ_le_of_lt (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hx))))

/-- **Capping a shifter below a threshold of another reading, at a bound `M` of the grades.**  Let
`(g, σ)` and `(gτ, τ)` be witnesses, `θ` self-visible at `M` and below `gτ M`, and `c > ⊥`
self-visible at `M`.  Capping `σ` at `c` at the arguments `x` with `τ x ≤ θ` gives a witness with
the suppressor truncated above `M`: the set `τ x ≤ θ` is closed downward and invariant under
replacement at every threshold at most `M`. -/
theorem isWitness_capBelowAt {M : ℕ} {g gτ : ℕ → Label.{u}} {σ τ : Label.{u} → Label.{u}}
    (hw : IsWitness g σ) (hτ : IsWitness gτ τ) {θ c : Label.{u}} (hθ : IsSelfVisible M θ)
    (hθg : θ < gτ M) (hc : IsSelfVisible M c) (hc0 : ⊥ < c) :
    IsWitness (fun n ↦ if n ≤ M then g n else ⊥)
      (fun x ↦ if τ x ≤ θ then min (σ x) c else σ x) := by
  have hw' := hw.truncate M
  have hinv (x : Label.{u}) {k i : ℕ} (hk : k ≤ M) (hi : i ≤ k) :
      τ (visibilityReplace k i x) ≤ θ ↔ τ x ≤ θ := by
    have hθk : θ < gτ k := hθg.trans_le (hτ.antitone hk)
    constructor
    · intro h
      by_contra hx
      have hx' : θ < τ x := not_le.mp hx
      by_cases hg : τ x ≤ gτ k
      · rw [hτ.visibilityReplace_comm x k hg i hi] at h
        exact (lt_visibilityReplace_of_lt hi (hθ.mono hk) hx').not_ge h
      · exact (hθk.trans (hτ.lt_apply_visibilityReplace (not_le.mp hg) hi)).not_ge h
    · intro h
      rw [hτ.visibilityReplace_comm x k (h.trans hθk.le) i hi]
      calc visibilityReplace k i (τ x) ≤ visibilityReplace k i θ :=
            monotone_visibilityReplace hi h
        _ = θ := (hθ.mono hk).visibilityReplace_eq i
  refine ⟨hw'.antitone, hw'.isSelfVisible, ?_, ?_, ?_⟩
  · simp only [hw.map_bot, hτ.map_bot, bot_le, ite_true, min_eq_left]
  · intro x y hxy
    simp only
    split_ifs with h1 h2 h2
    · exact min_le_min_right c (hw.monotone hxy)
    · exact (min_le_left _ _).trans (hw.monotone hxy)
    · exact absurd ((hτ.monotone hxy).trans h2) h1
    · exact hw.monotone hxy
  · intro x k hx i hi
    by_cases hk : k ≤ M
    · simp only [hinv x hk hi]
      have hck : IsSelfVisible k c := hc.mono hk
      split_ifs with hP
      · have hx' : min (σ x) c ≤ g k := by simpa [hP, hk] using hx
        rw [visibilityReplace_min hi, hck.visibilityReplace_eq]
        by_cases hσ : σ x ≤ g k
        · rw [hw.visibilityReplace_comm x k hσ i hi]
        · have hcg : c ≤ g k := by
            rcases le_total (σ x) c with h | h
            · exact absurd ((min_eq_left h) ▸ hx') hσ
            · exact (min_eq_right h) ▸ hx'
          have hlt : c < σ x := hcg.trans_lt (not_le.mp hσ)
          rw [min_eq_right (hcg.trans (hw.lt_apply_visibilityReplace (not_le.mp hσ) hi).le),
            min_eq_right (lt_visibilityReplace_of_lt hi hck hlt).le]
      · have hx' : σ x ≤ g k := by simpa [hP, hk] using hx
        exact hw.visibilityReplace_comm x k hx' i hi
    · have hx' : (if τ x ≤ θ then min (σ x) c else σ x) = ⊥ := by
        simpa only [hk, ite_false, le_bot_iff] using hx
      have hσ0 : σ x = ⊥ := by
        split_ifs at hx' with hP
        · rcases le_total (σ x) c with h | h
          · exact (min_eq_left h) ▸ hx'
          · exact absurd ((min_eq_right h) ▸ hx') hc0.ne'
        · exact hx'
      have hcomm := hw'.visibilityReplace_comm x k (by simp only [hk, ite_false, hσ0, le_refl]) i hi
      rw [hσ0, visibilityReplace_bot] at hcomm
      have hle : (if τ (visibilityReplace k i x) ≤ θ then min (σ (visibilityReplace k i x)) c
          else σ (visibilityReplace k i x)) ≤ σ (visibilityReplace k i x) := by
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      rw [hx', visibilityReplace_bot]
      exact le_bot_iff.mp (hcomm ▸ hle)

/-! ### Capping below the threshold of the owner -/

section Cap

variable {α : Ordinal.{u}} {m K : ℕ} {t' : StageType.{u} α m} {n : ℕ} {h₀ : Fin n ↪ Fin m}
  {l : Fin m} {o r : Fin t'.card}

/-- The **threshold** of a context of grade `K` at the owner: the replaced reading of the lost
top. -/
noncomputable def thresholdAt (t' : StageType.{u} α m) (K : ℕ) (o r : Fin t'.card) : Label.{u} :=
  visibilityReplace K K (t'.rowAt o r)

/-- **The labelling capped below the threshold**: capped at `c` at the cells read by the owner at
most the threshold. -/
noncomputable def capBelowAt (t' : StageType.{u} α m) (K : ℕ) (o r : Fin t'.card)
    (W : Fin t'.card → Label.{u}) (c : Label.{u}) (d : Fin t'.card) : Label.{u} :=
  if t'.rowAt o d ≤ thresholdAt t' K o r then min (W d) c else W d

theorem capBelowAt_le (W : Fin t'.card → Label.{u}) (c : Label.{u}) (d : Fin t'.card) :
    capBelowAt t' K o r W c d ≤ W d := by
  unfold capBelowAt
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem capBelowAt_of_le {W : Fin t'.card → Label.{u}} {c : Label.{u}} {d : Fin t'.card}
    (hd : t'.rowAt o d ≤ thresholdAt t' K o r) : capBelowAt t' K o r W c d = min (W d) c := by
  simp only [capBelowAt, hd, ↓reduceIte]

theorem capBelowAt_of_not_le {W : Fin t'.card → Label.{u}} {c : Label.{u}} {d : Fin t'.card}
    (hd : ¬ t'.rowAt o d ≤ thresholdAt t' K o r) : capBelowAt t' K o r W c d = W d := by
  simp only [capBelowAt, hd, ↓reduceIte]

/-- **Capping below the threshold keeps a grade-`K` face carrying its largest label at the
owner**, for a cap `c > ⊥` self-visible at `K`.  At a capped cell, locality is that of the face
capped at `c`.  At a cell `s` not capped, the row of the owner is lawful (consistency), so its
values below `s`, capped at its value at `s`, are a transformation `τ` of the row of `s`; the
capped cells below `s` are those whose argument has `τ`-image at most the threshold, and capping
the shifter of `s` there gives a witness (`H2.isWitness_capBelowAt` at the grade of `s`).
Availability from a capped source is that of the face; from a source `s` not capped it is served
by the cell `u` serving `s` in the row of the owner: `u` is not capped, and the face, below its
value at the owner, is a transformation of the row of the owner, so `s` is at most `u` there. -/
theorem lawfulAt_capBelowAt_of_max (hleg : t'.IsLegal) (hs : t'.IsSourceGapContextAt K h₀ l o r)
    {W : Fin t'.card → Label.{u}} (hW : LawfulAt t' K W) (hmax : ∀ d, W d ≤ W o)
    {c : Label.{u}} (hc : IsSelfVisible K c) (hc0 : ⊥ < c) :
    LawfulAt t' K (capBelowAt t' K o r W c) := by
  classical
  set X := t'.toCellScheme.gradedIndex o with hX
  set θ := thresholdAt t' K o r
  have hgi : X = ((univ : Finset (Fin m)), K) := Prod.ext hs.scope_owner hs.grade_owner
  have hθ : IsSelfVisible K θ := visibilityReplace_self_visibilityReplace le_rfl _
  have hmem (d : Fin t'.card) : d ∈ t'.toCellScheme.below X ↔ t'.toCellScheme.grade d ≤ K := by
    rw [hgi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_univ _, h⟩⟩
  have hWX : t'.rows.IsLawfulBelow X (fun d ↦ W d) := by rw [hgi]; exact hW.1
  obtain ⟨hWo, hWl, hWa⟩ := Rows.isLawfulBelow_iff_forall.mp hWX
  have hRX : t'.rows.IsLawfulBelow X (fun d ↦ t'.rowAt o d) := by
    convert hleg.isConsistent o using 1
    funext d
    exact Scheme.rowAt_of_mem d.2
  obtain ⟨-, hRl, hRa⟩ := Rows.isLawfulBelow_iff_forall.mp hRX
  refine ⟨?_, fun d hd ↦ le_bot_iff.mp ((capBelowAt_le W c d).trans (hW.2 d hd).le)⟩
  have key : t'.rows.IsLawfulBelow X (fun d ↦ capBelowAt t' K o r W c d) := by
    refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun d hd ↦ ?_, fun s hs' ↦ ?_, fun s t ht hst hg ↦ ?_⟩
    · -- order
      unfold capBelowAt
      split_ifs
      · exact (hWo d hd).min (hc.mono ((hmem d).mp hd))
      · exact hWo d hd
    · -- locality
      have hsK : t'.toCellScheme.grade s ≤ K := (hmem s).mp hs'
      have hgle (d : t'.toCellScheme.below (t'.toCellScheme.gradedIndex s)) :
          t'.toCellScheme.grade d.1 ≤ t'.toCellScheme.grade s := d.2.2
      by_cases hZs : t'.rowAt o s ≤ θ
      · convert (hWl s hs').min_const (K := K) (fun d ↦ (hgle d).trans hsK) hc using 2 with d
        rw [capBelowAt_of_le hZs]
        by_cases hZd : t'.rowAt o d ≤ θ
        · rw [capBelowAt_of_le hZd, min_min_min_comm, min_self]
        · rw [capBelowAt_of_not_le hZd, min_assoc]
      · obtain ⟨g, σ, hw, heq⟩ := hWl s hs'
        obtain ⟨gτ, τ, hτ, heqτ⟩ := hRl s hs'
        set M := t'.toCellScheme.grade s with hM
        have hθs : θ < t'.rowAt o s := not_le.mp hZs
        have hgτ : θ < gτ M := by
          have e : min (t'.rowAt o s) (t'.rowAt o s) = min (τ (t'.rows.row s
              ⟨s, t'.toCellScheme.mem_below_gradedIndex s⟩)) (gτ M) :=
            heqτ ⟨s, t'.toCellScheme.mem_below_gradedIndex s⟩
          rw [min_self] at e
          exact hθs.trans_le (e ▸ min_le_right _ _)
        refine ⟨_, _, isWitness_capBelowAt (M := M) hw hτ (hθ.mono hsK) hgτ (hc.mono hsK) hc0,
          fun d ↦ ?_⟩
        have hgd : t'.toCellScheme.grade d.1 ≤ M := hgle d
        have e : min (W d) (W s) = min (σ (t'.rows.row s d)) (g (t'.toCellScheme.grade d.1)) :=
          heq d
        have eτ : min (t'.rowAt o d) (t'.rowAt o s) =
            min (τ (t'.rows.row s d)) (gτ (t'.toCellScheme.grade d.1)) := heqτ d
        have hθd : θ < gτ (t'.toCellScheme.grade d.1) := hgτ.trans_le (hτ.antitone hgd)
        change min (capBelowAt t' K o r W c d) (capBelowAt t' K o r W c s) =
          min (if τ (t'.rows.row s d) ≤ θ then min (σ (t'.rows.row s d)) c
            else σ (t'.rows.row s d)) (if t'.toCellScheme.grade d.1 ≤ M then g _ else ⊥)
        simp only [hgd, ↓reduceIte]
        rw [capBelowAt_of_not_le hZs]
        by_cases hP : τ (t'.rows.row s d) ≤ θ
        · have hZd : t'.rowAt o d ≤ θ := by
            have h1 : min (t'.rowAt o d) (t'.rowAt o s) ≤ θ := by
              rw [eτ, min_eq_left (hP.trans hθd.le)]
              exact hP
            rcases le_total (t'.rowAt o d) (t'.rowAt o s) with h | h
            · rwa [min_eq_left h] at h1
            · rw [min_eq_right h] at h1
              exact absurd h1 (not_le.mpr hθs)
          simp only [hP, ↓reduceIte]
          rw [capBelowAt_of_le hZd, min_right_comm, e, min_right_comm]
        · have hZd : ¬ t'.rowAt o d ≤ θ := by
            intro hZd
            have h1 : min (t'.rowAt o d) (t'.rowAt o s) ≤ θ := (min_le_left _ _).trans hZd
            rw [eτ] at h1
            rcases le_total (τ (t'.rows.row s d)) (gτ (t'.toCellScheme.grade d.1)) with h | h
            · exact hP ((min_eq_left h) ▸ h1)
            · exact absurd ((min_eq_right h) ▸ h1) (not_le.mpr hθd)
          simp only [hP, ↓reduceIte]
          rw [capBelowAt_of_not_le hZd, e]
    · -- availability
      by_cases hZs : t'.rowAt o s ≤ θ
      · obtain ⟨u, hu, hle⟩ := hWa s t ht hst hg
        refine ⟨u, hu, ?_⟩
        rw [capBelowAt_of_le hZs]
        by_cases hZu : t'.rowAt o u ≤ θ
        · rw [capBelowAt_of_le hZu]
          exact min_le_min_right c hle
        · rw [capBelowAt_of_not_le hZu]
          exact (min_le_left _ _).trans hle
      · obtain ⟨u, hu, hle⟩ := hRa s t ht hst hg
        have hZu : ¬ t'.rowAt o u ≤ θ := fun h ↦ hZs ((show t'.rowAt o s ≤ t'.rowAt o u
          from hle).trans h)
        refine ⟨u, hu, ?_⟩
        rw [capBelowAt_of_not_le hZs, capBelowAt_of_not_le hZu]
        have hsX : s ∈ t'.toCellScheme.below X :=
          (CellScheme.mem_below _).mpr ⟨hst.trans ht.1, hg.le.trans ht.2⟩
        have huX : u ∈ t'.toCellScheme.below X := (CellScheme.mem_below _).mpr (hu ▸ ht)
        have hoX : o ∈ t'.toCellScheme.below X := t'.toCellScheme.mem_below_gradedIndex o
        have hgu : t'.toCellScheme.grade u = t'.toCellScheme.grade s :=
          (congrArg Prod.snd hu).trans hg.symm
        have h1 := (hWl o hoX).le_of_le (d := ⟨s, hsX⟩) (d' := ⟨u, huX⟩)
          (by
            rw [← Scheme.rowAt_of_mem hsX, ← Scheme.rowAt_of_mem huX]
            exact hle) hgu.le
        change min (W s) (W o) ≤ min (W u) (W o) at h1
        rwa [min_eq_left (hmax s), min_eq_left (hmax u)] at h1
  rw [show ((univ : Finset (Fin m)), K) = t'.toCellScheme.gradedIndex o from hgi.symm]
  exact key

/-- A grade-`K` face capped at a label self-visible at `K` is a grade-`K` face. -/
theorem lawfulAt_min {E : StageType.{u} α m} {W : Fin E.card → Label.{u}} (hW : LawfulAt E K W)
    {c : Label.{u}} (hc : IsSelfVisible K c) : LawfulAt E K fun d ↦ min (W d) c :=
  ⟨hW.1.min_const_of_isSelfVisible hc, fun d hd ↦ by simp only [hW.2 d hd, bot_le, min_eq_left]⟩

end Cap

/-! ### The lowered face -/

variable {α : Ordinal.{u}}

/-- **The lowered face at a cap `c > ⊥`**, at a legal source-gap context of grade `K` on `k + 1`
points with the lost point last, at every grade (the full grade `K = k + 1` included), for a legal
donor with the same root face: for every cap `h ≤ c` self-visible at `K`, every context face `L`
and donor face `g` agreeing on the root capped at `h`, with the root cells not labelled `⊤` at most
`c` in `g`, there is a grade-`K` face with the root of `g`, agreeing with `L` capped at `h`, with
frontier at most `c`.  The capped lift `W₁` at `h` serves if its frontier is at most `c`; otherwise
the owner is above `c` in `W₁`, and with `c'` the next label self-visible at `K` above `c`, `W₁`
capped at `c'` has its largest label at the owner; its capping below the threshold at `c`
(`H2.lawfulAt_capBelowAt_of_max`) is a grade-`K` face `L₁` with frontier at most `c`, agreeing
with the root of `g` capped at `c'` (the root tops are read above the threshold, by the strict
source gaps, so not capped); the capped lift at `c'` from the root of `g` with ambient `L₁` keeps
the frontier of `L₁`.

No bound on the grade is assumed: the capped lift from the root into the grade-`K` faces
(`H2.hasCappedLifts_lawfulAt'`) holds for `K ≤ k + 1`, which holds at every context since the
owner is a cell of `t'`.  At the full grade `K = k + 1` the owner is the apex of `t'` (the cell of
full scope and full grade) and the construction runs unchanged; neither the arity `n` of the root
embedding nor `k` is bounded below (at `k = 0` the full grade `K = 1` is the only grade). -/
theorem exists_lowered_at_succ {k K n : ℕ} {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal)
    {g₀ : Fin n ↪ Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g₀.trans Fin.castSuccEmb) (Fin.last k) o r)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
    {tb : StageType.{u} α (k + 1)} (htbleg : tb.IsLegal)
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {h : Label.{u}} (hh : IsSelfVisible K h)
    {L : Fin t'.card → Label.{u}} {g : Fin tb.card → Label.{u}} (hL : LawfulAt t' K L)
    (hg : LawfulAt tb K g)
    (hagr : ∀ x, min (g (StageType.faceCell htbp x)) h = min (L (StageType.faceCell hp x)) h)
    {c : Label.{u}} (hc : IsSelfVisible K c) (hc0 : ⊥ < c) (hhc : h ≤ c)
    (hlow : ∀ x : Fin p.card, p.label x ≠ ⊤ → g (StageType.faceCell htbp x) ≤ c) :
    ∃ W : Fin t'.card → Label.{u}, LawfulAt t' K W ∧
      (∀ x, W (StageType.faceCell hp x) = g (StageType.faceCell htbp x)) ∧
      (∀ d, min (W d) h = min (L d) h) ∧ frontierAt o r K W ≤ c := by
  classical
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hKk : K ≤ k + 1 := hs.grade_owner ▸ t'.grade_le o
  have hCL : HasCappedLifts (StageType.faceCell htbp) (StageType.faceCell hp) K (LawfulAt tb K)
      (LawfulAt t' K) := hasCappedLifts_lawfulAt' hK0 hKk htbleg htbp hleg hp
  obtain ⟨W1, hW1, hW1r, hW1L⟩ := hCL hh hL hg hagr
  by_cases hF : frontierAt o r K W1 ≤ c
  · exact ⟨W1, hW1, hW1r, hW1L, hF⟩
  have hFc : c < frontierAt o r K W1 := not_le.mp hF
  have hct : c ≠ ⊤ := fun e ↦ by rw [e] at hFc; exact not_top_lt hFc
  obtain ⟨c', hc', hcc', hnext⟩ := exists_next_isSelfVisible hc hc0 hct
  have hW1o : c' ≤ W1 o := hnext _ (hFc.trans_le (min_le_left _ _))
  set W2 : Fin t'.card → Label.{u} := fun d ↦ min (W1 d) c' with hW2def
  have hW2 : LawfulAt t' K W2 := lawfulAt_min hW1 hc'
  have hW2o : W2 o = c' := min_eq_right hW1o
  have hmax (d : Fin t'.card) : W2 d ≤ W2 o := hW2o ▸ min_le_right _ _
  set L1 := capBelowAt t' K o r W2 c with hL1def
  have hL1 : LawfulAt t' K L1 := lawfulAt_capBelowAt_of_max hleg hs hW2 hmax hc hc0
  have hroot1 (x : Fin p.card) : min (g (StageType.faceCell htbp x)) c' =
      min (L1 (StageType.faceCell hp x)) c' := by
    by_cases hZ : t'.rowAt o (StageType.faceCell hp x) ≤ thresholdAt t' K o r
    · rw [hL1def, capBelowAt_of_le hZ]
      change _ = min (min (min (W1 _) c') c) c'
      rw [hW1r x]
      have hgx : g (StageType.faceCell htbp x) ≤ c := by
        by_cases hx : p.label x = ⊤
        · exact absurd hZ (not_le.mpr (hs.gap_retained _
            ((StageType.label_faceCell hp x).trans hx)
            (StageType.last_notMem_scope_faceCell hp x)))
        · exact hlow x hx
      rw [min_eq_left (hgx.trans hcc'.le), min_eq_left hgx, min_eq_left (hgx.trans hcc'.le)]
    · rw [hL1def, capBelowAt_of_not_le hZ]
      change _ = min (min (W1 _) c') c'
      rw [hW1r x, min_assoc, min_self]
  obtain ⟨W, hW, hWr, hWL1⟩ := hCL hc' hL1 hg hroot1
  have hhc' : h ≤ c' := hhc.trans hcc'.le
  have hL1h (d : Fin t'.card) : min (L1 d) h = min (W1 d) h := by
    by_cases hZ : t'.rowAt o d ≤ thresholdAt t' K o r
    · rw [hL1def, capBelowAt_of_le hZ]
      change min (min (min (W1 d) c') c) h = _
      rw [min_assoc, min_eq_right hhc, min_assoc, min_eq_right hhc']
    · rw [hL1def, capBelowAt_of_not_le hZ]
      change min (min (W1 d) c') h = _
      rw [min_assoc, min_eq_right hhc']
  have hFL1 : frontierAt o r K L1 ≤ c := by
    have hZr : t'.rowAt o r ≤ thresholdAt t' K o r := le_visibilityReplace (by omega) _
    refine (min_le_right _ _).trans ?_
    rw [hL1def, capBelowAt_of_le hZr, visibilityReplace_min le_rfl, hc.visibilityReplace_eq]
    exact min_le_right _ _
  have hFW : frontierAt o r K W = frontierAt o r K L1 :=
    Label.eq_of_min_eq_of_lt (frontierAt_cap (o := o) (r := r) hc' hWL1).symm
      (hFL1.trans_lt hcc')
  refine ⟨W, hW, hWr, fun d ↦ ?_, hFW ▸ hFL1⟩
  calc min (W d) h = min (min (W d) c') h := by rw [min_assoc, min_eq_right hhc']
    _ = min (min (L1 d) c') h := by rw [hWL1 d]
    _ = min (L1 d) h := by rw [min_assoc, min_eq_right hhc']
    _ = min (W1 d) h := hL1h d
    _ = min (L d) h := hW1L d

/-- **The lowered face at a cap `c > ⊥` below the full grade** (`K ≤ k`): the lowered face at every
grade (`H2.exists_lowered_at_succ`), whose construction does not use the bound. -/
theorem exists_lowered_at {k K n : ℕ} {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal)
    {g₀ : Fin n ↪ Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g₀.trans Fin.castSuccEmb) (Fin.last k) o r) (hKk : K ≤ k)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
    {tb : StageType.{u} α (k + 1)} (htbleg : tb.IsLegal)
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {h : Label.{u}} (hh : IsSelfVisible K h)
    {L : Fin t'.card → Label.{u}} {g : Fin tb.card → Label.{u}} (hL : LawfulAt t' K L)
    (hg : LawfulAt tb K g)
    (hagr : ∀ x, min (g (StageType.faceCell htbp x)) h = min (L (StageType.faceCell hp x)) h)
    {c : Label.{u}} (hc : IsSelfVisible K c) (hc0 : ⊥ < c) (hhc : h ≤ c)
    (hlow : ∀ x : Fin p.card, p.label x ≠ ⊤ → g (StageType.faceCell htbp x) ≤ c) :
    ∃ W : Fin t'.card → Label.{u}, LawfulAt t' K W ∧
      (∀ x, W (StageType.faceCell hp x) = g (StageType.faceCell htbp x)) ∧
      (∀ d, min (W d) h = min (L d) h) ∧ frontierAt o r K W ≤ c :=
  have _ := hKk
  exists_lowered_at_succ hleg hs hp htbleg htbp hh hL hg hagr hc hc0 hhc hlow

/-! ### Owner lowering below the designated tops -/

/-- A label self-visible at `K` above `⊥` is at least `K`. -/
theorem natCast_le_of_isSelfVisible {K : ℕ} {x : Label.{u}} (hx : IsSelfVisible K x)
    (hx0 : ⊥ < x) : ((K : ℕ) : Label.{u}) ≤ x := by
  induction x using recBotCoeTop with
  | bot => exact absurd hx0 (lt_irrefl _)
  | top => exact le_top
  | coe o =>
    have h1 : ((K : ℕ) : Ordinal.{u}) ≤ o := (isSelfVisible_coe.mp hx).trans (Ordinal.mod_le _ _)
    rw [← WithBot.coe_natCast, ← WithTop.coe_natCast]
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h1)

/-- **The designated tops concerned at the bottom are at least the grade** (a named condition on
the donor faces): for every donor face `g` whose designated cells below the top have replaced
maximum `⊥`, every designated top of `g` above `⊥` is at least `K`.  It holds at `K = 1`
(`H2.topsAtLeastGrade_one`) and whenever the designated tops have grade `K`
(`H2.topsAtLeastGrade_of_grade`); it fails only through a designated top of grade below `K` whose
value lies strictly between `⊥` and `K`. -/
def TopsAtLeastGrade {ιD : Type*} (K : ℕ) (D : (ιD → Label.{u}) → Prop) (Lo Tops : Finset ιD) :
    Prop :=
  ∀ {g : ιD → Label.{u}}, D g → visibilityReplace K K (Lo.sup g) = ⊥ → ∀ t ∈ Tops, ⊥ < g t →
    ((K : ℕ) : Label.{u}) ≤ g t

/-- **Owner lowering below the designated tops on the grade-`K` faces** at a legal source-gap
context of grade `K ≤ k` on `k + 1` points with the lost point last, for a legal donor with the
same root face and the designation of the clause (every cell not labelled `⊤` designated below the
top), under `H2.TopsAtLeastGrade`.  The cap is `c = max h (visibilityReplace K K (Lo.sup g))` when
it is above `⊥`, and `K` otherwise (`H2.exists_lowered_at`); it is at most every designated top
concerned, and every root cell not labelled `⊤` is at most it. -/
theorem ownerLoweringBelow_of_topsAtLeastGrade {k K n : ℕ} {t' : StageType.{u} α (k + 1)}
    (hleg : t'.IsLegal) {g₀ : Fin n ↪ Fin k} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K (g₀.trans Fin.castSuccEmb) (Fin.last k) o r) (hKk : K ≤ k)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p)
    {tb : StageType.{u} α (k + 1)} (htbleg : tb.IsLegal)
    (htbp : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)}
    (hLo : ∀ x, tb.label x ≠ ⊤ → x ∈ Lo)
    (hcond : TopsAtLeastGrade K (LawfulAt tb K)
      (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops) :
    OwnerLoweringBelow (StageType.faceCell hp) (StageType.faceCell htbp) o r K (LawfulAt t' K)
      (LawfulAt tb K) (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops := by
  classical
  intro h hh L g hL hg hagr
  set Lo1 := Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K with hLo1
  set m0 := max h (visibilityReplace K K (Lo1.sup g)) with hm0def
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hlowS (x : Fin p.card) (hx : p.label x ≠ ⊤) : g (StageType.faceCell htbp x) ≤ m0 := by
    refine le_trans ?_ ((le_visibilityReplace (by omega) _).trans (le_max_right _ _))
    by_cases hgr : tb.toCellScheme.grade (StageType.faceCell htbp x) ≤ K
    · exact Finset.le_sup (f := g) (mem_filter.mpr
        ⟨hLo _ (by rw [StageType.label_faceCell]; exact hx), hgr⟩)
    · rw [hg.2 _ hgr]
      exact bot_le
  by_cases hm0 : ⊥ < m0
  · have hc : IsSelfVisible K m0 :=
      hh.max (visibilityReplace_self_visibilityReplace le_rfl _)
    obtain ⟨W, hW, hWr, hWL, hWF⟩ := exists_lowered_at hleg hs hKk hp htbleg htbp hh hL hg hagr
      hc hm0 (le_max_left _ _) hlowS
    exact ⟨W, hW, hWr, hWL, fun t _ hht hlt ↦ hWF.trans (max_le hht hlt.le)⟩
  · have hm0b : m0 = ⊥ := le_bot_iff.mp (not_lt.mp hm0)
    have hvr : visibilityReplace K K (Lo1.sup g) = ⊥ :=
      le_bot_iff.mp (hm0b ▸ le_max_right _ _)
    have hcK : IsSelfVisible K ((K : ℕ) : Label.{u}) := (isSelfVisible_natCast K).mpr le_rfl
    have hc0 : (⊥ : Label.{u}) < ((K : ℕ) : Label.{u}) := by
      rw [← WithBot.coe_natCast]
      exact WithBot.bot_lt_coe _
    obtain ⟨W, hW, hWr, hWL, hWF⟩ := exists_lowered_at hleg hs hKk hp htbleg htbp hh hL hg hagr
      hcK hc0 ((hm0b ▸ le_max_left h _ : h ≤ ⊥).trans bot_le)
      (fun x hx ↦ (hlowS x hx).trans (hm0b ▸ bot_le))
    refine ⟨W, hW, hWr, hWL, fun t ht _ hlt ↦ hWF.trans (hcond hg hvr t ht ?_)⟩
    rw [hvr] at hlt
    exact hlt

/-- **At grade `1` the designated tops concerned are at least the grade**: a donor value above `⊥`
at a cell of grade `1` is self-visible at `1`. -/
theorem topsAtLeastGrade_one {m : ℕ} {tb : StageType.{u} α m} {Lo Tops : Finset (Fin tb.card)} :
    TopsAtLeastGrade 1 (LawfulAt tb 1) Lo Tops := by
  intro g hg _ t _ ht0
  have hg1 : tb.toCellScheme.grade t ≤ 1 := by
    by_contra hgt
    rw [hg.2 t hgt] at ht0
    exact lt_irrefl _ ht0
  have hgt1 : tb.toCellScheme.grade t = 1 :=
    le_antisymm hg1 (tb.isWellFormed.isWellFormed.grade_pos t)
  have := (Rows.isLawfulBelow_iff_forall.mp hg.1).1 t ⟨subset_univ _, hg1⟩
  rw [hgt1] at this
  exact natCast_le_of_isSelfVisible this ht0

/-- **Designated tops of grade `K` are at least the grade** when above `⊥`. -/
theorem topsAtLeastGrade_of_grade {m K : ℕ} {tb : StageType.{u} α m}
    {Lo Tops : Finset (Fin tb.card)} (hT : ∀ t ∈ Tops, tb.toCellScheme.grade t = K) :
    TopsAtLeastGrade K (LawfulAt tb K) Lo Tops := by
  intro g hg _ t ht ht0
  have := (Rows.isLawfulBelow_iff_forall.mp hg.1).1 t ⟨subset_univ _, (hT t ht).le⟩
  rw [hT t ht] at this
  exact natCast_le_of_isSelfVisible this ht0

/-- **The designated tops concerned at the bottom are at least the grade at every legal context of
arity `k + 1`** (a named condition, in the binders of `H2.OwnerLoweringBelowAt`). -/
def TopsAtLeastGradeAt (k : ℕ) : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K n : ℕ⦄ (t' : StageType.{u} α (k + 1)), t'.IsLegal →
    ∀ (g : Fin n ↪ Fin k) {o r : Fin t'.card},
    t'.IsSourceGapContextAt K (g.trans Fin.castSuccEmb) (Fin.last k) o r → K ≤ k →
    ∀ {p : StageType.{u} α k} (_ : restrictFace Fin.castSuccEmb t' = some p)
      {tb : StageType.{u} α (k + 1)}, tb.IsLegal →
      ∀ (_ : restrictFace Fin.castSuccEmb tb = some p) {Lo Tops : Finset (Fin tb.card)},
      (∀ x, tb.label x ≠ ⊤ → x ∈ Lo) →
      (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≤ K →
        x ∉ tb.toScheme.visibleCells Fin.castSuccEmb → ¬ RootDetAt tb K x → x ∈ Tops) →
      TopsAtLeastGrade K (LawfulAt tb K) (Lo.filter fun x ↦ tb.toCellScheme.grade x ≤ K) Tops

/-- **`H2.OwnerLoweringBelowAt k` from `H2.TopsAtLeastGradeAt k`**, at every arity (no condition on
the root of the donor faces: `H2.RootBelowTops` is not used). -/
theorem ownerLoweringBelowAt_of_topsAtLeastGradeAt {k : ℕ} (hcond : TopsAtLeastGradeAt.{u} k) :
    OwnerLoweringBelowAt.{u} k := by
  intro α K n t' hleg g o r hs hKk p hp tb htbleg htbp Lo Tops hLo hTops
  exact ownerLoweringBelow_of_topsAtLeastGrade hleg hs hKk hp htbleg htbp hLo
    (hcond t' hleg g hs hKk hp htbleg htbp hLo hTops)

/-- **`H2.OwnerLoweringBelowAt 1`**, with no condition (two points, `K = 1`). -/
theorem ownerLoweringBelowAt_one : OwnerLoweringBelowAt.{u} 1 :=
  ownerLoweringBelowAt_of_topsAtLeastGradeAt fun _ K _ t' _ _ _ _ hs hKk _ _ _ _ _ _ _ _ _ ↦ by
    obtain rfl : K = 1 :=
      le_antisymm hKk (hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos _)
    exact topsAtLeastGrade_one

end VaughtConjecture.H2

end

-- VaughtConjecture.Continuation.LowStepTie
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStep
-- import VaughtConjecture.Extension.CappedDecoder
-- import VaughtConjecture.Continuation.H2OwnerGeneral

/-!
# The tie case of the LOW step through a top cell of the donor

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the LOW step from the
private coatom at the tie); semantic contract, items 3, 4 and 8.

At the tie of donor raising no witness image of a capped lift raises a donor top: a witness fixing
the donor maximum fixes its replacement.  The donor is read instead through the row of a cell `Z`
labelled `⊤` of graded index `(univ, K)`, the **template** `V = row_Z`: it reads every top above
the replacements of its readings of the proper cells (`StageType.visibilityReplace_rowAt_lt_of_top`,
the donor-side source gap), so a threshold `θ_b`, the largest such replacement, separates the tops
from the proper cells in `V`.

**The raise map** (`Label.raiseMap`, `Label.isWitness_raiseMap`, in
`VaughtConjecture.Continuation.LowGapRaise`): for a map `θ` fixing `⊥`, monotone, commuting with
visibility replacement and keeping its bottom, a threshold `θ_b` and a cap `c`, both self-visible
at `K`, the map equal to `θ` at and below `θ_b`, to `max (θ v) c` above, and `⊥` where `θ` is `⊥`,
is a witness bounded by `K`.

**The raise through the template** (`StageType.exists_raised_of_dominated`, compiled in this
repository).  Let `W₁` be a section of the donor lawful at `K` (bottom above `K`) dominated at `Z`:
every cell of grade at most `K` is read by `W₁` at most at `Z`.  With `θ` the
capped decoder of `W₁` at `Z` (`Scheme.exists_cappedDecoder`, from the locality of `W₁` at `Z`:
`θ (row_Z d) = min (W₁ d) (W₁ Z)`, exact by domination), the section `ρ ∘ V`, spliced with `⊥`
above `K`, is lawful at `K` (transport with `W₁` as lawful companion of the same bottom pattern,
`CellScheme.Rows.IsLawfulBelow.map_of_bot_iff`), equals `W₁` at every proper cell and every cell
`W₁` reads as `⊥`, and reads every other top `d` as `max (W₁ d) c`.

**The tie case from donor domination** (`StageType.lowStepTie_of_donorDomination`, compiled in this
repository).  If every capped lift of the donor from the root, literal on the root and agreeing
with the ambient donor face capped at the cap, can be chosen dominated at a top cell of graded index
`(univ, K)` (`StageType.DonorDomination`), the tie case `StageType.LowStepTie` holds: the raise
through the template keeps the root (proper root cells are kept, root tops are at least the
frontier already), keeps the capped agreement (the raised tops are at least the cap), and puts every
donor top off the root, at the tie or determined by the root included, at least at the frontier.
**The tie case through a top cell** (`StageType.lowStepTie_of_top`,
`StageType.lowStepTie_of_top_grade`, compiled in this repository).  Domination is not needed, nor
the top cell: the donor face at every LOW family (`StageType.IsLowFamily.exists_raised_of_gap`, in
`VaughtConjecture.Continuation.LowGapRaise`) raises the ambient donor face `R` at the frontier `c`
below the gap at the cap, through a top cell of the largest grade of a donor top
(`StageType.exists_raised_at_top`), agrees with `R` capped at the cap, and restores the root by
the capped lift at `c` from the root of the private face; it reads every top off the root at least
at `c`.  The tie case for every LOW family, donors whose tops all have grades below `K` included,
is `StageType.IsLowFamily.lowStepTie`, in `VaughtConjecture.Continuation.LowStepLow`.

**The unserved case at every grade** (`StageType.lowStepUnserved`, the full grade included, and
below the full grade `StageType.lowStepUnserved_of_le`, compiled in this repository): owner
lowering at the cap (`H2.exists_lowered_at_succ`: the face capped at the next label
self-visible at `K` above the cap carries its largest label at the owner, is capped below the
threshold, and the root is restored by a capped lift), with the context as its own donor.  With it
the capped lift into the LOW layer needs only the tie case
(`ProfileTower.Lvl.Good.cappedLift_lowS_of_tie`), and none of the named cases when the donor has a
top of grade `K` (`ProfileTower.Lvl.Good.cappedLift_lowS_of_top`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

/-! ### The raise through the template -/

namespace VaughtConjecture.StageType

open Finset Label H2

variable {α : Ordinal.{u}} {n K : ℕ}

/-- **The raise through the template.**  In a legal stage type `tb` on `n` points, let `Z` be a
cell labelled `⊤` of graded index `(univ, K)`, `0 < K ≤ n`, `W₁` lawful at `K` and dominated at
`Z` (`W₁ d ≤ W₁ Z` at every cell of grade at most `K`), and `c` self-visible at `K`.
Some `W` lawful at `K` equals `W₁` at every proper cell and every cell `W₁` reads as `⊥`, and
reads every other top `d` of grade at most `K` as `max (W₁ d) c`: the raise map of the capped
decoder of `W₁` at `Z` above the largest replaced reading of a proper cell, applied to the row of
`Z`. -/
theorem exists_raised_of_dominated {tb : StageType.{u} α n} (htb : tb.IsLegal) (hK0 : 0 < K)
    (hKn : K ≤ n) {Z : Fin tb.card} (hZ : tb.label Z = ⊤)
    (hZi : tb.toCellScheme.gradedIndex Z = (univ, K)) {W₁ : Fin tb.card → Label.{u}}
    (hW₁ : LawfulAt tb K W₁) (hdom : ∀ d, tb.toCellScheme.grade d ≤ K → W₁ d ≤ W₁ Z)
    {c : Label.{u}} (hc : IsSelfVisible K c) :
    ∃ W : Fin tb.card → Label.{u}, LawfulAt tb K W ∧
      (∀ d, tb.toCellScheme.grade d ≤ K → tb.label d ≠ ⊤ → W d = W₁ d) ∧
      (∀ d, tb.toCellScheme.grade d ≤ K → W₁ d = ⊥ → W d = ⊥) ∧
      ∀ d, tb.toCellScheme.grade d ≤ K → tb.label d = ⊤ → W₁ d ≠ ⊥ → W d = max (W₁ d) c := by
  classical
  obtain ⟨W', hW', hW'W⟩ := exists_ext_bot_at htb hK0 hKn hW₁
  have hgZ : tb.toCellScheme.grade Z = K := congrArg Prod.snd hZi
  obtain ⟨θ, hθm, hθ0, -, hθc, hθb0, hθrow⟩ :=
    Scheme.exists_cappedDecoder (S := tb.toScheme) hW' hgZ
  have hbelow (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      d ∈ tb.toCellScheme.below (tb.toCellScheme.gradedIndex Z) := by
    rw [hZi]; exact ⟨subset_univ _, hd⟩
  have hθV (d : Fin tb.card) (hd : tb.toCellScheme.grade d ≤ K) :
      θ (tb.rowAt Z d) = W₁ d := by
    rw [hθrow d (hbelow d hd), hW'W d hd, hW'W Z hgZ.le]
    exact min_eq_left (hdom d hd)
  -- the threshold separating the tops from the proper cells in the template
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
        rw [raiseMap_eq_bot_iff, hθV d.1 d.2.2]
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
    exact raiseMap_of_bot (by rw [hθV d hd]; exact h0)
  · rw [hWle d hd]
    have hθ0' : θ (tb.rowAt Z d) ≠ ⊥ := by rw [hθV d hd]; exact h0
    have hV0 : tb.rowAt Z d ≠ ⊥ := fun h ↦ hθ0' (by rw [h, hθ0])
    rw [raiseMap_of_lt hθ0' (htop d hd hdt hV0), hθV d hd]

end VaughtConjecture.StageType

/-! ### The tie case from donor domination -/

namespace VaughtConjecture.StageType

open Finset Label H2 FieldAdmission

variable {α : Ordinal.{u}} {k : ℕ}

variable (K : ℕ) (t' tb : StageType.{u} α (k + 1)) {p : StageType.{u} α k}
  (hp : restrictFace Fin.castSuccEmb t' = some p) (hpb : restrictFace Fin.castSuccEmb tb = some p)
  in
/-- **Donor domination** (open; the tie case is proved without it,
`StageType.IsLowFamily.lowStepTie`): for a private face `f` and a donor face `R` lawful at `K`
agreeing on the root capped at a cap `h` self-visible at `K`, some donor face lawful at `K`, literal
on the root and agreeing with `R` capped at `h`, is dominated at a cell of the donor labelled `⊤` of
graded index `(univ, K)`.  The donor-side counterpart of the domination by the owner. -/
def DonorDomination : Prop :=
  ∀ {h : Label.{u}}, IsSelfVisible K h → ∀ {R : Fin tb.card → Label.{u}}
    {f : Fin t'.card → Label.{u}}, LawfulAt tb K R → LawfulAt t' K f →
    (∀ x, min (f (faceCell hp x)) h = min (R (faceCell hpb x)) h) →
    ∃ (W₁ : Fin tb.card → Label.{u}) (Z : Fin tb.card), LawfulAt tb K W₁ ∧
      (∀ x, W₁ (faceCell hpb x) = f (faceCell hp x)) ∧ (∀ d, min (W₁ d) h = min (R d) h) ∧
      tb.label Z = ⊤ ∧ tb.toCellScheme.gradedIndex Z = (univ, K) ∧
      ∀ d, tb.toCellScheme.grade d ≤ K → W₁ d ≤ W₁ Z

variable {K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The tie case from donor domination.**  At a LOW family, donor domination gives the tie case
of the donor face, indeed the conclusion of `StageType.LowStepTie` without its tie premise: the
raise through the template (`StageType.exists_raised_of_dominated`) at the frontier `c` keeps the
proper cells, keeps the root tops (at least `c` by the strict source gaps,
`H2.frontier_le_lawfulAt`), keeps the capped agreement (the raised tops were at least the cap), and
reads every donor top off the root, at the tie or determined by the root included, at least at
`c`. -/
theorem lowStepTie_of_donorDomination (hF : IsLowFamily K t' tb p o r)
    (hD : DonorDomination K t' tb hF.face_private hF.face_donor) :
    LowStepTie K t' tb hF.face_private hF.face_donor o r := by
  classical
  intro h c hh hb hhc R f hR hf hag hc htop _ _
  obtain ⟨W₁, Z, hW₁, hW₁r, hW₁R, hZ, hZi, hdom⟩ := hD hh hR hf hag
  have hs := hF.isSourceGapContextAt
  have hK0 : 0 < K := hs.grade_owner ▸ t'.isWellFormed.isWellFormed.grade_pos o
  have hKk : K ≤ k + 1 := hs.grade_owner ▸ t'.grade_le o
  have hfo := frontier_le_lawfulAt hF.isLegal_private hs hf
  have hcv : IsSelfVisible K c := by
    rw [hc]
    rcases min_choice (f o) (visibilityReplace K K (f r)) with h1 | h1 <;> rw [h1]
    · exact hfo.1
    · exact visibilityReplace_self_visibilityReplace le_rfl _
  obtain ⟨W, hW, hWp, hW0, hWt⟩ :=
    exists_raised_of_dominated hF.isLegal_donor hK0 hKk hZ hZi hW₁ hdom hcv
  have hcb : ⊥ < c := hb.trans hhc
  -- the root tops of `W₁` are at least `c`
  have hroot_top (x : Fin p.card) (hx : tb.label (faceCell hF.face_donor x) = ⊤) :
      c ≤ W₁ (faceCell hF.face_donor x) := by
    rw [hW₁r, hc]
    refine hfo.2 _ ?_ (last_notMem_scope_faceCell hF.face_private x)
    rw [label_faceCell, ← label_faceCell hF.face_donor x]
    exact hx
  -- the tops of `W₁` of grade at most `K` are at least `h`
  have hWh (d : Fin tb.card) (hdK : tb.toCellScheme.grade d ≤ K) (hd : tb.label d = ⊤) :
      h ≤ W₁ d := by
    by_cases hv : d ∈ tb.toScheme.visibleCells Fin.castSuccEmb
    · obtain ⟨x, rfl⟩ := exists_faceCell_eq hF.face_donor hv
      exact hhc.le.trans (hroot_top x hd)
    · have h1 := hW₁R d
      rw [min_eq_right (htop d hd hdK hv)] at h1
      exact min_eq_right_iff.mp h1
  refine ⟨W, hW, fun x ↦ ?_, fun d ↦ ?_, fun d hd hdK hv ↦ ?_⟩
  · -- the root is literal
    set d := faceCell hF.face_donor x
    by_cases hdK : tb.toCellScheme.grade d ≤ K
    · by_cases hdt : tb.label d = ⊤
      · have hne : W₁ d ≠ ⊥ := ne_bot_of_gt (hcb.trans_le (hroot_top x hdt))
        rw [hWt d hdK hdt hne, max_eq_left (hroot_top x hdt), hW₁r]
      · rw [hWp d hdK hdt, hW₁r]
    · rw [hW.2 d hdK, ← hW₁r, hW₁.2 d hdK]
  · -- the capped agreement
    by_cases hdK : tb.toCellScheme.grade d ≤ K
    · by_cases hdt : tb.label d = ⊤
      · have hhd := hWh d hdK hdt
        have hne : W₁ d ≠ ⊥ := ne_bot_of_gt (hb.trans_le hhd)
        rw [hWt d hdK hdt hne, ← hW₁R d, min_eq_right hhd,
          min_eq_right (hhc.le.trans (le_max_right _ _))]
      · rw [hWp d hdK hdt]; exact hW₁R d
    · rw [hW.2 d hdK, hR.2 d hdK]
  · -- the donor tops off the root are at least `c`
    have hne : W₁ d ≠ ⊥ := ne_bot_of_gt (hb.trans_le (hWh d hdK hd))
    rw [hWt d hdK hd hne]
    exact le_max_right _ _

end VaughtConjecture.StageType

/-! ### The unserved case at every grade -/

namespace VaughtConjecture.StageType

open Finset Label H2 FieldAdmission

variable {α : Ordinal.{u}} {k K : ℕ}

/-- **The unserved case holds at every grade**: at a legal source-gap context `t'` of grade `K` on
`k + 1` points with the lost point last, with face `p` along the first points, the unserved case of
the private frontier (`StageType.LowStepUnserved`) holds, the full grade `K = k + 1` included: the
lowered face at the cap (`H2.exists_lowered_at_succ`, with the context as its own donor), where the
face is first capped at the next label self-visible at `K` above the cap so that the owner carries
its largest label, then capped below the threshold, and the root restored by a capped lift. -/
theorem lowStepUnserved {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal)
    {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K Fin.castSuccEmb (Fin.last k) o r)
    {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p) :
    LowStepUnserved K t' (Fin.last k) o r := by
  intro u hu c hc hc0 hroot _ _ _
  have hs' : t'.IsSourceGapContextAt K ((Function.Embedding.refl (Fin k)).trans Fin.castSuccEmb)
      (Fin.last k) o r := by
    convert hs
    exact Function.Embedding.ext fun _ ↦ rfl
  set L : Fin t'.card → Label.{u} := t'.toCellScheme.splice K (fun _ ↦ ⊥) u with hL_def
  have hLle (d : Fin t'.card) (hd : t'.toCellScheme.grade d ≤ K) : L d = u d :=
    CellScheme.splice_of_le hd
  have hL : LawfulAt t' K L :=
    ⟨(CellScheme.Rows.isLawfulBelow_congr (R := t'.rows) (X := ((univ : Finset (Fin (k + 1))), K))
      (w := u) (w' := L) fun d hd ↦
        (hLle d (show t'.toCellScheme.grade d ≤ K from hd.2)).symm).mp hu,
      fun d hd ↦ CellScheme.splice_of_lt (not_le.mp hd)⟩
  have hlow : ∀ x : Fin p.card, p.label x ≠ ⊤ → L (faceCell hp x) ≤ c := fun x hx ↦ by
    by_cases hd : t'.toCellScheme.grade (faceCell hp x) ≤ K
    · rw [hLle _ hd]
      exact hroot _ hd (last_notMem_scope_faceCell hp x) (by rwa [label_faceCell])
    · rw [hL_def, CellScheme.splice_of_lt (not_le.mp hd)]; exact bot_le
  obtain ⟨W, hW, hWr, hWL, hWf⟩ := exists_lowered_at_succ hleg hs' hp hleg hp hc hL hL
    (fun _ ↦ rfl) hc hc0 le_rfl hlow
  refine ⟨W, hW.1, fun d hd ↦ by rw [hWL d, hLle d hd], fun d hd hl ↦ ?_, hWf⟩
  obtain ⟨x, rfl⟩ := exists_faceCell_eq_of_last_notMem hp hl
  rw [hWr x, hLle _ hd]

/-- **The unserved case holds below the full grade** (`K ≤ k`): `StageType.lowStepUnserved`. -/
theorem lowStepUnserved_of_le {t' : StageType.{u} α (k + 1)} (hleg : t'.IsLegal)
    {o r : Fin t'.card} (hs : t'.IsSourceGapContextAt K Fin.castSuccEmb (Fin.last k) o r)
    (hKk : K ≤ k) {p : StageType.{u} α k} (hp : restrictFace Fin.castSuccEmb t' = some p) :
    LowStepUnserved K t' (Fin.last k) o r :=
  have _ := hKk
  lowStepUnserved hleg hs hp

end VaughtConjecture.StageType

/-! ### The capped lift from the tie case alone -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
  {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {g : ℕ} {L : Lvl I g}

local notation "𝒞" => lowCat I (g + 1) N T o r

/-- **The capped lift from either coatom into the LOW layer over a good level, from the tie case
alone**: below the full grade the unserved case holds (`StageType.lowStepUnserved_of_le`), so
`ProfileTower.Lvl.Good.cappedLift_lowS_of_unserved_tie` needs only `StageType.LowStepTie`. -/
theorem Lvl.Good.cappedLift_lowS_of_tie (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1)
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
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_lowS_of_unserved_tie hgm hs htb
    (StageType.lowStepUnserved_of_le I.isLegal_left hs hgm I.restrictFace_face_left) hTie ho hr
    hNQ hTQ hNroot hTR hTtop hLoN hx

end VaughtConjecture.ProfileTower

/-! ### The tie case through a top cell -/

namespace VaughtConjecture.StageType

open Finset

variable {α : Ordinal.{u}} {K k : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k}
  {o r : Fin t'.card}

/-- **The tie case holds when the donor has a top cell of graded index `(univ, K)`** (for
instance a top of grade `K`, by availability): `StageType.IsLowFamily.exists_raised_of_gap`, which
uses neither the tie premise nor the top cell. -/
theorem lowStepTie_of_top (hF : IsLowFamily K t' tb p o r) {Z : Fin tb.card}
    (hZ : tb.label Z = ⊤) (hZi : tb.toCellScheme.gradedIndex Z = (univ, K)) :
    LowStepTie K t' tb hF.face_private hF.face_donor o r :=
  have _ := hZ
  have _ := hZi
  fun _ hb hhc _ _ hR hf hag hc htop hlow _ ↦
    hF.exists_raised_of_gap hb hhc hR hf hag hlow hc htop

end VaughtConjecture.StageType

/-! ### The tie case through a top of the grade -/

namespace VaughtConjecture.StageType

variable {α : Ordinal.{u}} {k K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k}
  {o r : Fin t'.card}

/-- **The tie case when the donor has a top of grade `K`** (`StageType.lowStepTie_of_top` with the
top cell of `StageType.exists_top_cell_univ`): for instance when the donor has top grade `K`. -/
theorem lowStepTie_of_top_grade (hF : IsLowFamily K t' tb p o r) {x : Fin tb.card}
    (hx : tb.label x = ⊤) (hxK : tb.toCellScheme.grade x = K) :
    LowStepTie K t' tb hF.face_private hF.face_donor o r := by
  obtain ⟨Z, hZ, hZi⟩ := exists_top_cell_univ hF.isLegal_donor hx
  exact lowStepTie_of_top hF hZ (hxK ▸ hZi)

end VaughtConjecture.StageType

/-! ### The capped lift when the donor has a top of the grade -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
  {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {g : ℕ} {L : Lvl I g}

local notation "𝒞" => lowCat I (g + 1) N T o r

/-- **The capped lift from either coatom into the LOW layer over a good level, when the donor has
a top of grade `g + 1`**: the tie case holds (`StageType.lowStepTie_of_top_grade`), so the capped
lift needs only the LOW designations. -/
theorem Lvl.Good.cappedLift_lowS_of_top (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = g + 1)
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
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_lowS_of_tie hgm hs htb
    (StageType.lowStepTie_of_top_grade (hF := ⟨I.isLegal_left, I.isLegal_right,
      I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩) hz hzK) ho hr
    hNQ hTQ hNroot hTR hTtop hLoN hx

end VaughtConjecture.ProfileTower

/-! ### The LOW designations of a seed -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} (I : Seed.{u} α m)

open Classical in
/-- The **proper donor fields** of a seed at the grade `K`: the copies of the cells of the donor
(the right face) of grade at most `K` not labelled `⊤`. -/
noncomputable def lowN (K : ℕ) : Finset (Fin I.amalgam.card ⊕ Unit) :=
  (univ.filter fun t ↦ I.right.label t ≠ ⊤ ∧ I.right.toCellScheme.grade t ≤ K).image
    fun t ↦ Sum.inl (StageType.faceCell I.restrictFace_right t)

/-- The **donor tops** of a seed: the copies of the cells of the donor labelled `⊤`. -/
def lowT : Set (Fin I.amalgam.card ⊕ Unit) :=
  {f | ∃ t, I.right.label t = ⊤ ∧ f = Sum.inl (StageType.faceCell I.restrictFace_right t)}

variable {I}

/-- A copy of a donor cell of grade at most `K` lies below the donor coatom at `K`. -/
theorem faceCell_right_mem_below {K : ℕ} {t : Fin I.right.card}
    (ht : I.right.toCellScheme.grade t ≤ K) :
    StageType.faceCell I.restrictFace_right t ∈ I.amalgam.toCellScheme.below (coatD, K) := by
  rw [CellScheme.mem_below, CellScheme.gradedIndex, StageType.scope_faceCell,
    StageType.grade_faceCell]
  exact ⟨(map_subset_map.mpr (subset_univ _)).trans Coatom.univ_map_right.le, ht⟩

/-- **The capped lift from either coatom into the LOW layer over a good level, for the LOW
designations of the seed**, when the private context is a source-gap context of grade `g + 1`
with the lost point last and the donor has top grade `g + 1`, attained: the designation hypotheses
of `ProfileTower.Lvl.Good.cappedLift_lowS_of_top` hold for `lowN`, `lowT` and the copies of the
owner and the lost top. -/
theorem Lvl.Good.cappedLift_lowS_seed {g : ℕ} {L : Lvl I g} (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = g + 1) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS (lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).rows.CappedLift
      (X := (univ.erase x, g + 1)) (Y := ((univ : Finset (Fin (m + 2))), g + 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  refine hL.cappedLift_lowS_of_top hgm hs htb hz hzK rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ hx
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

end VaughtConjecture.ProfileTower

/-! ### The tie case for donors with all tops below the grade -/

namespace VaughtConjecture.StageType

open Finset Label

variable {α : Ordinal.{u}} {k : ℕ}

variable (K : ℕ) (t' tb : StageType.{u} α (k + 1)) {p : StageType.{u} α k}
  (hp : restrictFace Fin.castSuccEmb t' = some p) (hpb : restrictFace Fin.castSuccEmb tb = some p)
  (o r : Fin t'.card) in
/-- **The tie case for a donor without a top of grade `K`** (proved at every LOW family,
`StageType.IsLowFamily.lowStepTieLow`, in `VaughtConjecture.Continuation.LowStepLow`): when no top
of the donor has
grade `K`, the tie case `StageType.LowStepTie`.  There is then no cell labelled `⊤` of graded index
`(univ, K)` in the donor to read through; the reading grade is the grade `K` of the owner of the
context, which the controllers must read, so it cannot be lowered to the top grade of the donor. -/
def LowStepTieLow : Prop :=
  (∀ x, tb.label x = ⊤ → tb.toCellScheme.grade x ≠ K) → LowStepTie K t' tb hp hpb o r

variable {K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k} {o r : Fin t'.card}

/-- **The tie case from the case of a donor without a top of grade `K`**: with a top of grade `K`
it is `StageType.lowStepTie_of_top_grade`. -/
theorem lowStepTie_of_low (hF : IsLowFamily K t' tb p o r)
    (hlow : LowStepTieLow K t' tb hF.face_private hF.face_donor o r) :
    LowStepTie K t' tb hF.face_private hF.face_donor o r := by
  by_cases h : ∃ x, tb.label x = ⊤ ∧ tb.toCellScheme.grade x = K
  · obtain ⟨x, hx, hxK⟩ := h
    exact lowStepTie_of_top_grade hF hx hxK
  · exact hlow fun x hx hxK ↦ h ⟨x, hx, hxK⟩

end VaughtConjecture.StageType

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The capped lift from either coatom into the LOW layer for the seed's designations, from the
case of a donor without a top of the grade** (`StageType.LowStepTieLow`); with a top of grade
`g + 1` no case is left (`ProfileTower.Lvl.Good.cappedLift_lowS_seed`). -/
theorem Lvl.Good.cappedLift_lowS_seed_of_low {g : ℕ} {L : Lvl I g} (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1)
    (hlow : StageType.LowStepTieLow (g + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r') {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS (lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).rows.CappedLift
      (X := (univ.erase x, g + 1)) (Y := ((univ : Finset (Fin (m + 2))), g + 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  refine hL.cappedLift_lowS_of_tie hgm hs htb
    (StageType.lowStepTie_of_low (hF := ⟨I.isLegal_left, I.isLegal_right,
      I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩) hlow) rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ hx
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

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowDisplayLayer
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayTower
-- import VaughtConjecture.Continuation.LowLayer
-- import VaughtConjecture.Continuation.LowStepTie

/-!
# The LOW layer of the completed display

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the LOW layer of the
display); semantic contract, items 3, 4 and 8.

Let `I` be a seed, `L` a good level at the grade `g`, `C` the LOW catalogue at `K = g + 1` for the
designations of the seed (`ProfileTower.lowN`, `ProfileTower.lowT`, the copies of the owner `o`
and the lost top `r` of the private context), and `D` a stage type on `m + 2` points with the
private context and the donor as faces, in which the LOW layer over `L` is a grade prefix at `K`
along a cell map `ψ` (`Scheme.IsGradePrefix`), the cells of the two faces being the images of the
old cells.  The completed display (`CompletionBelowFullGrade.display` over
`ProfileTower.lowCompletion`) is such a `D` (`ProfileTower.isGradePrefix_lowDisplay`,
`ProfileTower.faceCell_lowDisplay`).

**The controllers of `D`** are the images of the controllers of the LOW layer
(`ProfileTower.exists_ctrl_eq`): every cell of `D` of grade at most `K` is an image, and the
images of graded index `(univ, K)` are the new cells.

**The entries** (`ProfileTower.lowFields`, `ProfileTower.lowEntry`).  The fields of `D` are its
cells and the cutoff.  The entry of the profile `P` reads, at the image of a cell `e` of `L`, the
section `σ (camal P) e` of `L`; at the other cells `⊥`; at the cutoff the cutoff of `P`.  At the
old cells the section is literal, so the entry reads `P` there
(`ProfileTower.lowFields_old`).  The entry of a controller is the entry of its profile.

**The LOW layer** (`ProfileTower.isLowLayer_of_isGradePrefix_all` for any catalogue of states in
the code grid LOW over the proper donor fields of every grade, and
`ProfileTower.isLowLayer_of_isGradePrefix` for the LOW catalogue, compiled in this repository):

* `rowAt_old`: a controller reads a cell of grade at most `K` that is not a controller at its
  entry, since that cell is the image of a cell of `L`, read by the row of the profile through the
  section of `L` (rows are read through the grade prefix, `Scheme.IsGradePrefix.rowAt_eq`);
* `rowAt_controller`: the agreement height in the grid at `K` of two entries, over all fields of
  `D`, is that of the two profiles over the profile fields
  (`ProfileTower.agreementHeight_lowFields`): the old cells carry the profiles literally
  (`ProfileTower.Lvl.Good.literal`), and the sections of profiles agreeing capped at a grid
  member agree capped there (`ProfileTower.Lvl.Good.capAgree`; grid members are self-visible and
  short);
* `isLowAt`: the donor maximum of the entry over all proper donor cells bounds the donor maximum
  of the profile over the proper donor cells of grade at most `K`, and the donor tops, the owner,
  the lost top and the cutoff are read literally (`ProfileTower.isLowAt_lowFields`);
* the separator: two controllers whose profiles are a profile `P` of the catalogue and its partner
  over all proper donor cells (`ProfileTower.lowNAll`), with the cutoff cut in the grid and below
  the cutoff (`ProfileTower.cutoffCut_lowFields`).

**The LOW layer as a level** (`ProfileTower.Lvl.Good.lowNext`): over a good level, the LOW
layer is a good level (`ProfileTower.Lvl.Good.catNext` with the capped lift
`ProfileTower.Lvl.Good.cappedLift_lowS_seed`).

The labels of `D` do not enter `IsLowLayer`; the separator labels asked by
`StageType.HasLowLayers` are a statement about the labelling of `D` (see
`VaughtConjecture.Continuation.LowDisplayReading`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m g : ℕ} {I : Seed.{u} α m} {L : Lvl I g}

variable (I) in
open Classical in
/-- The **proper donor fields of all grades** of a seed: the copies of the donor cells not
labelled `⊤`. -/
noncomputable def lowNAll : Finset (Fin I.amalgam.card ⊕ Unit) :=
  (univ.filter fun t ↦ I.right.label t ≠ ⊤).image
    fun t ↦ Sum.inl (StageType.faceCell I.restrictFace_right t)

/-- The proper donor fields of grade at most `K` are proper donor fields. -/
theorem lowN_subset_lowNAll (K : ℕ) : lowN I K ⊆ lowNAll I := by
  classical
  intro f hf
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.1⟩, rfl⟩

/-- The cutoff is not a proper donor field. -/
theorem inr_notMem_lowNAll : Sum.inr () ∉ lowNAll I := fun hf ↦ by
  obtain ⟨t, -, ht⟩ := mem_image.mp hf
  cases ht

section Fields

variable {D : StageType.{u} α (m + 2)} {C : Finset (CProf I)}
  (ψ : Fin (L.catS C).card → Fin D.card)

open Classical in
/-- The **entry of a profile** over the fields of `D`: the section of `L` at the images of the
cells of `L`, `⊥` at the other cells, and the cutoff of the profile at the cutoff. -/
noncomputable def lowFields (P : CProf I) : LowField D → Label.{u} :=
  Sum.elim (Function.extend (ψ ∘ Fin.castAdd C.card) (L.σ (camal P)) fun _ ↦ ⊥)
    fun _ ↦ P (Sum.inr ())

open Classical in
/-- The **profile of a cell of `D`**: the profile of the controller of the LOW layer it is the
image of, `⊥` at the other cells. -/
noncomputable def ctrlProf (w : Fin D.card) : CProf I :=
  Function.extend (ψ ∘ Fin.natAdd L.S.card) (fun i ↦ (C.equivFin.symm i).1) (fun _ _ ↦ ⊥) w

/-- The **entry of a cell of `D`**: the entry of its profile. -/
noncomputable def lowEntry (w : Fin D.card) : LowField D → Label.{u} :=
  lowFields ψ (ctrlProf ψ w)

variable {ψ}

theorem lowFields_castAdd (hψ : Function.Injective ψ) (P : CProf I) (e : Fin L.S.card) :
    lowFields ψ P (Sum.inl (ψ (Fin.castAdd C.card e))) = L.σ (camal P) e :=
  (hψ.comp (Fin.castAdd_injective _ _)).extend_apply (L.σ (camal P)) (fun _ ↦ ⊥) e

theorem lowFields_of_notMem (P : CProf I) {c : Fin D.card}
    (hc : ¬ ∃ e, ψ (Fin.castAdd C.card e) = c) : lowFields ψ P (Sum.inl c) = ⊥ :=
  Function.extend_apply' (L.σ (camal P)) (fun _ ↦ ⊥) c hc

@[simp] theorem lowFields_inr (P : CProf I) (z : Unit) :
    lowFields ψ P (Sum.inr z) = P (Sum.inr ()) :=
  rfl

/-- **The entry reads the profile literally at the old cells.** -/
theorem lowFields_old (hL : L.Good) (hψ : Function.Injective ψ) (P : CProf I)
    (d : Fin I.amalgam.card) :
    lowFields ψ P (Sum.inl (ψ (Fin.castAdd C.card (L.embed d)))) = P (Sum.inl d) := by
  rw [lowFields_castAdd hψ, hL.literal]

theorem ctrlProf_natAdd (hψ : Function.Injective ψ) (i : Fin C.card) :
    ctrlProf ψ (ψ (Fin.natAdd L.S.card i)) = (C.equivFin.symm i).1 :=
  (hψ.comp (Fin.natAdd_injective _ _)).extend_apply _ _ i

theorem lowEntry_natAdd (hψ : Function.Injective ψ) (i : Fin C.card) :
    lowEntry ψ (ψ (Fin.natAdd L.S.card i)) = lowFields ψ (C.equivFin.symm i).1 := by
  rw [lowEntry, ctrlProf_natAdd hψ]

/-- **The agreement height of two entries** in the grid at `g + 1`, over all fields of `D`, is the
agreement height of the two profiles, for profiles with values in the code grid. -/
theorem agreementHeight_lowFields (hL : L.Good) (hψ : Function.Injective ψ) {P P' : CProf I}
    (hPB : ∀ f, P f ∈ codeGrid (g + 1) (bound I)) :
    agreementHeight (grid (g + 1) (bound I)) (lowFields ψ P) (lowFields ψ P') =
      agreementHeight (grid (g + 1) (bound I)) P P' := by
  classical
  have hG : (⊥ : Label.{u}) ∈ grid (g + 1) (bound I) := bot_mem_grid _ _
  refine le_antisymm (le_agreementHeight (agreementHeight_spec hG _ _).1 fun f ↦ ?_)
    (le_agreementHeight (agreementHeight_spec hG _ _).1 fun f ↦ ?_)
  · have hs := (agreementHeight_spec hG (lowFields ψ P) (lowFields ψ P')).2
    rcases f with d | z
    · have := hs (Sum.inl (ψ (Fin.castAdd C.card (L.embed d))))
      rwa [lowFields_old hL hψ, lowFields_old hL hψ] at this
    · exact hs (Sum.inr z)
  · set h := agreementHeight (grid (g + 1) (bound I)) P P'
    have hs := (agreementHeight_spec hG P P').2
    have hmem := (agreementHeight_spec hG P P').1
    rcases f with c | z
    · by_cases hc : ∃ e, ψ (Fin.castAdd C.card e) = c
      · obtain ⟨e, rfl⟩ := hc
        rw [lowFields_castAdd hψ, lowFields_castAdd hψ]
        exact hL.capAgree (camal P) (camal P') (fun d ↦ hPB _) h (isSelfVisible_of_mem_grid hmem)
          (isShort_of_mem_grid hmem) (fun d ↦ hs (Sum.inl d)) e
      · rw [lowFields_of_notMem P hc, lowFields_of_notMem P' hc]
    · exact hs (Sum.inr ())

/-! ### Controllers and old cells of `D` -/

/-- **The controllers of `D` are the images of the controllers of the LOW layer.** -/
theorem exists_ctrl_eq (hψ : Scheme.IsGradePrefix (L.catS C) D.toScheme ψ (g + 1))
    {w : Fin D.card}
    (hw : D.toCellScheme.gradedIndex w = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, ψ (Fin.natAdd L.S.card i) = w := by
  obtain ⟨u, rfl⟩ := hψ.mem_range w (congrArg Prod.snd hw).le
  rw [hψ.gradedIndex_eq] at hw
  obtain ⟨i, rfl⟩ := L.exists_natAdd_eq_catS hw
  exact ⟨i, rfl⟩

/-- **The other cells of `D` of grade at most `g + 1` are the images of the cells of `L`.** -/
theorem exists_old_eq (hψ : Scheme.IsGradePrefix (L.catS C) D.toScheme ψ (g + 1))
    {d : Fin D.card} (hd : D.toCellScheme.grade d ≤ g + 1)
    (hne : D.toCellScheme.gradedIndex d ≠ ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ e, ψ (Fin.castAdd C.card e) = d := by
  obtain ⟨u, rfl⟩ := hψ.mem_range d hd
  rw [hψ.gradedIndex_eq] at hne
  induction u using Fin.addCases with
  | left e => exact ⟨e, rfl⟩
  | right i => exact absurd (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i) hne

/-- A controller of the LOW layer reads a cell of `L` of grade at most `g + 1` through the
section of `L` at its profile. -/
theorem rowAt_catS_natAdd_castAdd (i : Fin C.card) {e : Fin L.S.card}
    (he : L.S.toCellScheme.grade e ≤ g + 1) :
    (L.catS C).rowAt (Fin.natAdd L.S.card i) (Fin.castAdd C.card e) =
      L.σ (camal (C.equivFin.symm i).1) e := by
  have hmem : Fin.castAdd C.card e ∈ (L.catS C).toCellScheme.below
      ((L.catS C).toCellScheme.gradedIndex (Fin.natAdd L.S.card i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, he⟩
  rw [Scheme.rowAt_of_mem hmem, Scheme.appendFullCells_row_natAdd, Lvl.Φcat_castAdd]

/-- A controller of the LOW layer reads a controller at the agreement height of their profiles. -/
theorem rowAt_catS_natAdd_natAdd (i i' : Fin C.card) :
    (L.catS C).rowAt (Fin.natAdd L.S.card i) (Fin.natAdd L.S.card i') =
      agreementHeight (grid (g + 1) (bound I)) (C.equivFin.symm i).1 (C.equivFin.symm i').1 := by
  have hmem : Fin.natAdd L.S.card i' ∈ (L.catS C).toCellScheme.below
      ((L.catS C).toCellScheme.gradedIndex (Fin.natAdd L.S.card i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
      Scheme.appendFullCellsScheme_gradedIndex_natAdd]
  rw [Scheme.rowAt_of_mem hmem, Scheme.appendFullCells_row_natAdd, Lvl.Φcat_natAdd]

/-! ### The designated fields -/

variable {h₁ : restrictFace Fin.castSuccEmb D = some I.left}
  {h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right}

/-- **The donor maximum of an entry over all proper donor cells** is that of the profile over the
copies of the proper donor cells, when the donor face reads the old cells. -/
theorem donorMax_lowFields (hL : L.Good) (hψ : Function.Injective ψ)
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_right i)))) (P : CProf I) :
    donorMax (properDonorFields h₂) (lowFields ψ P) = donorMax (lowNAll I) P := by
  classical
  have hd₂ (y : Fin I.right.card) : lowFields ψ P (Sum.inl (faceCell h₂ y)) =
      P (Sum.inl (faceCell I.restrictFace_right y)) := by
    rw [hface₂, lowFields_old hL hψ]
  refine le_antisymm (Finset.sup_le fun f hf ↦ ?_) (Finset.sup_le fun f hf ↦ ?_)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hf
    rw [hd₂]
    exact le_donorMax (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hf
    rw [← hd₂]
    exact le_donorMax (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩)

/-- **The cutoff cut of an entry** is the cutoff cut of the profile over all proper donor cells. -/
theorem cutoffCut_lowFields (hL : L.Good) (hψ : Function.Injective ψ)
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_right i)))) (K : ℕ) (P : CProf I) :
    cutoffCut K (properDonorFields h₂) (lowFields ψ P) = cutoffCut K (lowNAll I) P := by
  rw [cutoffCut, cutoffCut, donorMax_lowFields hL hψ hface₂]

/-- **The entry of a state LOW over the proper donor fields of every grade is LOW** for the
designations of `D`: the donor maximum of the entry over all proper donor cells is that of the
state over all proper donor fields (`ProfileTower.donorMax_lowFields`), and the donor tops, the
owner, the lost top and the cutoff are read literally. -/
theorem isLowAt_lowFields_all (hL : L.Good) (hψ : Function.Injective ψ)
    (hface₁ : ∀ i, faceCell h₁ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_left i))))
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_right i))))
    {o r : Fin I.left.card} {P : CProf I}
    (hP : IsLowAt (g + 1) (lowNAll I) (lowT I) (Sum.inl (faceCell I.restrictFace_left o))
      (Sum.inl (faceCell I.restrictFace_left r)) (Sum.inr ()) P) :
    IsLowAt (g + 1) (properDonorFields h₂) (donorTopFields h₂) (Sum.inl (faceCell h₁ o))
      (Sum.inl (faceCell h₁ r)) (Sum.inr ()) (lowFields ψ P) := by
  classical
  have hd₁ (y : Fin I.left.card) : lowFields ψ P (Sum.inl (faceCell h₁ y)) =
      P (Sum.inl (faceCell I.restrictFace_left y)) := by
    rw [hface₁, lowFields_old hL hψ]
  have hd₂ (y : Fin I.right.card) : lowFields ψ P (Sum.inl (faceCell h₂ y)) =
      P (Sum.inl (faceCell I.restrictFace_right y)) := by
    rw [hface₂, lowFields_old hL hψ]
  intro hact x hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [donorMax_lowFields hL hψ hface₂, lowFields_inr] at hact
  have h := hP hact _ ⟨y, hy, rfl⟩
  have hfr : Label.frontier (g + 1) (Sum.inl (faceCell h₁ o)) (Sum.inl (faceCell h₁ r))
      (lowFields ψ P) = Label.frontier (g + 1) (Sum.inl (faceCell I.restrictFace_left o))
        (Sum.inl (faceCell I.restrictFace_left r)) P := by
    unfold Label.frontier
    rw [hd₁, hd₁]
  rw [hfr, lowFields_inr, hd₂]
  exact h

/-- **The entry of a LOW profile is LOW** for the designations of `D`: a profile LOW over the
proper donor fields of grade at most `g + 1` is LOW over all of them (`Label.IsLowAt.of_subset`),
and `ProfileTower.isLowAt_lowFields_all` applies. -/
theorem isLowAt_lowFields (hL : L.Good) (hψ : Function.Injective ψ)
    (hface₁ : ∀ i, faceCell h₁ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_left i))))
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_right i))))
    {o r : Fin I.left.card} {P : CProf I}
    (hP : IsLowAt (g + 1) (lowN I (g + 1)) (lowT I) (Sum.inl (faceCell I.restrictFace_left o))
      (Sum.inl (faceCell I.restrictFace_left r)) (Sum.inr ()) P) :
    IsLowAt (g + 1) (properDonorFields h₂) (donorTopFields h₂) (Sum.inl (faceCell h₁ o))
      (Sum.inl (faceCell h₁ r)) (Sum.inr ()) (lowFields ψ P) :=
  isLowAt_lowFields_all hL hψ hface₁ hface₂ (hP.of_subset (lowN_subset_lowNAll _))

end Fields

/-! ### The LOW layer -/

section Layer

variable {D : StageType.{u} α (m + 2)} {o r : Fin I.left.card}

local notation "𝒞" => lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

local notation "𝒜all" => lowPred (g + 1) (lowNAll I) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

variable {C : Finset (CProf I)}

/-- **The LOW layer of a display in which a catalogue layer of states LOW over the proper donor
fields of every grade, over a good level, is a grade prefix at `g + 1`**, for any such catalogue
in the code grid: the entries of the controllers are the entries of their profiles
(`ProfileTower.lowEntry`), and the separator is a pair of controllers whose profiles are a profile
`s` of the catalogue and its partner over all proper donor cells, with the cutoff cut of `s` in the
grid at `g + 1` and below the cutoff of `s`. -/
theorem isLowLayer_of_isGradePrefix_all (hL : L.Good)
    (hC : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ 𝒜all P)
    {ψ : Fin (L.catS C).card → Fin D.card}
    (hψ : Scheme.IsGradePrefix (L.catS C) D.toScheme ψ (g + 1))
    (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
    (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
    (hface₁ : ∀ i, faceCell h₁ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_left i))))
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd C.card (L.embed (faceCell I.restrictFace_right i))))
    {ilo ihi : Fin C.card}
    (hsep : (C.equivFin.symm ilo).1 = Function.update (C.equivFin.symm ihi).1 (Sum.inr ())
      (cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1))
    (hmem : cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1 ∈ grid (g + 1) (bound I))
    (hlt : cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1 <
      (C.equivFin.symm ihi).1 (Sum.inr ())) :
    IsLowLayer (g + 1) h₁ h₂ o r (grid (g + 1) (bound I)) (lowEntry ψ)
      (lowFields ψ (C.equivFin.symm ihi).1) (ψ (Fin.natAdd L.S.card ilo))
      (ψ (Fin.natAdd L.S.card ihi)) := by
  classical
  have hinj := hψ.lowerEmb.injective
  have hctrl (i : Fin C.card) : D.toCellScheme.gradedIndex (ψ (Fin.natAdd L.S.card i)) =
      ((univ : Finset (Fin (m + 2))), g + 1) :=
    (hψ.gradedIndex_eq _).trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)
  have hcut := cutoffCut_lowFields (C := C) hL hinj hface₂ (g + 1) (C.equivFin.symm ihi).1
  refine
    { bot_mem := bot_mem_grid _ _
      isLowAt := fun w hw ↦ ?_
      rowAt_old := fun w hw d hd hdK ↦ ?_
      rowAt_controller := fun w x hw hx ↦ ?_
      gradedIndex_lo := hctrl ilo
      gradedIndex_hi := hctrl ihi
      entry_hi := lowEntry_natAdd hinj ihi
      entry_lo := ?_
      cutoffCut_mem := by rw [hcut]; exact hmem
      cutoffCut_lt := by rw [hcut, lowFields_inr]; exact hlt }
  · obtain ⟨i, rfl⟩ := exists_ctrl_eq hψ hw
    rw [lowEntry_natAdd hinj]
    exact isLowAt_lowFields_all hL hinj hface₁ hface₂ (hC _ (C.equivFin.symm i).2).2
  · obtain ⟨i, rfl⟩ := exists_ctrl_eq hψ hw
    obtain ⟨e, rfl⟩ := exists_old_eq hψ hdK hd
    have he : L.S.toCellScheme.grade e ≤ g + 1 := by
      rwa [hψ.lowerEmb.grade_eq, Scheme.appendFullCellsScheme_grade_castAdd] at hdK
    rw [hψ.rowAt_eq, rowAt_catS_natAdd_castAdd i he, lowEntry_natAdd hinj, lowFields_castAdd hinj]
  · obtain ⟨i, rfl⟩ := exists_ctrl_eq hψ hw
    obtain ⟨i', rfl⟩ := exists_ctrl_eq hψ hx
    rw [hψ.rowAt_eq, rowAt_catS_natAdd_natAdd, lowEntry_natAdd hinj, lowEntry_natAdd hinj,
      agreementHeight_lowFields hL hinj (hC _ (C.equivFin.symm i).2).1]
  · rw [lowEntry_natAdd hinj, hsep]
    funext f
    rcases f with c | z
    · have hc : camal (Function.update (C.equivFin.symm ihi).1 (Sum.inr ())
          (cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1)) =
          camal (C.equivFin.symm ihi).1 :=
        funext fun d ↦ Function.update_of_ne (Sum.inl_ne_inr) _ _
      rw [partner_of_ne _ Sum.inl_ne_inr]
      simp only [lowFields, Sum.elim_inl, hc]
    · rw [partner, Function.update_self, hcut]
      simp only [lowFields, Sum.elim_inr, Function.update_self]

/-- **The LOW layer of a display in which the LOW layer over a good level is a grade prefix at
`g + 1`**, with the cells of the two faces the images of the old cells
(`ProfileTower.isLowLayer_of_isGradePrefix_all`: a profile LOW over the proper donor fields of grade
at most `g + 1` is LOW over all of them, `ProfileTower.lowN_subset_lowNAll`). -/
theorem isLowLayer_of_isGradePrefix (hL : L.Good) {ψ : Fin (L.catS 𝒞).card → Fin D.card}
    (hψ : Scheme.IsGradePrefix (L.catS 𝒞) D.toScheme ψ (g + 1))
    (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
    (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
    (hface₁ : ∀ i, faceCell h₁ i =
      ψ (Fin.castAdd (𝒞).card (L.embed (faceCell I.restrictFace_left i))))
    (hface₂ : ∀ i, faceCell h₂ i =
      ψ (Fin.castAdd (𝒞).card (L.embed (faceCell I.restrictFace_right i))))
    {ilo ihi : Fin (𝒞).card}
    (hsep : ((𝒞).equivFin.symm ilo).1 = Function.update ((𝒞).equivFin.symm ihi).1 (Sum.inr ())
      (cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1))
    (hmem : cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 ∈ grid (g + 1) (bound I))
    (hlt : cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 <
      ((𝒞).equivFin.symm ihi).1 (Sum.inr ())) :
    IsLowLayer (g + 1) h₁ h₂ o r (grid (g + 1) (bound I)) (lowEntry ψ)
      (lowFields ψ ((𝒞).equivFin.symm ihi).1) (ψ (Fin.natAdd L.S.card ilo))
      (ψ (Fin.natAdd L.S.card ihi)) :=
  isLowLayer_of_isGradePrefix_all hL (fun _ hP ↦ ⟨(mem_lowCat.mp hP).1,
    (mem_lowCat.mp hP).2.2.2.of_subset (lowN_subset_lowNAll _)⟩) hψ h₁ h₂ hface₁ hface₂ hsep hmem
    hlt

end Layer

/-! ### The LOW layer as a level -/

/-- **The LOW layer over a good level is a good level**, for the LOW designations of the seed, when
the private context is a source-gap context of grade `g + 1` with the lost point last and the donor
has top grade `g + 1`, attained, with `g + 1 ≤ m`: the LOW predicate holds with the cutoff `⊥`, and
the lift from the two coatoms is `ProfileTower.Lvl.Good.cappedLift_lowS_seed`.  So the canonical
layers above and the completion below the full grade apply to it. -/
theorem Lvl.Good.lowNext {I : Seed.{u} α m} {g : ℕ} {L : Lvl I g} (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = g + 1) :
    (L.catNext (lowPred (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).Good :=
  hL.catNext hgm lowPred_withCut_bot fun _ hx ↦ hL.cappedLift_lowS_seed hgm hs htb hz hzK hx

end VaughtConjecture.ProfileTower

/-! ### The completed display -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

section Display

variable {α : Ordinal.{u}} {g j : ℕ} {I : Seed.{u} α (g + 1 + j)} {L : Lvl I g}
  {o r : Fin I.left.card}

local notation "𝒜" => lowPred (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

local notation "𝒞" => lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

variable (hL : L.Good) (hN : (L.catNext (lowPred (g + 1) (lowN I (g + 1)) (lowT I)
    (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r))).Good)
  {q : Fin (lowCompletion hL hN lowPred_withCut_bot).scheme.card → Label.{u}}
  (hq : (lowCompletion hL hN lowPred_withCut_bot).scheme.rows.IsLawful q)
  (hqα : ∀ d, AtStage α (q d))

/-- The cells of the LOW layer among those of the completed display. -/
noncomputable abbrev lowDisplayMap : Fin (L.catS 𝒞).card →
    Fin ((lowCompletion hL hN lowPred_withCut_bot).display hq hqα).card :=
  Fin.castSucc ∘ lowCellMap j 𝒜 L

/-- **The LOW layer is a grade prefix of the completed display** at the grade `g + 1`. -/
theorem isGradePrefix_lowDisplay :
    Scheme.IsGradePrefix (L.catS 𝒞) ((lowCompletion hL hN lowPred_withCut_bot).display hq
      hqα).toScheme (lowDisplayMap hL hN hq hqα) (g + 1) :=
  ((lowCompletion hL hN lowPred_withCut_bot).isGradePrefix_display hq hqα
    (by omega)).comp (isGradePrefix_lowCompletion hL hN lowPred_withCut_bot)

variable {hq hqα}

/-- **The cells of a proper face of the completed display are the images of the old cells** of the
LOW layer. -/
theorem faceCell_lowDisplay {k : ℕ} {f : Fin k ↪ Fin (g + 1 + j + 2)} (hf : univ.map f ≠ univ)
    {t : StageType.{u} α k}
    (h : restrictFace f ((lowCompletion hL hN lowPred_withCut_bot).display hq hqα) = some t)
    (h' : restrictFace f I.amalgam = some t) (i : Fin t.card) :
    faceCell h i = lowDisplayMap hL hN hq hqα (Fin.castAdd (𝒞).card (L.embed (faceCell h' i))) := by
  rw [CompletionBelowFullGrade.faceCell_display _ hf h h', lowCompletion_embed]
  rfl

/-- **The LOW layer of the completed display**: for the profile `s` of a controller and its partner
over all proper donor cells at another, with the cutoff cut of `s` in the grid at `g + 1` and
below the cutoff of `s` (`ProfileTower.isLowLayer_of_isGradePrefix`).  The faces are the private
context and the donor, literally (`CompletionBelowFullGrade.restrictFace_left_display`,
`CompletionBelowFullGrade.restrictFace_right_display`). -/
theorem isLowLayer_lowDisplay
    (hqe : ∀ d, q ((lowCompletion hL hN lowPred_withCut_bot).embed d) = I.amalgam.label d)
    {ilo ihi : Fin (𝒞).card}
    (hsep : ((𝒞).equivFin.symm ilo).1 = Function.update ((𝒞).equivFin.symm ihi).1 (Sum.inr ())
      (cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1))
    (hmem : cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 ∈ grid (g + 1) (bound I))
    (hlt : cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 <
      ((𝒞).equivFin.symm ihi).1 (Sum.inr ())) :
    IsLowLayer (g + 1) ((lowCompletion hL hN lowPred_withCut_bot).restrictFace_left_display hqe)
      ((lowCompletion hL hN lowPred_withCut_bot).restrictFace_right_display hqe) o r
      (grid (g + 1) (bound I)) (lowEntry (lowDisplayMap hL hN hq hqα))
      (lowFields (lowDisplayMap hL hN hq hqα) ((𝒞).equivFin.symm ihi).1)
      (lowDisplayMap hL hN hq hqα (Fin.natAdd L.S.card ilo))
      (lowDisplayMap hL hN hq hqα (Fin.natAdd L.S.card ihi)) :=
  isLowLayer_of_isGradePrefix hL (isGradePrefix_lowDisplay hL hN hq hqα) _ _
    (faceCell_lowDisplay hL hN Coatom.univ_map_left_ne _ I.restrictFace_left)
    (faceCell_lowDisplay hL hN Coatom.univ_map_right_ne _ I.restrictFace_right) hsep hmem hlt

end Display

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowDisplayReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayLayer

/-!
# The separator labels of the completed display

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the reading of the
display); semantic contract, items 3, 4 and 8.

`StageType.HasLowLayers` asks, besides a LOW layer (`StageType.IsLowLayer`, compiled for the
completed display in `VaughtConjecture.Continuation.LowDisplayLayer`), for the separator to be
labelled by a proper label (`lo`) and by `⊤` (`hi`) in the labelling of the display.  The labels
of the completed display are a lawful labelling `q` of the completed scheme at the stage
extending the glued labels.  This file shows that in the completed display over the catalogue
layer with the canonical levels above it, `⊤` at a controller forces `⊥` above its grade.

**The canonical levels read a controller of positive cutoff as `⊥`** (compiled in this
repository).  The section operator of the catalogue layer reads the controllers through the code of
the profile with the cutoff `⊥` (`ProfileTower.Lvl.catσ`): the agreement height of a profile with
the cutoff `⊥` and a profile with a positive cutoff is `⊥`, so the section reads every controller
of positive cutoff as `⊥` (`ProfileTower.Lvl.catσ_natAdd_eq_bot`).  The canonical levels above
read the cells below through the section of the level below (`ProfileTower.Lvl.next`), so every
section of every canonical level, and every row of a cell of full scope above the grade of the
controller, reads it as `⊥` (`ProfileTower.Lvl.iter_read_eq_bot`).

**A positive label at a controller forces `⊥` above it** (`ProfileTower.lowDisplay_label_eq_bot`,
compiled in this repository).  Let `q` be a lawful labelling of the completed display at the stage,
not `⊥` (for instance `⊤`) at a controller `hi` of positive cutoff, of grade `K = g + 1`.  Every
cell `u` of full scope and grade `j` with `K < j ≤ m` reads `hi` as `⊥`; locality at `u` at the cell
`hi` below it gives `min (q hi) (q u) = σ ⊥ = ⊥`, so `q u = ⊥`; availability then puts every cell of
grade `j` below a cell of graded index `(univ, j)`, so every cell of grade in `(K, m]` is labelled
`⊥`.  The separator `hi` of a LOW layer has positive cutoff (its cutoff cut lies below its cutoff).

**The decisive consequence** (`ProfileTower.face_label_eq_bot_of_lowDisplay`,
`ProfileTower.lowDisplay_ctrl_eq_bot`, compiled in this repository).  If the completed display over
the catalogue layer has a lawful labelling extending the glued labels with a label other than `⊥` at
a controller of positive cutoff, then every cell of the private context and of the donor of grade in
`(K, m]` is labelled `⊥`.  So for a LOW family with `K < k` and a cell of grade in `(K, k]` not
labelled `⊥` in the context or the donor, the completed display carries no separator labelled as
`StageType.HasLowLayers` asks, whatever the LOW layer: the canonical levels above the controllers
must be replaced, at their sections at the controllers, for the LOW construction to label its
separator `⊤`.  Conversely, when the two faces are `⊥` above `K`, the reading holds
(`ProfileTower.lowReading_of_bot`, in `VaughtConjecture.Continuation.LowDisplayActual`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The canonical levels read a controller of positive cutoff as `⊥` -/

section Read

variable {g : ℕ} {L : Lvl I g} {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

/-- **The section of the catalogue layer reads a controller of positive cutoff as `⊥`**: the
agreement height of a profile with the cutoff `⊥` and one with a positive cutoff is `⊥`. -/
theorem Lvl.catσ_natAdd_eq_bot (P : Prof I) {i : Fin (𝒞).card}
    (hi : ((𝒞).equivFin.symm i).1 (Sum.inr ()) ≠ ⊥) :
    L.catσ A P (Fin.natAdd L.S.card i) = ⊥ := by
  rw [Lvl.catσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_natAdd]), Lvl.Φcat_natAdd]
  have hG : (⊥ : Label.{u}) ∈ grid (g + 1) (bound I) := bot_mem_grid _ _
  have h := (agreementHeight_spec hG (withCut (code (g + 1) P) ⊥)
    ((𝒞).equivFin.symm i).1).2 (Sum.inr ())
  have h' : min (((𝒞).equivFin.symm i).1 (Sum.inr ())) (agreementHeight (grid (g + 1) (bound I))
      (withCut (code (g + 1) P) ⊥) ((𝒞).equivFin.symm i).1) = ⊥ := by
    rw [← h]
    exact min_eq_left bot_le
  rw [(min_eq_bot.mp h').resolve_left hi, upperDecoderAt_bot]

end Read

/-- **The canonical levels above a level read a cell of grade at most the grade of the level as
`⊥`, when every section of the level does**: every section of every canonical level above, and
every row of a cell of full scope of grade above that of the level, reads it as `⊥`. -/
theorem Lvl.iter_read_eq_bot {g' : ℕ} (N : Lvl I g') {x : Fin N.S.card}
    (hxg : N.S.toCellScheme.grade x ≤ g') (hσ : ∀ P, N.σ P x = ⊥) :
    ∀ J, (∀ P, (N.iter J).σ P (N.iterEmb J x) = ⊥) ∧
      ∀ u, (N.iter J).S.toCellScheme.scope u = univ → g' < (N.iter J).S.toCellScheme.grade u →
        (N.iter J).S.rowAt u (N.iterEmb J x) = ⊥
  | 0 => ⟨hσ, fun u hu hg ↦ by
      change g' < N.S.toCellScheme.grade u at hg
      exact (N.inv u).elim (fun h ↦ absurd hg (by omega)) fun h ↦ absurd hu h⟩
  | J + 1 => by
    obtain ⟨ihσ, ihrow⟩ := N.iter_read_eq_bot hxg hσ J
    have hyg : (N.iter J).S.toCellScheme.grade (N.iterEmb J x) ≤ g' + J + 1 := by
      rw [(N.isGradePrefix_iter J).lowerEmb.grade_eq]; omega
    refine ⟨fun P ↦ ?_, fun u hu hg ↦ ?_⟩
    · change (N.iter J).nextσ P (Fin.castAdd _ (N.iterEmb J x)) = ⊥
      rw [Lvl.nextσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_castAdd]; exact hyg),
        Lvl.Φ_castAdd, ihσ, upperDecoderAt_bot]
    · change (N.iter J).nextS.rowAt u (Fin.castAdd _ (N.iterEmb J x)) = ⊥
      induction u using Fin.addCases with
      | left v =>
        rw [Scheme.rowAt_appendFullCells_castAdd]
        refine ihrow v ?_ ?_
        · rwa [← Scheme.appendFullCellsScheme_scope_castAdd (N.iter J).S (g' + J + 1)
            (cat I (g' + J + 1)).card v]
        · have := hg
          change g' < (Lvl.nextS (N.iter J)).toCellScheme.grade (Fin.castAdd _ v) at this
          rwa [Scheme.appendFullCellsScheme_grade_castAdd] at this
      | right i =>
        by_cases hmem : Fin.castAdd (cat I (g' + J + 1)).card (N.iterEmb J x) ∈
            (N.iter J).nextS.toCellScheme.below
              ((N.iter J).nextS.toCellScheme.gradedIndex (Fin.natAdd _ i))
        · rw [Scheme.rowAt_of_mem hmem, Scheme.appendFullCells_row_natAdd, Lvl.Φ_castAdd, ihσ]
        · exact Scheme.rowAt_of_notMem hmem

/-! ### `⊤` at a controller forces `⊥` above it -/

/-- **A cell reading a cell labelled other than `⊥` as `⊥` is labelled `⊥`**: locality at the
cell, at the cell below it, gives `min (label x) (label u) = σ ⊥ = ⊥`. -/
theorem _root_.VaughtConjecture.StageType.label_eq_bot_of_rowAt_eq_bot {n : ℕ}
    (D : StageType.{u} α n) {u x : Fin D.card}
    (hx : x ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u))
    (hrow : D.toScheme.rowAt u x = ⊥) (hpos : D.label x ≠ ⊥) : D.label u = ⊥ := by
  obtain ⟨gg, σ, hσ, heq⟩ := D.isLawful.locality u
  have h := heq ⟨x, hx⟩
  rw [Scheme.rowAt_of_mem hx] at hrow
  dsimp only at h
  rw [hrow, hσ.map_bot, min_eq_left bot_le] at h
  exact (min_eq_bot.mp h).resolve_left hpos

section Display

variable {g j : ℕ} {I : Seed.{u} α (g + 1 + j)} {L : Lvl I g} {A : CProf I → Prop}
  (hL : L.Good) (hN : (L.catNext A).Good) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
  {q : Fin (lowCompletion hL hN hA0).scheme.card → Label.{u}}
  (hq : (lowCompletion hL hN hA0).scheme.rows.IsLawful q) (hqα : ∀ d, AtStage α (q d))

/-- **The level at the grade `m` is a grade prefix of the display** at `m`. -/
theorem isGradePrefix_top_display :
    Scheme.IsGradePrefix ((L.catNext A).iter j).S ((lowCompletion hL hN hA0).display hq
      hqα).toScheme (Fin.castSucc ∘ Fin.castAdd _) (g + 1 + j) :=
  ((lowCompletion hL hN hA0).isGradePrefix_display hq hqα (by omega)).comp
    (Scheme.IsGradePrefix.castAdd (S := ((L.catNext A).iter j).S) (k := g + 1 + j + 1)
      (M := (((L.catNext A).iter j).S.catalogue (g + 1 + j + 1)).card)
      (r := fun i ↦ ((L.catNext A).iter j).S.fieldRow (g + 1 + j + 1)
        (((L.catNext A).iter j).S.catalogueEntry (g + 1 + j + 1) i))
      (h := ((L.catNext A).iter j).not_le) (by omega))

local notation "𝒞" => predCat I (g + 1) A

/-- **A label other than `⊥` at a controller of positive cutoff forces `⊥` at every cell of full
scope above it**, up to the grade `m`: such a cell reads the controller as `⊥`
(`ProfileTower.Lvl.iter_read_eq_bot`), and locality at it at the controller gives its label. -/
theorem lowDisplay_label_full_eq_bot {i : Fin (𝒞).card}
    (hi : ((𝒞).equivFin.symm i).1 (Sum.inr ()) ≠ ⊥)
    (htop : ((lowCompletion hL hN hA0).display hq hqα).label
      (Fin.castSucc (lowCellMap j A L (Fin.natAdd L.S.card i))) ≠ ⊥)
    {u : Fin ((lowCompletion hL hN hA0).display hq hqα).card}
    (hu : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.scope u = univ)
    (hug : g + 1 < ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade u)
    (hum : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade u ≤ g + 1 + j) :
    ((lowCompletion hL hN hA0).display hq hqα).label u = ⊥ := by
  have hP := isGradePrefix_top_display hL hN hA0 hq hqα
  obtain ⟨u', rfl⟩ := hP.mem_range u hum
  have hx : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade (Fin.natAdd L.S.card i) =
      g + 1 := Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
  have hread := ((L.catNext A).iter_read_eq_bot (x := Fin.natAdd L.S.card i) hx.le
    (fun P ↦ Lvl.catσ_natAdd_eq_bot P hi) j).2 u'
    (by rw [← hP.scope_eq]; exact hu) (by rw [← hP.lowerEmb.grade_eq]; exact hug)
  have hle : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.gradedIndex
      ((Fin.castSucc ∘ Fin.castAdd _) ((L.catNext A).iterEmb j (Fin.natAdd L.S.card i))) ≤
      ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.gradedIndex
        ((Fin.castSucc ∘ Fin.castAdd _) u') := by
    refine (hP.gradedIndex_eq _).trans_le (LE.le.trans_eq ?_ (hP.gradedIndex_eq u').symm)
    refine (((L.catNext A).isGradePrefix_iter j).gradedIndex_eq
      (Fin.natAdd L.S.card i)).trans_le ⟨?_, ?_⟩
    · have hu' : ((L.catNext A).iter j).S.toCellScheme.scope u' = univ :=
        (hP.scope_eq u').symm.trans hu
      change _ ⊆ ((L.catNext A).iter j).S.toCellScheme.scope u'
      rw [hu']
      exact subset_univ _
    · change (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade _ ≤
        ((L.catNext A).iter j).S.toCellScheme.grade u'
      rw [hx, ← hP.lowerEmb.grade_eq u']
      exact hug.le
  exact StageType.label_eq_bot_of_rowAt_eq_bot _ hle ((hP.rowAt_eq _ _).trans hread) htop

/-- **A label other than `⊥` at a controller of positive cutoff forces `⊥` at every cell above
it**, up to the grade `m`: availability puts each such cell below a cell of full scope of its grade.
-/
theorem lowDisplay_label_eq_bot {i : Fin (𝒞).card}
    (hi : ((𝒞).equivFin.symm i).1 (Sum.inr ()) ≠ ⊥)
    (htop : ((lowCompletion hL hN hA0).display hq hqα).label
      (Fin.castSucc (lowCellMap j A L (Fin.natAdd L.S.card i))) ≠ ⊥)
    {z : Fin ((lowCompletion hL hN hA0).display hq hqα).card}
    (hzg : g + 1 < ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade z)
    (hzm : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade z ≤ g + 1 + j) :
    ((lowCompletion hL hN hA0).display hq hqα).label z = ⊥ := by
  have hP := isGradePrefix_top_display hL hN hA0 hq hqα
  obtain ⟨e, he⟩ := (hN.iter j le_rfl).complete
    (((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade z) (by omega) hzm
  have hge := (hP.gradedIndex_eq e).trans he
  have hs : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.scope
      ((Fin.castSucc ∘ Fin.castAdd _) e) = univ := congrArg Prod.fst hge
  have hg : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade
      ((Fin.castSucc ∘ Fin.castAdd _) e) = _ := congrArg Prod.snd hge
  obtain ⟨u, hu, hzu⟩ := ((lowCompletion hL hN hA0).display hq hqα).isLawful.availability z
    ((Fin.castSucc ∘ Fin.castAdd _) e) (by rw [hs]; exact subset_univ _) hg.symm
  have hu' := hu.trans hge
  have hug : ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade u =
      ((lowCompletion hL hN hA0).display hq hqα).toCellScheme.grade z := congrArg Prod.snd hu'
  rw [lowDisplay_label_full_eq_bot hL hN hA0 hq hqα hi htop (congrArg Prod.fst hu')
    (by rw [hug]; exact hzg) (by rw [hug]; exact hzm)] at hzu
  exact le_bot_iff.mp hzu

include hq hqα in
/-- **A label other than `⊥` at a controller of positive cutoff forces `⊥` on the two faces above
it**: every cell of
the private context and of the donor of grade in `(g + 1, m]` is labelled `⊥`, when `q` extends the
glued labels. -/
theorem face_label_eq_bot_of_lowDisplay
    (hqe : ∀ d, q ((lowCompletion hL hN hA0).embed d) = I.amalgam.label d) {i : Fin (𝒞).card}
    (hi : ((𝒞).equivFin.symm i).1 (Sum.inr ()) ≠ ⊥)
    (htop : q (lowCellMap j A L (Fin.natAdd L.S.card i)) ≠ ⊥) :
    (∀ x : Fin I.left.card, g + 1 < I.left.toCellScheme.grade x →
      I.left.toCellScheme.grade x ≤ g + 1 + j → I.left.label x = ⊥) ∧
    ∀ x : Fin I.right.card, g + 1 < I.right.toCellScheme.grade x →
      I.right.toCellScheme.grade x ≤ g + 1 + j → I.right.label x = ⊥ := by
  have htop' : ((lowCompletion hL hN hA0).display hq hqα).label
      (Fin.castSucc (lowCellMap j A L (Fin.natAdd L.S.card i))) ≠ ⊥ := fun h ↦
    htop ((CompletionBelowFullGrade.display_label_castSucc _ hq hqα _).symm.trans h)
  have h₁ := (lowCompletion hL hN hA0).restrictFace_left_display (hq := hq) (hqα := hqα) hqe
  have h₂ := (lowCompletion hL hN hA0).restrictFace_right_display (hq := hq) (hqα := hqα) hqe
  refine ⟨fun x hxg hxm ↦ ?_, fun x hxg hxm ↦ ?_⟩
  · rw [← StageType.label_faceCell h₁ x]
    exact lowDisplay_label_eq_bot hL hN hA0 hq hqα hi htop' (by rw [grade_faceCell]; exact hxg)
      (by rw [grade_faceCell]; exact hxm)
  · rw [← StageType.label_faceCell h₂ x]
    exact lowDisplay_label_eq_bot hL hN hA0 hq hqα hi htop' (by rw [grade_faceCell]; exact hxg)
      (by rw [grade_faceCell]; exact hxm)

include hq hqα in
/-- **No separation with ordinal labels above the controllers**: if the private context or the
donor has a cell of grade in `(g + 1, m]` not labelled `⊥`, every lawful labelling of the
completed display extending the glued labels labels every controller of positive cutoff by `⊥`.
So no controller of positive cutoff (the upper cell of a separator, whose cutoff is above its
cutoff cut) is labelled above any cell; this holds for every labelling keeping the actual faces. -/
theorem lowDisplay_ctrl_eq_bot
    (hqe : ∀ d, q ((lowCompletion hL hN hA0).embed d) = I.amalgam.label d)
    (hne : (∃ x : Fin I.left.card, g + 1 < I.left.toCellScheme.grade x ∧
      I.left.toCellScheme.grade x ≤ g + 1 + j ∧ I.left.label x ≠ ⊥) ∨
      ∃ x : Fin I.right.card, g + 1 < I.right.toCellScheme.grade x ∧
        I.right.toCellScheme.grade x ≤ g + 1 + j ∧ I.right.label x ≠ ⊥)
    {i : Fin (𝒞).card} (hi : ((𝒞).equivFin.symm i).1 (Sum.inr ()) ≠ ⊥) :
    q (lowCellMap j A L (Fin.natAdd L.S.card i)) = ⊥ := by
  by_contra hpos
  obtain ⟨h₁, h₂⟩ := face_label_eq_bot_of_lowDisplay hL hN hA0 hq hqα hqe hi hpos
  rcases hne with ⟨x, hxK, hxm, hx⟩ | ⟨x, hxK, hxm, hx⟩
  · exact hx (h₁ x hxK hxm)
  · exact hx (h₂ x hxK hxm)

end Display

/-! ### The reading of the completed display -/

section Reading

variable {g j : ℕ} {I : Seed.{u} α (g + 1 + j)} {o r : Fin I.left.card}

local notation "𝒜" => lowPred (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

local notation "𝒞" => lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

variable (o r) in
/-- **The reading of the completed display** (at a stage that is zero or a limit it holds exactly
when the two faces are `⊥` above `K`: `ProfileTower.LowReading.face_label_eq_bot`, and
`ProfileTower.lowReading_of_bot` in `VaughtConjecture.Continuation.LowDisplayActual`) over a good
level `L` at the grade `g` whose
LOW layer is a good level: a lawful labelling `q` at the stage of the completed scheme extending the
glued labels, and two controllers whose profiles are a profile of the LOW catalogue and its partner
over all proper donor cells, with the cutoff cut in the grid and below the cutoff, labelled by `q`
by a proper label and by `⊤`. -/
def LowReading (L : Lvl I g) (hL : L.Good) (hN : (L.catNext 𝒜).Good) : Prop :=
  ∃ (q : Fin (lowCompletion hL hN lowPred_withCut_bot).scheme.card → Label.{u})
    (_ : (lowCompletion hL hN lowPred_withCut_bot).scheme.rows.IsLawful q)
    (_ : ∀ d, AtStage α (q d))
    (_ : ∀ d, q ((lowCompletion hL hN lowPred_withCut_bot).embed d) = I.amalgam.label d)
    (ilo ihi : Fin (𝒞).card),
    ((𝒞).equivFin.symm ilo).1 = Function.update ((𝒞).equivFin.symm ihi).1 (Sum.inr ())
      (cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1) ∧
    cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 ∈ grid (g + 1) (bound I) ∧
    cutoffCut (g + 1) (lowNAll I) ((𝒞).equivFin.symm ihi).1 <
      ((𝒞).equivFin.symm ihi).1 (Sum.inr ()) ∧
    q (lowCellMap j 𝒜 L (Fin.natAdd L.S.card ilo)) ≠ ⊤ ∧
    q (lowCellMap j 𝒜 L (Fin.natAdd L.S.card ihi)) = ⊤

/-- **The reading gives a legal display with a LOW layer and its separator labelled by a proper
label and `⊤`**, with faces the private context and the donor (`ProfileTower.isLowLayer_lowDisplay`,
`CompletionBelowFullGrade.isLegal_display`). -/
theorem LowReading.exists_isLowLayer {L : Lvl I g} {hL : L.Good} {hN : (L.catNext 𝒜).Good}
    (h : LowReading o r L hL hN) :
    ∃ (D : StageType.{u} α (g + 1 + j + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
      (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
      (G : Finset Label.{u}) (entry : Fin D.card → LowField D → Label.{u})
      (s : LowField D → Label.{u}) (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧
        D.label hi = ⊤ ∧ IsLowLayer (g + 1) h₁ h₂ o r G entry s lo hi := by
  obtain ⟨q, hq, hqα, hqe, ilo, ihi, hsep, hmem, hlt, hlo, hhi⟩ := h
  refine ⟨_, _, _, _, _, _, _, _, (lowCompletion hL hN lowPred_withCut_bot).isLegal_display hq hqα,
    ?_, ?_, isLowLayer_lowDisplay hL hN hqe hsep hmem hlt⟩
  · exact fun h' ↦ hlo ((CompletionBelowFullGrade.display_label_castSucc
      (lowCompletion hL hN lowPred_withCut_bot) hq hqα _).symm.trans h')
  · exact (CompletionBelowFullGrade.display_label_castSucc
      (lowCompletion hL hN lowPred_withCut_bot) hq hqα _).trans hhi

/-- **The reading forces `⊥` on the two faces above the grade of the controllers**
(`ProfileTower.face_label_eq_bot_of_lowDisplay`): the controller labelled `⊤` has positive
cutoff, its cutoff cut lying below it. -/
theorem LowReading.face_label_eq_bot {L : Lvl I g} {hL : L.Good} {hN : (L.catNext 𝒜).Good}
    (h : LowReading o r L hL hN) :
    (∀ x : Fin I.left.card, g + 1 < I.left.toCellScheme.grade x →
      I.left.toCellScheme.grade x ≤ g + 1 + j → I.left.label x = ⊥) ∧
    ∀ x : Fin I.right.card, g + 1 < I.right.toCellScheme.grade x →
      I.right.toCellScheme.grade x ≤ g + 1 + j → I.right.label x = ⊥ := by
  obtain ⟨q, hq, hqα, hqe, -, ihi, -, -, hlt, -, hhi⟩ := h
  exact face_label_eq_bot_of_lowDisplay hL hN _ hq hqα hqe (ne_bot_of_gt hlt)
    (by rw [hhi]; exact top_ne_bot)

end Reading

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowDisplaySeparator
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayReading

/-!
# The separator of the actual profile

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the separator and the
controller of the actual state); semantic contract, items 3, 4 and 8.

Let `I` be the seed of a LOW family at `K = g + 1`: the private context a source-gap context of
grade `K` with owner `o` and lost top `r`, the donor of top grade at most `K`.  Write `W` for the
glued labels of the amalgam and `w` for its splice at `K` (`ProfileTower.hat`).

**The actual profile** (`ProfileTower.sepHi`): the code of `W` at `K` with the cutoff `β`, the
orbit map of `⊤`.  The owner, the lost top and the donor tops are labelled `⊤` and have grade at
most `K`, so all of them are coded by `β`, the largest code: the LOW clause holds whatever the
donor maximum (`ProfileTower.sepHi_mem`).  **Its partner** (`ProfileTower.sepLo`) lowers the
cutoff to the cutoff cut `c` over all proper donor cells; it is LOW (`ProfileTower.sepLo_mem`).

**The cutoff cut** (`ProfileTower.cutoffCut_sepHi_mem`, `ProfileTower.cutoffCut_sepHi_lt`).  The
donor maximum of the actual profile is `⊥` or the code of a proper donor label `W d`, so `c` is
`⊥` or the grid point of the code block of `W d` (`Label.visibilityReplace_orbitMap`): it lies in
the grid, and below `β`, the grid point of the code block of `⊤`, since the key of `W d` is below
that of `⊤` (`Label.codeBlock_lt_codeBlock`).  The agreement height of the actual profile and its
partner in the grid at `K` is `c` (`ProfileTower.agreementHeight_sepHi_sepLo_eq_cutoffCut`).

**The reading of the actual profile** (`ProfileTower.sepDecoder`, the upper decoder of `w` at
`K`, a witness bounded by `K`).  It reads the code of `W` as `W` at the cells of grade at most `K`
(`Label.upperDecoderAt_orbitCode`), the ceiling of the grid as `⊤`
(`ProfileTower.sepDecoder_ceiling`: it is monotone and reads the code `β` of the lost top as
`⊤`), and the cutoff cut below the stage (`ProfileTower.sepDecoder_cutoffCut_lt`: it commutes
with the visibility replacement at `K`, and a replacement of a proper label at a limit stage
stays below the stage).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {g : ℕ} {o r : Fin I.left.card}

local notation "𝒞" => lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

variable (I g) in
/-- The **upper decoder of the glued labels** at the grade `g + 1`. -/
noncomputable abbrev sepDecoder : Label.{u} → Label.{u} :=
  upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) I.amalgam.label)

variable (I g) in
/-- The **actual profile** at the grade `g + 1`: the code of the glued labels, with the cutoff the
orbit map of `⊤`. -/
noncomputable def sepHi : CProf I :=
  withCut (code (g + 1) I.amalgam.label) (orbitMap (g + 1) (hat I (g + 1) I.amalgam.label) ⊤)

variable (I g) in
/-- The **partner of the actual profile**: its cutoff lowered to its cutoff cut over all proper
donor cells. -/
noncomputable def sepLo : CProf I :=
  Function.update (sepHi I g) (Sum.inr ()) (cutoffCut (g + 1) (lowNAll I) (sepHi I g))

theorem isWitness_sepDecoder : IsWitness (stepSuppressor (g + 1)) (sepDecoder I g) :=
  isWitness_upperDecoderAt (by omega)

theorem isCutLawful_label (k : ℕ) : IsCutLawful I k I.amalgam.label :=
  ⟨I.amalgam.isLawful.isLawfulBelow _, I.amalgam.isLawful.isLawfulBelow _⟩

/-- **The actual profile reads a cell of grade at most `g + 1` labelled `⊤` by its cutoff.** -/
theorem sepHi_of_top {d : Fin I.amalgam.card} (hd : I.amalgam.toCellScheme.grade d ≤ g + 1)
    (htop : I.amalgam.label d = ⊤) : sepHi I g (Sum.inl d) = sepHi I g (Sum.inr ()) := by
  change orbitMap (g + 1) _ (hat I (g + 1) I.amalgam.label d) = _
  rw [hat_of_le hd, htop]
  rfl

/-- The owner of the private context, in the amalgam, is labelled `⊤` and has grade `g + 1`. -/
theorem owner_copy (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r) :
    I.amalgam.label (StageType.faceCell I.restrictFace_left o) = ⊤ ∧
      I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left o) = g + 1 :=
  ⟨(StageType.label_faceCell _ o).trans hs.label_owner,
    (StageType.grade_faceCell _ o).trans hs.grade_owner⟩

/-- The lost top of the private context, in the amalgam, is labelled `⊤` and has grade at most
`g + 1`. -/
theorem lost_copy (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r) :
    I.amalgam.label (StageType.faceCell I.restrictFace_left r) = ⊤ ∧
      I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left r) ≤ g + 1 :=
  ⟨(StageType.label_faceCell _ r).trans hs.label_lost, (StageType.grade_faceCell _ r).trans_le
    (hs.topGrade_eq ▸ StageType.grade_le_topGrade hs.label_lost)⟩

/-- **The actual profile is LOW**: the owner and the donor tops are coded by the cutoff. -/
theorem isLowAt_sepHi_of (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r)
    (htb : I.right.topGrade ≤ g + 1) {c : Label.{u}} (hc : c ≤ sepHi I g (Sum.inr ())) :
    IsLowAt (g + 1) (lowN I (g + 1)) (lowT I) (Sum.inl (StageType.faceCell I.restrictFace_left o))
      (Sum.inl (StageType.faceCell I.restrictFace_left r)) (Sum.inr ())
      (Function.update (sepHi I g) (Sum.inr ()) c) := by
  intro _ x hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hupd (f : Fin I.amalgam.card) :
      Function.update (sepHi I g) (Sum.inr ()) c (Sum.inl f) = sepHi I g (Sum.inl f) :=
    Function.update_of_ne Sum.inl_ne_inr _ _
  rw [Function.update_self, hupd, sepHi_of_top (by
      rw [StageType.grade_faceCell]; exact StageType.topGrade_le_iff.mp htb t ht)
    (by rw [StageType.label_faceCell]; exact ht)]
  refine max_le hc ((min_le_left _ _).trans ?_)
  rw [hupd, sepHi_of_top (owner_copy hs).2.le (owner_copy hs).1]

/-- **The actual profile lies in the LOW catalogue.** -/
theorem sepHi_mem (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r)
    (htb : I.right.topGrade ≤ g + 1) : sepHi I g ∈ 𝒞 := by
  have h := isLowAt_sepHi_of hs htb (le_refl (sepHi I g (Sum.inr ())))
  rw [Function.update_eq_self] at h
  exact mem_predCat_of (isCutLawful_hat (isCutLawful_label _))
    (orbitMap_mem_codeGrid (by simp only [Fintype.card_fin, bound]; omega) _) h

/-! ### The cutoff cut -/

/-- The cutoff of the actual profile is the grid point of the code block of `⊤`. -/
theorem sepHi_cutoff : sepHi I g (Sum.inr ()) =
    gridPoint (g + 1) (codeBlock (g + 1) (hat I (g + 1) I.amalgam.label) ⊤) :=
  orbitMap_of_not_isOrbitKey top_ne_bot fun h ↦ h.ne_top rfl

/-- **The donor maximum of the actual profile** is `⊥` or the code of a proper donor label of
grade at most `g + 1`. -/
theorem donorMax_sepHi_cases :
    donorMax (lowNAll I) (sepHi I g) = ⊥ ∨ ∃ t : Fin I.right.card, I.right.label t ≠ ⊤ ∧
      I.right.label t ≠ ⊥ ∧ I.right.toCellScheme.grade t ≤ g + 1 ∧
      donorMax (lowNAll I) (sepHi I g) = orbitMap (g + 1) (hat I (g + 1) I.amalgam.label)
        (I.right.label t) := by
  classical
  rcases (lowNAll I).eq_empty_or_nonempty with he | hne
  · left
    rw [donorMax, he, sup_empty]
  obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_sup _ hne (sepHi I g)
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
  have htop := (mem_filter.mp ht).2
  have hval : sepHi I g (Sum.inl (StageType.faceCell I.restrictFace_right t)) =
      orbitMap (g + 1) (hat I (g + 1) I.amalgam.label)
        (hat I (g + 1) I.amalgam.label (StageType.faceCell I.restrictFace_right t)) := rfl
  by_cases hg : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_right t) ≤ g + 1
  · rw [hat_of_le hg, StageType.label_faceCell] at hval
    by_cases hb : I.right.label t = ⊥
    · left
      rw [donorMax, hfeq, hval, hb, orbitMap_bot]
    · right
      exact ⟨t, htop, hb, by rwa [StageType.grade_faceCell] at hg, by rw [donorMax, hfeq, hval]⟩
  · left
    rw [donorMax, hfeq, hval, hat_of_lt (not_le.mp hg), orbitMap_bot]

/-- **The cutoff cut of the actual profile lies in the grid at `g + 1`.** -/
theorem cutoffCut_sepHi_mem :
    cutoffCut (g + 1) (lowNAll I) (sepHi I g) ∈ grid (g + 1) (bound I) := by
  rcases donorMax_sepHi_cases (I := I) (g := g) with h | ⟨t, -, hb, -, h⟩
  · rw [cutoffCut, h, visibilityReplace_bot]
    exact bot_mem_grid _ _
  · rw [cutoffCut, h, visibilityReplace_orbitMap hb]
    refine gridPoint_mem_grid ((codeBlock_le _ _ _).trans ?_)
    have := keyRank_le_card (g + 1) (hat I (g + 1) I.amalgam.label) (I.right.label t)
    simp only [Fintype.card_fin] at this
    simp only [bound]
    omega

/-- **The cutoff cut of the actual profile lies below its cutoff**, when the lost top is coded. -/
theorem cutoffCut_sepHi_lt
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r) :
    cutoffCut (g + 1) (lowNAll I) (sepHi I g) < sepHi I g (Sum.inr ()) := by
  rcases donorMax_sepHi_cases (I := I) (g := g) with h | ⟨t, hne, hb, -, h⟩
  · rw [cutoffCut, h, visibilityReplace_bot, bot_lt_iff_ne_bot]
    change orbitMap _ _ ⊤ ≠ ⊥
    rw [Ne, orbitMap_eq_bot_iff]
    exact top_ne_bot
  · rw [cutoffCut, h, visibilityReplace_orbitMap hb, sepHi_cutoff]
    have hkey : IsKey (g + 1) (hat I (g + 1) I.amalgam.label) ⊤ :=
      ⟨StageType.faceCell I.restrictFace_left r, by
        rw [hat_of_le (lost_copy hs).2, (lost_copy hs).1]; exact top_ne_bot, by
        rw [hat_of_le (lost_copy hs).2, (lost_copy hs).1]⟩
    have hlt := codeBlock_lt_codeBlock hb hkey (by
      rw [visibilityReplace_top, lt_top_iff_ne_top, Ne, visibilityReplace_eq_top_iff]
      exact hne)
    exact lt_of_le_of_ne (gridPoint_le_gridPoint.mpr hlt.le)
      fun he ↦ absurd (gridPoint_le_gridPoint.mp he.ge) (not_le.mpr hlt)

/-- **The actual profile and its partner agree up to the cutoff cut**, on a seed of any arity: their
agreement height in the grid at `g + 1` is the cutoff cut, which lies in the grid and below the
cutoff (`ProfileTower.cutoffCut_sepHi_mem`, `ProfileTower.cutoffCut_sepHi_lt`). -/
theorem agreementHeight_sepHi_sepLo_eq_cutoffCut
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r) :
    agreementHeight (grid (g + 1) (bound I)) (sepHi I g) (sepLo I g) =
      cutoffCut (g + 1) (lowNAll I) (sepHi I g) := by
  have hG : (⊥ : Label.{u}) ∈ grid (g + 1) (bound I) := bot_mem_grid _ _
  have hlt := cutoffCut_sepHi_lt hs
  refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (le_agreementHeight cutoffCut_sepHi_mem fun f ↦ ?_)
  · have h := (agreementHeight_spec hG (sepHi I g) (sepLo I g)).2 (Sum.inr ())
    have h2 : sepLo I g (Sum.inr ()) = cutoffCut (g + 1) (lowNAll I) (sepHi I g) :=
      Function.update_self _ _ _
    rw [h2, min_eq_left hgt.le] at h
    exact (lt_min hlt hgt).ne' h
  · rcases f with d | z
    · rw [sepLo, Function.update_of_ne Sum.inl_ne_inr]
    · cases z
      rw [sepLo, Function.update_self, min_eq_right hlt.le, min_self]

/-- **The partner of the actual profile lies in the LOW catalogue.** -/
theorem sepLo_mem (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r)
    (htb : I.right.topGrade ≤ g + 1) : sepLo I g ∈ 𝒞 := by
  obtain ⟨hB, hcut, horb, -⟩ := mem_predCat.mp (sepHi_mem hs htb)
  have hcam : camal (sepLo I g) = camal (sepHi I g) :=
    funext fun _ ↦ Function.update_of_ne Sum.inl_ne_inr _ _
  refine mem_predCat.mpr ⟨fun f ↦ ?_, hcam ▸ hcut, by rw [hcam]; exact horb,
    isLowAt_sepHi_of hs htb (cutoffCut_sepHi_lt hs).le⟩
  rcases f with d | z
  · rw [sepLo, Function.update_of_ne Sum.inl_ne_inr]; exact hB _
  · rw [sepLo, Function.update_self]
    exact grid_subset_codeGrid _ _ cutoffCut_sepHi_mem

/-! ### The reading of the actual profile -/

/-- **The decoder reads the ceiling of the grid as `⊤`**: it reads the code of the lost top as
`⊤`, below the ceiling. -/
theorem sepDecoder_ceiling
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o r) :
    sepDecoder I g (gridPoint (g + 1) (bound I)) = ⊤ := by
  have h := upperDecoderAt_orbitCode (k := g + 1) (K := g + 2) (B := bound I)
    (w := hat I (g + 1) I.amalgam.label) (StageType.faceCell I.restrictFace_left r)
  rw [hat_of_le (lost_copy hs).2, (lost_copy hs).1] at h
  refine top_le_iff.mp (h ▸ isWitness_sepDecoder.monotone ?_)
  exact le_gridPoint_of_mem_codeGrid (code_mem_codeGrid _ _ _)

/-- **The decoder reads the cutoff cut below the stage**, at a stage that is zero or a limit. -/
theorem sepDecoder_cutoffCut_lt (hα : Order.IsSuccPrelimit α) :
    sepDecoder I g (cutoffCut (g + 1) (lowNAll I) (sepHi I g)) < α := by
  rcases donorMax_sepHi_cases (I := I) (g := g) with h | ⟨t, hne, -, hg, h⟩
  · rw [cutoffCut, h, visibilityReplace_bot, sepDecoder, upperDecoderAt_bot]
    exact WithBot.bot_lt_coe _
  · have hd : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_right t) ≤ g + 1 :=
      by rw [StageType.grade_faceCell]; exact hg
    have hcode : orbitMap (g + 1) (hat I (g + 1) I.amalgam.label) (I.right.label t) =
        orbitCode (g + 1) (hat I (g + 1) I.amalgam.label)
          (StageType.faceCell I.restrictFace_right t) := by
      rw [orbitCode_apply, hat_of_le hd, StageType.label_faceCell]
    rw [cutoffCut, h, hcode, isWitness_sepDecoder.visibilityReplace_comm _ (g + 1)
      (by rw [stepSuppressor_of_le le_rfl]; exact le_top) (g + 1) le_rfl, sepDecoder,
      upperDecoderAt_orbitCode, hat_of_le hd, StageType.label_faceCell,
      visibilityReplace_lt_iff hα]
    exact (I.right.atStage t).resolve_right hne

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowDisplayActual
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplaySeparator

/-!
# The actual labelling of the completed display

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the reading of the
display); semantic contract, items 3, 4 and 8.

Let `I` be the seed of a LOW family at `K = g + 1 ≤ m`, `L` a good level at `g` whose LOW layer is
a good level, and `N` the level at the grade `m` above it.  When every glued label of grade in
`(K, m]` is `⊥` (no condition when `K = m`), the reading of the completed display holds
(`ProfileTower.lowReading_of_bot`, compiled in this repository), so the converse of
`ProfileTower.LowReading.face_label_eq_bot` holds: for the completed display, the reading holds
exactly when the two faces are `⊥` above `K`.

**The actual labels** (`ProfileTower.actualLabels`).  At the cells of `N` of grade at most `K`,
the upper decoder of the glued labels (`ProfileTower.sepDecoder`) applied to the row of the
controller `u` of the actual profile (`ProfileTower.sepHi`); at the other old cells, the glued
labels; `⊥` elsewhere.  They are lawful (`ProfileTower.isLawful_actualLabels`): below `(univ, K)`
the decoded row of `u` is lawful (consistency, and the decoder is a witness bounded by `K`); with
`⊥` above `K` it is lawful below `(univ, m)` (`CellScheme.Rows.isLawfulBelow_extendAbove`), and it
agrees there with the actual labels by the hypothesis on the glued labels; below the two coatoms
at `m + 1` they are the glued labels, lawful in the amalgam; the three pieces cover the level
(`ProfileTower.Lvl.Good.mem_below_cover`) and glue (`CellScheme.Rows.IsLawfulBelow.glue₃`).  The
decoded row reads the old cells of grade at most `K` as the glued labels (the controller reads
them through the section of `L`, literal, at the code of the glued labels, which the decoder reads
back), the controller `u` as `⊤` (the ceiling of the grid, `ProfileTower.sepDecoder_ceiling`),
and the controller of the partner at the cutoff cut, below the stage
(`ProfileTower.sepDecoder_cutoffCut_lt`).

**The reading** (`ProfileTower.lowReading_of_bot`).  The actual labels extend through the top
layer (`Scheme.exists_isLawful_fieldLayer`) and are reduced to the stage, which keeps the glued
labels, the `⊤` at `u`, and the label of the partner's controller, below the stage.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The glued labels from the two faces -/

/-- **Every cell of the amalgam is a cell of one of the two faces.** -/
theorem exists_faceCell_left_or_right (d : Fin I.amalgam.card) :
    (∃ x, StageType.faceCell I.restrictFace_left x = d) ∨
      ∃ x, StageType.faceCell I.restrictFace_right x = d := by
  rcases I.scope_subset_or (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m)) (by simp)
    (by simp) Seed.last_ne_castSucc d with h | h
  · refine .inl (I.amalgam.toScheme.exists_faceCell_eq
      (StageType.comap_toScheme_of_restrictFace I.restrictFace_left)
      (Scheme.mem_visibleCells.mpr fun y hy ↦ ?_))
    obtain ⟨a, -, rfl⟩ := mem_map.mp (Coatom.univ_map_left.symm ▸ h hy :
      y ∈ univ.map (Coatom.left m))
    exact ⟨a, rfl⟩
  · refine .inr (I.amalgam.toScheme.exists_faceCell_eq
      (StageType.comap_toScheme_of_restrictFace I.restrictFace_right)
      (Scheme.mem_visibleCells.mpr fun y hy ↦ ?_))
    obtain ⟨a, -, rfl⟩ := mem_map.mp (Coatom.univ_map_right.symm ▸ h hy :
      y ∈ univ.map (Coatom.right m))
    exact ⟨a, rfl⟩

/-- **The glued labels are `⊥` in a range of grades when the two faces are.** -/
theorem amalgam_label_eq_bot {K M : ℕ}
    (hl : ∀ x, K < I.left.toCellScheme.grade x → I.left.toCellScheme.grade x ≤ M →
      I.left.label x = ⊥)
    (hr : ∀ x, K < I.right.toCellScheme.grade x → I.right.toCellScheme.grade x ≤ M →
      I.right.label x = ⊥) (d : Fin I.amalgam.card) (hK : K < I.amalgam.toCellScheme.grade d)
    (hM : I.amalgam.toCellScheme.grade d ≤ M) : I.amalgam.label d = ⊥ := by
  rcases exists_faceCell_left_or_right d with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [StageType.grade_faceCell] at hK hM
    rw [StageType.label_faceCell]
    exact hl x hK hM
  · rw [StageType.grade_faceCell] at hK hM
    rw [StageType.label_faceCell]
    exact hr x hK hM

/-! ### The actual labels of the level at `m` -/

section Actual

variable (θ : Label.{u} → Label.{u}) (G : ℕ) (N : Lvl I m) (u : Fin N.S.card)

open Classical in
/-- The **decoded labels** of the level `N` at the grade `m` for a cell `u` of grade `G` and a map
`θ`: the image under `θ` of the row of `u` at the cells of grade at most `G`, the glued labels at
the other old cells, `⊥` elsewhere. -/
noncomputable def decodedLabels : Fin N.S.card → Label.{u} := fun z ↦
  if N.S.toCellScheme.grade z ≤ G then θ (N.S.rowAt u z)
  else Function.extend N.embed I.amalgam.label (fun _ ↦ ⊥) z

variable {θ G N u}

theorem decodedLabels_of_le {z : Fin N.S.card} (hz : N.S.toCellScheme.grade z ≤ G) :
    decodedLabels θ G N u z = θ (N.S.rowAt u z) := ite_eq_left hz

/-- **The decoded labels are the glued labels at the old cells**, when the decoded row reads the
old cells of grade at most `G` as the glued labels. -/
theorem decodedLabels_embed (hN : N.Good)
    (hold : ∀ d, I.amalgam.toCellScheme.grade d ≤ G →
      θ (N.S.rowAt u (N.embed d)) = I.amalgam.label d) (d : Fin I.amalgam.card) :
    decodedLabels θ G N u (N.embed d) = I.amalgam.label d := by
  have hgr := hN.lowerEmb.grade_eq d
  by_cases hd : I.amalgam.toCellScheme.grade d ≤ G
  · rw [decodedLabels_of_le (hgr ▸ hd), hold d hd]
  · rw [decodedLabels, ite_eq_right (by rw [hgr]; exact hd)]
    exact N.embed.injective.extend_apply _ _ d

/-- **The decoded labels are lawful**, for a witness `θ` bounded by `G` reflecting `⊥` and a cell
`u` of graded index `(univ, G)`, when the glued labels of grade in `(G, m]` are `⊥` and the decoded
row reads the old cells of grade at most `G` as the glued labels. -/
theorem isLawful_decodedLabels (hN : N.Good) (hθ : IsWitness (stepSuppressor G) θ)
    (hθb : ∀ x, θ x = ⊥ → x = ⊥)
    (hu : N.S.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), G))
    (hold : ∀ d, I.amalgam.toCellScheme.grade d ≤ G →
      θ (N.S.rowAt u (N.embed d)) = I.amalgam.label d)
    (hbot : ∀ d, G < I.amalgam.toCellScheme.grade d → I.amalgam.toCellScheme.grade d ≤ m →
      I.amalgam.label d = ⊥) :
    N.S.rows.IsLawful (decodedLabels θ G N u) := by
  classical
  -- below `(univ, G)`: the decoded row
  have hK : N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), G)
      (fun d ↦ θ (N.S.rowAt u d)) :=
    (Scheme.isLawfulBelow_rowAt hN.consistent hu).map_of_apply_eq_bot (fun z ↦ z.2.2) hθ
      fun _ ↦ hθb _
  -- below `(univ, m)`: `⊥` above `G`
  have hm : N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), m)
      (fun d ↦ decodedLabels θ G N u d) := by
    have h1 := Rows.isLawfulBelow_extendAbove (K := m)
      (w := fun d ↦ θ (N.S.rowAt u d)) hK
    refine (Rows.isLawfulBelow_congr (w := fun d ↦ if N.S.toCellScheme.grade d ≤ G then
      θ (N.S.rowAt u d) else ⊥) (w' := decodedLabels θ G N u) fun z hz ↦ ?_).mp h1
    by_cases hzg : N.S.toCellScheme.grade z ≤ G
    · rw [ite_eq_left hzg, decodedLabels_of_le hzg]
    · rw [ite_eq_right hzg, decodedLabels, ite_eq_right hzg]
      by_cases hzr : ∃ d, N.embed d = z
      · obtain ⟨d, rfl⟩ := hzr
        rw [N.embed.injective.extend_apply]
        have hgr := hN.lowerEmb.grade_eq d
        exact (hbot d (by rw [← hgr]; omega) (by rw [← hgr]; exact hz.2)).symm
      · exact (Function.extend_apply' I.amalgam.label (fun _ ↦ ⊥) z hzr).symm
  -- below the two coatoms at `m + 1`: the glued labels
  have hcoat (x : Fin (m + 2)) : N.S.rows.IsLawfulBelow (univ.erase x, m + 1)
      (fun d ↦ decodedLabels θ G N u d) :=
    (hN.isLawfulBelow_old_iff (X := (univ.erase x, m + 1)) (Seed.ne_univ_erase x)).mpr
      ((Rows.isLawfulBelow_congr fun d _ ↦ (decodedLabels_embed hN hold d).symm).mp
        (I.amalgam.isLawful.isLawfulBelow _))
  have hall (z : Fin N.S.card) :
      z ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 1) := by
    refine ⟨subset_univ _, ?_⟩
    rcases N.inv z with h | h
    · change N.S.toCellScheme.grade z ≤ m + 1; omega
    · obtain ⟨d, rfl⟩ := hN.mem_range z h
      change N.S.toCellScheme.grade (N.embed d) ≤ m + 1
      rw [hN.lowerEmb.grade_eq]
      exact Nat.lt_succ_iff.mp (I.grade_lt d)
  have hglue := Rows.IsLawfulBelow.glue₃ (hcoat (Fin.last (m + 1))) hm
    (hcoat (Fin.castSucc (Fin.last m))) (Y := ((univ : Finset (Fin (m + 2))), m + 1))
    fun d _ ↦ hN.mem_below_cover (x := Fin.last (m + 1)) (y := Fin.castSucc (Fin.last m))
      (by simp) (by simp) Seed.last_ne_castSucc d (hall d)
  exact hglue.isLawful hall

/-- The **actual labels** of the level `N` at the grade `m` for a cell `u` of grade `g + 1`: the
decoded labels for the upper decoder of the glued labels at `g + 1`. -/
noncomputable abbrev actualLabels (g : ℕ) (N' : Lvl I m) (u' : Fin N'.S.card) :
    Fin N'.S.card → Label.{u} :=
  decodedLabels (sepDecoder I g) (g + 1) N' u'

variable {g : ℕ}

theorem actualLabels_of_le {z : Fin N.S.card} (hz : N.S.toCellScheme.grade z ≤ g + 1) :
    actualLabels g N u z = sepDecoder I g (N.S.rowAt u z) := decodedLabels_of_le hz

theorem actualLabels_embed (hN : N.Good)
    (hold : ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      sepDecoder I g (N.S.rowAt u (N.embed d)) = I.amalgam.label d) (d : Fin I.amalgam.card) :
    actualLabels g N u (N.embed d) = I.amalgam.label d :=
  decodedLabels_embed hN hold d

/-- **The actual labels are lawful**, when the glued labels of grade in `(g + 1, m]` are `⊥` and
the decoded row reads the old cells of grade at most `g + 1` as the glued labels. -/
theorem isLawful_actualLabels (hN : N.Good)
    (hu : N.S.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1))
    (hold : ∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      sepDecoder I g (N.S.rowAt u (N.embed d)) = I.amalgam.label d)
    (hbot : ∀ d, g + 1 < I.amalgam.toCellScheme.grade d → I.amalgam.toCellScheme.grade d ≤ m →
      I.amalgam.label d = ⊥) :
    N.S.rows.IsLawful (actualLabels g N u) :=
  isLawful_decodedLabels hN isWitness_sepDecoder (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot) hu
    hold hbot

end Actual

end VaughtConjecture.ProfileTower

/-! ### The reading of the completed display -/

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {g j : ℕ} {I : Seed.{u} α (g + 1 + j)} {o r : Fin I.left.card}
  {L : Lvl I g}

local notation "𝒜" => lowPred (g + 1) (lowN I (g + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

/-- **The actual profile and its partner agree up to the cutoff cut**: their agreement height in
the grid at `g + 1` is the cutoff cut (`ProfileTower.agreementHeight_sepHi_sepLo_eq_cutoffCut` on
the seed of `g + 1 + j + 2` points). -/
theorem agreementHeight_sepHi_sepLo
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last (g + 1 + j)) o r) :
    agreementHeight (grid (g + 1) (bound I)) (sepHi I g) (sepLo I g) =
      cutoffCut (g + 1) (lowNAll I) (sepHi I g) :=
  agreementHeight_sepHi_sepLo_eq_cutoffCut hs

/-- **The reading of the completed display holds when the glued labels above `K` are `⊥`**:
at a stage that is zero or a limit, for the seed of a LOW family at `K = g + 1` (the private
context a source-gap context of grade `K`, the donor of top grade at most `K`), over every good
level at `g` whose LOW layer is a good level, when every glued label of grade in `(K, m]` is `⊥`.
The controllers of the actual profile (`ProfileTower.sepHi`) and its partner
(`ProfileTower.sepLo`) are the separator; the labels are the actual labels
(`ProfileTower.actualLabels`), extended through the top layer and reduced to the stage. -/
theorem lowReading_of_bot (hα : Order.IsSuccPrelimit α)
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last (g + 1 + j)) o r)
    (htb : I.right.topGrade ≤ g + 1) (hL : L.Good) (hN : (L.catNext 𝒜).Good)
    (hbot : ∀ d, g + 1 < I.amalgam.toCellScheme.grade d →
      I.amalgam.toCellScheme.grade d ≤ g + 1 + j → I.amalgam.label d = ⊥) :
    LowReading o r L hL hN := by
  classical
  obtain ⟨ihi, hihi⟩ := exists_equivFin_eq (sepHi_mem (o := o) (r := r) hs htb)
  obtain ⟨ilo, hilo⟩ := exists_equivFin_eq (sepLo_mem (o := o) (r := r) hs htb)
  have hNg : ((L.catNext 𝒜).iter j).Good := hN.iter j le_rfl
  have hP := (L.catNext 𝒜).isGradePrefix_iter j
  have hgr (i) : ((L.catNext 𝒜).iter j).S.toCellScheme.grade
      ((L.catNext 𝒜).iterEmb j (Fin.natAdd L.S.card i)) = g + 1 :=
    (hP.lowerEmb.grade_eq _).trans (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
  have hu : ((L.catNext 𝒜).iter j).S.toCellScheme.gradedIndex
      ((L.catNext 𝒜).iterEmb j (Fin.natAdd L.S.card ihi)) =
        ((univ : Finset (Fin (g + 1 + j + 2))), g + 1) :=
    (hP.gradedIndex_eq _).trans (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _)
  have hold (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ g + 1) :
      sepDecoder I g (((L.catNext 𝒜).iter j).S.rowAt
        ((L.catNext 𝒜).iterEmb j (Fin.natAdd L.S.card ihi)) (((L.catNext 𝒜).iter j).embed d)) =
        I.amalgam.label d := by
    rw [Lvl.iter_embed, hP.rowAt_eq (Fin.natAdd L.S.card ihi) ((L.catNext 𝒜).embed d)]
    change sepDecoder I g ((L.catS _).rowAt (Fin.natAdd _ ihi) (Fin.castAdd _ (L.embed d))) = _
    rw [rowAt_catS_natAdd_castAdd ihi (by rw [hL.lowerEmb.grade_eq]; exact hd), hL.literal, hihi]
    change upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) I.amalgam.label)
      (orbitCode (g + 1) (hat I (g + 1) I.amalgam.label) d) = _
    rw [upperDecoderAt_orbitCode, hat_of_le hd]
  have hq₀ := isLawful_actualLabels hNg hu hold hbot
  obtain ⟨r₁, hr₁, hr₁q⟩ := Scheme.exists_isLawful_fieldLayer (S := ((L.catNext 𝒜).iter j).S)
    (k := g + 1 + j + 1) (hS := ((L.catNext 𝒜).iter j).not_le) hq₀
  refine ⟨Label.reduce α ∘ r₁, hr₁.reduce hα, fun d ↦ atStage_reduce α _, fun d ↦ ?_, ilo, ihi,
    ?_, ?_, ?_, ?_, ?_⟩
  · change Label.reduce α (r₁ (Fin.castAdd _ (((L.catNext 𝒜).iter j).embed d))) = _
    rw [hr₁q, actualLabels_embed hNg hold, (I.amalgam.atStage d).reduce_eq]
  · rw [hilo, hihi]; rfl
  · rw [hihi]; exact cutoffCut_sepHi_mem
  · rw [hihi]; exact cutoffCut_sepHi_lt hs
  · change Label.reduce α (r₁ (Fin.castAdd _ ((L.catNext 𝒜).iterEmb j (Fin.natAdd _ ilo)))) ≠ ⊤
    rw [hr₁q, actualLabels_of_le (hgr ilo).le,
      hP.rowAt_eq (Fin.natAdd L.S.card ihi) (Fin.natAdd L.S.card ilo),
      show (L.catNext 𝒜).S.rowAt (Fin.natAdd L.S.card ihi) (Fin.natAdd L.S.card ilo) = _ from
        rowAt_catS_natAdd_natAdd (L := L) ihi ilo, hihi, hilo,
      agreementHeight_sepHi_sepLo hs, reduce_of_lt (sepDecoder_cutoffCut_lt hα)]
    exact ne_top_of_lt (sepDecoder_cutoffCut_lt hα)
  · change Label.reduce α (r₁ (Fin.castAdd _ ((L.catNext 𝒜).iterEmb j (Fin.natAdd _ ihi)))) = ⊤
    rw [hr₁q, actualLabels_of_le (hgr ihi).le,
      hP.rowAt_eq (Fin.natAdd L.S.card ihi) (Fin.natAdd L.S.card ihi),
      show (L.catNext 𝒜).S.rowAt (Fin.natAdd L.S.card ihi) (Fin.natAdd L.S.card ihi) = _ from
        rowAt_catS_natAdd_natAdd (L := L) ihi ihi, hihi,
      agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx),
      sepDecoder_ceiling hs, reduce_top]

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowPaddingObstruction
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayActual
-- import VaughtConjecture.Extension.AdmittedLift

/-!
# Two designs of the padding that fail

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

Over the canonical levels the separator `hi` labelled `⊤` forces `⊥` at every cell of grade in
`(K, m]` (`ProfileTower.lowDisplay_label_eq_bot`): every cell of full scope above `K` reads `hi`
through a section of the catalogue layer read at the cutoff `⊥`.  A **padding** is a display in
which the cells of full scope above `K` read `hi` above `⊥`, so that the labels of the two faces
above `K`, which availability puts below the labels of cells of full scope, survive.  This file
records two designs that fail, with the lemma that fails.

**A cutoff read off the amalgam profile, capped-continuously**
(`Label.cutoff_le_donorMax_of_min_eq`, compiled in this repository).  Let the section of the
catalogue layer read the controllers at the profile `P` with a cutoff `β P`.
Lawfulness of the section at `P` needs the profile with the cutoff `β P` to be LOW; capped
agreement of the section needs `β` to agree capped at every cap
where the profiles do.  Then, at a profile `a` whose donor maximum is below a cap `h`, if a profile
`a'` agreeing with `a` capped at `h` is LOW and has a donor top below its frontier, the cutoff of
`a` is at most its donor maximum: `a'` is active with the same donor maximum, and the LOW clause
fails at the top.  The reading of `hi` at the actual profile needs the cutoff above the cutoff cut,
hence above the donor maximum; so such a cutoff function can read `hi` above `⊥` only when no
profile capped-equal to the actual one at a cap above its donor maximum has a donor top below its
frontier (`ProfileTower.cutoff_le_donorMax_of_capped`).

**A sub-catalogue at a positive constant cutoff** (`ProfileTower.not_botLiftProvisionIn_of_forall`,
`ProfileTower.not_botLiftProvisionIn_lowConst`, compiled in this repository).  Restricting the
layers above `K` to the profiles that are LOW at a fixed positive cutoff (so that the section read
at that cutoff is lawful at every profile with a cell) breaks the lift provision at the cap `⊥`
from the donor coatom: the labelling `⊥` below the donor coatom has no completion in the
sub-catalogue, since a profile `⊥` on every donor cell is active at a positive cutoff and its donor
tops are below it.  More generally, no sub-catalogue all of whose profiles are positive somewhere
below a coatom has the provision at `⊥` from that coatom.

So, under the premises of these theorems, a capped-continuous cutoff chosen from the profile reads
`hi` above `⊥` only at a profile with no capped-equal LOW profile having a donor top below its
frontier, and a restriction of the layers above `K` to the profiles LOW at a positive constant
cutoff loses the provision at `⊥` from a coatom below which lie every proper donor field and some
donor top.  Neither theorem gives such a profile or such a coatom in general, so they do not
show that every padding with a cutoff read off the profile fails; they show where these two designs
fail.  The padded construction of [AFK26] carries the cutoff as a field of every profile
above `K` (states: donor labels, private labels, cutoff), with one cell per LOW state at every
grade; `VaughtConjecture.Continuation.LowPaddingLevel` takes the cutoff from the owner instead,
which keeps the profiles `⊥` below the donor coatom.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

open Finset

variable {X : Type*} {K : ℕ} {N : Finset X} {T : Set X} {o r β : X}

/-- **A capped-continuous LOW cutoff is at most the donor maximum** at a profile `a` whose donor
maximum is below a cap `h`, when a LOW profile `a'` agreeing with `a` capped at `h` (cutoff
included) has a donor top below its frontier. -/
theorem cutoff_le_donorMax_of_min_eq {a a' : X → Label.{u}} {h : Label.{u}}
    (hag : ∀ f, min (a' f) h = min (a f) h) (hdm : donorMax N a < h)
    (hlow : IsLowAt K N T o r β a') {x : X} (hx : x ∈ T) (hxa : a' x < frontier K o r a') :
    a β ≤ donorMax N a := by
  by_contra hlt
  rw [not_le] at hlt
  have hN : ∀ f ∈ N, a' f = a f := fun f hf ↦ by
    have hfh : a f < h := (le_donorMax hf).trans_lt hdm
    have h1 := hag f
    rw [min_eq_left hfh.le] at h1
    rcases le_or_gt h (a' f) with h2 | h2
    · rw [min_eq_right h2] at h1
      exact absurd h1 (ne_of_gt hfh)
    · rwa [min_eq_left h2.le] at h1
  have hdm' : donorMax N a' = donorMax N a := donorMax_congr hN
  have hβ : donorMax N a < a' β := by
    have h1 := hag β
    have h2 : donorMax N a < min (a β) h := lt_min hlt hdm
    rw [← h1] at h2
    exact h2.trans_le (min_le_left _ _)
  have := hlow (hdm' ▸ hβ) x hx
  exact absurd ((le_max_right _ _).trans this) (not_le.mpr hxa)

end VaughtConjecture.Label

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### A cutoff read off the amalgam profile -/

/-- **A capped-continuous cutoff on amalgam profiles, LOW at the profiles where its section is
lawful, is at most the donor maximum** at every profile `P` with donor maximum below a cap `h` that
agrees capped at `h` with such a profile `P'` having a donor top below its frontier. -/
theorem cutoff_le_donorMax_of_capped {K : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
    {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} (β : Prof I → Label.{u})
    {P P' : Prof I} {h : Label.{u}} (hag : ∀ d, min (P' d) h = min (P d) h)
    (hβ : min (β P') h = min (β P) h)
    (hdm : donorMax N (withCut P (β P)) < h)
    (hlow : lowPred K N T o r (withCut P' (β P')))
    {x : Fin I.amalgam.card ⊕ Unit} (hx : x ∈ T)
    (hxa : withCut P' (β P') x < frontier K (Sum.inl o) (Sum.inl r) (withCut P' (β P'))) :
    β P ≤ donorMax N (withCut P (β P)) :=
  cutoff_le_donorMax_of_min_eq (a := withCut P (β P)) (a' := withCut P' (β P'))
    (fun f ↦ by rcases f with d | z; exacts [hag d, hβ]) hdm hlow hx hxa

/-! ### A sub-catalogue at a positive constant cutoff -/

/-- **A sub-catalogue all of whose profiles are positive somewhere below a coatom has no lift
provision at `⊥` from that coatom**: the labelling `⊥` below the coatom has no completion with its
code in the sub-catalogue. -/
theorem not_botLiftProvisionIn_of_forall {C : Finset (Prof I)} {k : ℕ} {x : Fin (m + 2)}
    (hC : ∀ R ∈ C, ∃ z ∈ I.amalgam.toCellScheme.below (univ.erase x, k), R z ≠ ⊥) :
    ¬ BotLiftProvisionIn C k x := by
  intro h
  obtain ⟨W, -, hWf, hWC⟩ := h (fun _ ↦ ⊥) (Rows.isLawfulBelow_const_bot _)
  obtain ⟨z, hz, hne⟩ := hC _ hWC
  apply hne
  rw [orbitCode_eq_bot_iff, hat_of_le hz.2]
  exact hWf z hz

open Classical in
/-- The **sub-catalogue at a constant cutoff** `β` at the grade `k`: the profiles of the catalogue
whose profile with the cutoff `β` satisfies the LOW clause. -/
noncomputable def lowConstCat (k K : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) (β : Label.{u}) :
    Finset (Prof I) :=
  (cat I k).filter fun R ↦ lowPred K N T o r (withCut R β)

/-- **A sub-catalogue at a positive constant cutoff has no lift provision at `⊥` from a coatom
below which lie every proper donor field and some donor top**: a profile `⊥` below the coatom is
active at the cutoff, with that donor top below it. -/
theorem not_botLiftProvisionIn_lowConst {k K : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
    {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {β : Label.{u}}
    (hβ : β ≠ ⊥) {x : Fin (m + 2)}
    (hN : ∀ f ∈ N, ∃ z ∈ I.amalgam.toCellScheme.below (univ.erase x, k), f = Sum.inl z)
    {z₀ : Fin I.amalgam.card} (hz₀ : Sum.inl z₀ ∈ T)
    (hz₀b : z₀ ∈ I.amalgam.toCellScheme.below (univ.erase x, k)) :
    ¬ BotLiftProvisionIn (lowConstCat k K N T o r β) k x := by
  classical
  refine not_botLiftProvisionIn_of_forall fun R hR ↦ ?_
  by_contra hall
  push Not at hall
  have hlow := (Finset.mem_filter.mp hR).2
  have hdm : donorMax N (withCut R β) = ⊥ := by
    refine le_bot_iff.mp (Finset.sup_le fun f hf ↦ ?_)
    obtain ⟨z, hz, rfl⟩ := hN f hf
    exact (hall z hz).le
  have h := hlow (by rw [hdm]; exact bot_lt_iff_ne_bot.mpr hβ) _ hz₀
  have h' : withCut R β (Sum.inl z₀) = ⊥ := hall z₀ hz₀b
  rw [h'] at h
  exact hβ (le_bot_iff.mp ((le_max_left _ _).trans h))

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowPaddingLevel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowPaddingObstruction
-- import VaughtConjecture.Extension.AdmittedCompletion

/-!
# The padded catalogue layer: the controllers read at the owner's cutoff

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

The section of the catalogue layer over the canonical levels reads the controllers at the code of
a profile with the cutoff `⊥` (`ProfileTower.Lvl.catσ`), so every cell of full scope above `K`
reads a controller of positive cutoff as `⊥` (`ProfileTower.lowDisplay_label_eq_bot`).  The
**padded section** (`ProfileTower.Lvl.padσ`) reads them at the code `c` of the profile with the
cutoff `c o`, the code of the owner (`ProfileTower.padCut`): a field of the profile, so capped
agreement of profiles is capped agreement of the padded codes, cutoff included, and the section
agrees capped as before.  At the actual profile the owner is `⊤` and the padded code is the
profile of a controller read at the ceiling of the grid; the padded section reads it above the
owner's label (`VaughtConjecture.Continuation.LowPaddingTower`).

**The padded level** (`ProfileTower.Lvl.padNext`).  The catalogue layer of a predicate `A` (the
same scheme as `ProfileTower.Lvl.catNext`) with the padded section.  Its section at `P` is lawful
when the padded code of `P` satisfies `A`; so it is a level good relative to a family `D`
(`ProfileTower.Lvl.GoodOn`) whose catalogue at `g + 1` has padded codes in `A`
(`ProfileTower.Lvl.Good.padNext`, compiled in this repository).  Every field other than lawfulness
is that of the catalogue layer: consistency, the lift from the two coatoms at `g + 1` and the cell
at `(univ, g + 1)` are statements about the scheme; literal, in the code grid, capped agreement and
readable are proved as for `ProfileTower.Lvl.Good.catNext` with the cutoff `c o` in place of `⊥`.

**The owner-LOW catalogues** (`ProfileTower.ownLow`, `ProfileTower.ownCat`).  A profile `w` is
**owner-LOW** when `w` with the cutoff `w o` satisfies the LOW clause: if the donor maximum is below
the owner, every donor top is at least the owner (`ProfileTower.ownLow_iff`; the frontier is at most
the owner).  The owner-LOW catalogue at `k` is `rowCat ownLow k`.  Owner-LOW profiles are kept by
every monotone map fixing `⊥` applied at the designated fields (`ProfileTower.ownLow_of_map`), so
the catalogues satisfy the downward clause from `K` on (`ProfileTower.code_mem_ownCat`), the glued
labelling is owner-LOW (its owner and donor tops are `⊤`), and so is its code at every grade
`≥ K` (`ProfileTower.code_label_mem_ownCat`).  The profiles `⊥` below the donor coatom stay
(the owner may be lowered to `⊥`), which the sub-catalogue at a constant positive cutoff loses
(`ProfileTower.not_botLiftProvisionIn_lowConst`).

**Scope.**  The levels above `K` on the owner-LOW catalogues are levels on a family of catalogues
(`ProfileTower.Lvl.GoodOn.nextOn`), so their lifts are the lift provisions for the owner-LOW
catalogues at each grade above `K` (`ProfileTower.BotLiftProvisionIn`,
`ProfileTower.CapLiftProvisionIn`), not proved here.  They ask more than the LOW step of a state
tower (sections indexed by profiles with a free cutoff field, [AFK26]): the cutoff is tied to
the owner, so at a positive cap the donor tops must reach the owner and not only the frontier, and
at the cap `⊥` from the donor coatom the owner must fall to the donor maximum or to the least donor
top, which fails when availability holds the owner above a donor top of the common face.  The
padded section is the base of either tower: it reads the controllers through a field of the
profile, so it agrees capped with no condition on the cutoff.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- The **padded code** of a profile `c`: `c` with the cutoff `c o`, the value at the owner. -/
abbrev padCut (o : Fin I.amalgam.card) (c : Prof I) : CProf I := withCut c (c o)

/-! ### The padded section -/

section Pad

variable {g : ℕ} {L : Lvl I g} {A : CProf I → Prop} {o : Fin I.amalgam.card}

local notation "𝒞" => predCat I (g + 1) A

variable (A o) in
/-- The **padded section** of the catalogue layer: at the cells of grade at most `g + 1`, the row
labelling of the padded code of the profile, read by the upper decoder of its splice; above, the
section of the level. -/
noncomputable def Lvl.padσ (L : Lvl I g) (P : Prof I) :
    Fin (L.S.card + (predCat I (g + 1) A).card) → Label.{u} := fun z ↦
  if (L.S.appendFullCellsScheme (g + 1) (predCat I (g + 1) A).card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.Φcat (predCat I (g + 1) A) (padCut o (code (g + 1) P)) z)
  else Fin.append (L.σ P) (fun _ ↦ ⊥) z

variable (A o) in
/-- **The padded level**: the catalogue layer of `A` with the padded section, at `g + 1`. -/
noncomputable def Lvl.padNext (L : Lvl I g) : Lvl I (g + 1) where
  S := L.catS (predCat I (g + 1) A)
  σ := L.padσ A o
  embed := L.embed.trans (Fin.castAddOrderEmb _)
  inv := (L.catNext A).inv

theorem Lvl.padσ_of_le {P : Prof I} {z : Fin (L.S.card + (𝒞).card)}
    (hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1) :
    L.padσ A o P z = upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
      (L.Φcat 𝒞 (padCut o (code (g + 1) P)) z) := by
  unfold Lvl.padσ; exact ite_eq_left hz

theorem Lvl.Good.padσ_old_of_lt (hL : L.Good) {P : Prof I} {d : Fin I.amalgam.card}
    (hd : ¬ (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade
      (Fin.castAdd _ (L.embed d)) ≤ g + 1) :
    L.padσ A o P (Fin.castAdd _ (L.embed d)) = P d := by
  unfold Lvl.padσ
  rw [ite_eq_right hd, Fin.append_left, hL.literal]

/-- The padded code of a profile lies in the code grid. -/
theorem padCut_code_mem_codeGrid (P : Prof I) (f : Fin I.amalgam.card ⊕ Unit) :
    padCut o (code (g + 1) P) f ∈ codeGrid (g + 1) (bound I) := by
  rcases f with d | z
  · exact code_mem_codeGrid _ _ _
  · exact code_mem_codeGrid _ _ _

/-- **The padded code of a profile of a sub-catalogue with padded codes in `A` lies in the
catalogue of `A`.** -/
theorem padCut_mem_predCat {c : Prof I} (hc : c ∈ cat I (g + 1)) (hA : A (padCut o c)) :
    padCut o c ∈ 𝒞 :=
  mem_predCat.mpr ⟨fun f ↦ by
    rcases f with d | z
    exacts [mem_codeGrid_of_mem_cat hc d, mem_codeGrid_of_mem_cat hc o],
    (mem_cat.mp hc).1, (mem_cat.mp hc).2, hA⟩

/-- **The padded level is a level good relative to `D`**, over a good level, when `A` holds with
the cutoff `⊥`, the catalogue layer lifts from the two coatoms at `g + 1`, and the profiles of
`D (g + 1)` are profiles of the catalogue with padded codes in `A`. -/
theorem Lvl.Good.padNext (hL : L.Good) (hgm : g + 1 ≤ m) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hlift : ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
        (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩)
    {D : ℕ → Finset (Prof I)} (hD : D (g + 1) ⊆ cat I (g + 1))
    (hA : ∀ c ∈ D (g + 1), A (padCut o c)) : (L.padNext A o).GoodOn D := by
  have hN := hL.catNext hgm hA0 hlift
  refine
    { lowerEmb := hN.lowerEmb
      scope_embed := hN.scope_embed
      comap_rows := hN.comap_rows
      mem_range := hN.mem_range
      faces := hN.faces
      wf := hN.wf
      coded := hN.coded
      consistent := hN.consistent
      lawful := fun P _ hPD ↦ ?_
      mem := fun P hP z ↦ ?_
      literal := fun P d ↦ ?_
      capAgree := fun P P' hP h hh hs hag z ↦ ?_
      readable := fun Q hQ hQB z ↦ ?_
      lift := hN.lift
      complete := hN.complete }
  · -- lawful
    have hc := hD hPD
    have hQ := padCut_mem_predCat hc (hA _ hPD)
    have h := (hL.isLawfulBelow_Φcat hQ (fun f ↦ (mem_predCat.mp hQ).1 f)
      (mem_cat.mp hc).1).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := hat I (g + 1) P) (B := bound I) (K := g + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    refine (Rows.isLawfulBelow_congr (R := (L.catS 𝒞).rows)
      (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (L.Φcat 𝒞 (padCut o (code (g + 1) P)) z)) (w' := L.padσ A o P) fun z hz ↦ ?_).mp h
    exact (L.padσ_of_le hz.2).symm
  · -- mem
    change L.padσ A o P z ∈ _
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.padσ_of_le hz]
      exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hat_mem_codeGrid hP)
        (hL.Φcat_mem_codeGrid (padCut_code_mem_codeGrid _) z)
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.padσ_old_of_lt hz]
      exact hP d
  · -- literal
    change L.padσ A o P (Fin.castAdd _ (L.embed d)) = P d
    by_cases hd : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade
        (Fin.castAdd _ (L.embed d)) ≤ g + 1
    · rw [L.padσ_of_le hd, Lvl.Φcat_castAdd, hL.literal]
      change upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (code (g + 1) P d) = P d
      rw [upperDecoderAt_orbitCode, hat_of_le]
      rw [Scheme.appendFullCellsScheme_grade_castAdd, hL.lowerEmb.grade_eq] at hd
      exact hd
    · exact hL.padσ_old_of_lt hd
  · -- capAgree
    change min (L.padσ A o P z) h = min (L.padσ A o P' z) h
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.padσ_of_le hz, L.padσ_of_le hz]
      refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
        (fun d ↦ le_gridPoint_of_mem_codeGrid (hat_mem_codeGrid hP d)) (min_hat_eq hag)
        (fun c ↦ L.Φcat 𝒞 (padCut o c)) (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
      have hcB (d : Fin I.amalgam.card) : c d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc d)
      have hcB' (d : Fin I.amalgam.card) : c' d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc' d)
      induction z using Fin.addCases with
      | left e =>
        rw [Lvl.Φcat_castAdd, Lvl.Φcat_castAdd]
        exact hL.capAgree c c' hcB Γ hΓv hΓs hcc e
      | right i =>
        rw [Lvl.Φcat_natAdd, Lvl.Φcat_natAdd]
        refine min_agreementHeight_eq_of_isShort hΓv hΓs (fun f ↦ ?_) (fun f ↦ ?_) _
        · rcases f with d | z
          exacts [⟨hcB d, hcB' d⟩, ⟨hcB o, hcB' o⟩]
        · rcases f with d | z
          exacts [hcc d, hcc o]
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.padσ_old_of_lt hz, hL.padσ_old_of_lt hz]
      exact hag d
  · -- readable
    change IsReadableAt (g + 1 + 1) Q (L.padσ A o Q z)
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.padσ_of_le hz]
      refine isReadableAt_upperDecoderAt_of_mem hQ (by omega) (hat_mem_codeGrid hQB)
        (fun d ↦ ?_) (hL.Φcat_mem_codeGrid (padCut_code_mem_codeGrid _) z)
      by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
      · rw [hat_of_le hd]; exact isReadableAt_apply Q d
      · rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.padσ_old_of_lt hz]
      exact isReadableAt_apply Q d

end Pad

/-! ### The owner-LOW catalogues -/

section Own

variable (K : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit)) (T : Set (Fin I.amalgam.card ⊕ Unit))
  (o r : Fin I.amalgam.card)

/-- A profile is **owner-LOW** when its padded code satisfies the LOW clause. -/
def ownLow (w : Prof I) : Prop := lowPred K N T o r (padCut o w)

/-- The **owner-LOW catalogue** at the grade `k`. -/
noncomputable abbrev ownCat (k : ℕ) : Finset (Prof I) := rowCat (ownLow K N T o r) k

variable {K N T o r}

/-- **Owner-LOW**: if the donor maximum is below the owner, every donor top is at least the
owner; the frontier is at most the owner. -/
theorem ownLow_iff {w : Prof I} : ownLow K N T o r w ↔
    (donorMax N (padCut o w) < w o → ∀ x ∈ T, w o ≤ padCut o w x) := by
  refine ⟨fun h hlt x hx ↦ (le_max_left _ _).trans (h hlt x hx), fun h hlt x hx ↦ ?_⟩
  exact max_le (h hlt x hx) ((min_le_left _ _).trans (h hlt x hx))

/-- **Owner-LOW profiles are kept by a monotone map fixing `⊥`** applied at the designated
fields. -/
theorem ownLow_of_map {w v : Prof I} {φ : Label.{u} → Label.{u}} (hφ : Monotone φ)
    (hφ0 : φ ⊥ = ⊥) (hN : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ v d = φ (w d))
    (hT : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ v d = φ (w d)) (ho : v o = φ (w o))
    (h : ownLow K N T o r w) : ownLow K N T o r v := by
  classical
  rw [ownLow_iff] at h ⊢
  intro hlt x hx
  have hdm : φ (donorMax N (padCut o w)) ≤ donorMax N (padCut o v) := by
    rcases N.eq_empty_or_nonempty with he | hne
    · rw [donorMax, donorMax, he, sup_empty, sup_empty, hφ0]
    obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_sup _ hne (padCut o w)
    obtain ⟨d, rfl, hd⟩ := hN f hf
    rw [donorMax, hfeq]
    exact (show φ (w d) = padCut o v (Sum.inl d) from hd.symm) ▸ le_sup hf
  have hlt' : donorMax N (padCut o w) < w o := by
    by_contra hge
    rw [not_lt] at hge
    exact absurd ((ho ▸ hφ hge).trans hdm) (not_le.mpr hlt)
  obtain ⟨d, rfl, hd⟩ := hT x hx
  change v o ≤ v d
  rw [ho, hd]
  exact hφ (h hlt' _ hx)

/-- Owner-LOW profiles agreeing at the designated fields. -/
theorem ownLow_congr {w v : Prof I} (hN : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ v d = w d)
    (hT : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ v d = w d) (ho : v o = w o)
    (h : ownLow K N T o r w) : ownLow K N T o r v :=
  ownLow_of_map (φ := id) monotone_id rfl hN hT ho h

/-- The designated fields have grade at most `K`. -/
def FieldsLE (K : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o : Fin I.amalgam.card) : Prop :=
  (∀ f ∈ N, ∃ d, f = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ K) ∧
    (∀ f ∈ T, ∃ d, f = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ K) ∧
    I.amalgam.toCellScheme.grade o ≤ K

/-- **A profile with an owner-LOW splice at a grade `j ≥ K` is owner-LOW**, and conversely. -/
theorem ownLow_hat_iff (hF : FieldsLE K N T o) {j : ℕ} (hj : K ≤ j) {w : Prof I} :
    ownLow K N T o r (hat I j w) ↔ ownLow K N T o r w := by
  have hN (v w : Prof I) (hvw : ∀ d, I.amalgam.toCellScheme.grade d ≤ K → v d = w d) :
      ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ v d = w d := fun f hf ↦ by
    obtain ⟨d, rfl, hd⟩ := hF.1 f hf
    exact ⟨d, rfl, hvw d hd⟩
  have hT (v w : Prof I) (hvw : ∀ d, I.amalgam.toCellScheme.grade d ≤ K → v d = w d) :
      ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ v d = w d := fun f hf ↦ by
    obtain ⟨d, rfl, hd⟩ := hF.2.1 f hf
    exact ⟨d, rfl, hvw d hd⟩
  have hhat : ∀ d, I.amalgam.toCellScheme.grade d ≤ K → hat I j w d = w d :=
    fun d hd ↦ hat_of_le (hd.trans hj)
  exact ⟨ownLow_congr (hN _ _ fun d hd ↦ (hhat d hd).symm) (hT _ _ fun d hd ↦ (hhat d hd).symm)
    (hhat o hF.2.2).symm, ownLow_congr (hN _ _ hhat) (hT _ _ hhat) (hhat o hF.2.2)⟩

/-- **The code of an owner-LOW profile at a grade `j ≥ K` is owner-LOW.** -/
theorem ownLow_code (hF : FieldsLE K N T o) {j : ℕ} (hj : K ≤ j) {w : Prof I}
    (h : ownLow K N T o r w) : ownLow K N T o r (code j w) := by
  have hw := (ownLow_hat_iff hF hj).mpr h
  have hφ (d : Fin I.amalgam.card) :
      code j w d = orbitMap j (hat I j w) (hat I j w d) := orbitCode_apply d
  refine ownLow_of_map (monotone_orbitMap j (hat I j w)) orbitMap_bot
    (fun f hf ↦ ?_) (fun f hf ↦ ?_) (hφ o) hw
  · obtain ⟨d, rfl, -⟩ := hF.1 f hf
    exact ⟨d, rfl, hφ d⟩
  · obtain ⟨d, rfl, -⟩ := hF.2.1 f hf
    exact ⟨d, rfl, hφ d⟩

/-- **The downward clause for the owner-LOW catalogues** from the grade `K`: the code at `j ≥ K`
of a profile of the owner-LOW catalogue at `j + 1` lies in the owner-LOW catalogue at `j`. -/
theorem code_mem_ownCat (hF : FieldsLE K N T o) {j : ℕ} (hj : K ≤ j) {R : Prof I}
    (hR : R ∈ ownCat K N T o r (j + 1)) : code j R ∈ ownCat K N T o r j := by
  obtain ⟨hRc, hRo⟩ := mem_rowCat.mp hR
  have h1 : ownLow K N T o r R := (ownLow_hat_iff hF (hj.trans (Nat.le_succ j))).mp hRo
  exact mem_rowCat.mpr ⟨code_mem_cat_of_mem_cat hRc,
    (ownLow_hat_iff hF hj).mpr (ownLow_code hF hj h1)⟩

/-- **A profile of the owner-LOW catalogue at a grade `j ≥ K` is owner-LOW.** -/
theorem ownLow_of_mem_ownCat (hF : FieldsLE K N T o) {j : ℕ} (hj : K ≤ j) {R : Prof I}
    (hR : R ∈ ownCat K N T o r j) : ownLow K N T o r R :=
  (ownLow_hat_iff hF hj).mp (mem_rowCat.mp hR).2

/-- **The code at a grade `j ≥ K` of an owner-LOW profile lawful on the cut lies in the owner-LOW
catalogue.** -/
theorem code_mem_ownCat_of (hF : FieldsLE K N T o) {j : ℕ} (hj : K ≤ j) {w : Prof I}
    (hw : IsCutLawful I j w) (h : ownLow K N T o r w) : code j w ∈ ownCat K N T o r j :=
  mem_rowCat.mpr ⟨code_mem_cat_of_isCutLawful hw, (ownLow_hat_iff hF hj).mpr (ownLow_code hF hj h)⟩

end Own

/-! ### The LOW designations of a seed -/

section Seed

variable {o r : Fin I.left.card}

/-- **The LOW designations of a seed have grade at most `K`**, when the private context is a
source-gap context of grade `K` and the donor has top grade at most `K`. -/
theorem fieldsLE_low {K : ℕ}
    (hs : I.left.IsSourceGapContextAt K Fin.castSuccEmb (Fin.last m) o r)
    (htb : I.right.topGrade ≤ K) :
    FieldsLE K (lowN I K) (lowT I) (StageType.faceCell I.restrictFace_left o) := by
  classical
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    exact ⟨_, rfl, by rw [StageType.grade_faceCell]; exact (mem_filter.mp ht).2.2⟩
  · obtain ⟨t, ht, rfl⟩ := hf
    exact ⟨_, rfl, by
      rw [StageType.grade_faceCell]; exact StageType.topGrade_le_iff.mp htb t ht⟩
  · rw [StageType.grade_faceCell, hs.grade_owner]

/-- **The glued labelling is owner-LOW**: its donor tops are `⊤`. -/
theorem ownLow_label {K : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
    {r' : Fin I.amalgam.card} :
    ownLow K N (lowT I) (StageType.faceCell I.restrictFace_left o) r'
      (fun d ↦ I.amalgam.label d) := by
  rw [ownLow_iff]
  intro _ x hx
  obtain ⟨t, ht, rfl⟩ := hx
  change _ ≤ I.amalgam.label (StageType.faceCell I.restrictFace_right t)
  rw [show I.amalgam.label (StageType.faceCell I.restrictFace_right t) = ⊤ from
    (StageType.label_faceCell _ t).trans ht]
  exact le_top

end Seed

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateLevel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowPaddingLevel

/-!
# Levels indexed by states

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the levels above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

A **state** is a profile with a cutoff (`ProfileTower.CProf`): the labels of the amalgam cells and
one more field, the cutoff, free of them.  Above the grade `K` of the controllers the
padding of [AFK26] indexes the sections by states: the section of a state reads every controller
through the cutoff of the state itself (`VaughtConjecture.Continuation.LowPaddingObstruction`
shows why a cutoff read off the amalgam profile cannot).

**State levels** (`ProfileTower.SLvl`).  A scheme, a section for every state, and the old cells.
**Good state levels** (`ProfileTower.SLvl.Good A`): the scheme fields of `ProfileTower.Lvl.Good`;
the section lawful at the states with amalgam part lawful on the cut that satisfy `A`, in the code
grid, literal at the old cells, agreeing capped at every cap self-visible and short where the
states agree capped (cutoff included), and readable at the states with the cutoff `⊥`.

**Forgetting the cutoff** (`ProfileTower.SLvl.forget`, `ProfileTower.SLvl.Good.forget`, compiled in
this repository).  The section of an amalgam profile is the section of the state with the cutoff
`⊥`.  When `A` holds with the cutoff `⊥`, a good state level is a good level, so the completion
below the full grade (`ProfileTower.Lvl.Good.completion`) and the reading of
`ProfileTower.ReadsActualOn` apply to it unchanged.  Conversely a good level is a good state level
reading the amalgam part (`ProfileTower.Lvl.Good.toS`).

**The next state level** (`ProfileTower.SLvl.next`, `ProfileTower.SLvl.Good.next`, compiled in this
repository).  Over a state level at the grade `g`, one cell of full scope and grade `g + 1` per
state of a finite set `C` of states; its row is the section of the state at the cells of the level
and the agreement heights with the states of `C`, cutoff included.  The section of the next state
level reads, at the cells of grade at most `g + 1`, the row of the **state code** of a state
(`ProfileTower.scode`: the orbit code at `g + 1` over all fields, the cutoff included, of its
splice), through the upper decoder of the splice; the orbit code over all fields is what keeps
capped agreement (`Label.min_upperDecoderAt_comp_eq` over the fields).  For `C` the **state
catalogue** of `A` (`ProfileTower.sCat`: states in the code grid, amalgam part lawful on the cut,
fixed by the orbit code over all fields, satisfying `A`) the next state level is good, given that
`A` holds with the cutoff `⊥`, is kept by the state code, and the layer lifts from the two coatoms
at `g + 1`: the lift is the one hypothesis (for the LOW clause, the LOW step at the grade `g + 1`).
Its forgetful level extends at `⊥` (`ProfileTower.SLvl.Good.hasBotExtension_next`).

**States with the cutoff `⊥`** (`Label.orbitCode_withCut_bot`,
`Label.isReadableAt_withCut_bot_iff`).
A cutoff `⊥` is no key: the orbit code over all fields of an amalgam profile with the cutoff `⊥` is
its orbit code with the cutoff `⊥`, and readability is that of the amalgam profile.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

open Finset

variable {ι : Type*} {k K : ℕ} {w : ι → Label.{u}} {x : Label.{u}}

/-- The cutoff `⊥` adds no key. -/
theorem isKey_withCut_bot :
    IsKey k (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) x ↔ IsKey k w x := by
  constructor
  · rintro ⟨f, hf, hfx⟩
    rcases f with d | z
    · exact ⟨d, hf, hfx⟩
    · exact absurd rfl hf
  · rintro ⟨d, hd, hdx⟩
    exact ⟨Sum.inl d, hd, hdx⟩

/-- The cutoff `⊥` adds no orbit key. -/
theorem isOrbitKey_withCut_bot :
    IsOrbitKey k (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) x ↔ IsOrbitKey k w x := by
  constructor
  · rintro ⟨f, hfx, hf⟩
    rcases f with d | z
    · exact ⟨d, hfx, hf⟩
    · exact absurd (isSelfVisible_bot k) hf
  · rintro ⟨d, hdx, hd⟩
    exact ⟨Sum.inl d, hdx, hd⟩

/-- **Readability for a profile with the cutoff `⊥` is readability for the profile.** -/
theorem isReadableAt_withCut_bot_iff :
    IsReadableAt K (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) x ↔ IsReadableAt K w x := by
  unfold IsReadableAt
  rw [isKey_withCut_bot, isOrbitKey_withCut_bot]

variable [Fintype ι]

/-- The cutoff `⊥` leaves the key ranks. -/
theorem keyRank_withCut_bot :
    keyRank k (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) x = keyRank k w x := by
  classical
  unfold keyRank valueRank
  congr 1
  ext y
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hy, hyx⟩
    rcases f with d | z
    · exact ⟨⟨d, rfl⟩, hy, hyx⟩
    · exact absurd (visibilityReplace_bot k k) hy
  · rintro ⟨⟨d, rfl⟩, hy, hyx⟩
    exact ⟨⟨Sum.inl d, rfl⟩, hy, hyx⟩

/-- The cutoff `⊥` leaves the orbit map. -/
theorem orbitMap_withCut_bot :
    orbitMap k (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) x = orbitMap k w x := by
  unfold orbitMap codeBlock
  rw [keyRank_withCut_bot, propext isKey_withCut_bot, propext isOrbitKey_withCut_bot]

/-- **The orbit code of a profile with the cutoff `⊥` is its orbit code with the cutoff `⊥`.** -/
theorem orbitCode_withCut_bot :
    orbitCode k (Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u})) =
      Sum.elim (orbitCode k w) fun _ ↦ ⊥ := by
  funext f
  rcases f with d | z
  · exact orbitMap_withCut_bot
  · exact orbitMap_bot (k := k) (w := Sum.elim w fun _ : Unit ↦ (⊥ : Label.{u}))

end VaughtConjecture.Label

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### State levels -/

variable (I) in
/-- **A state level** at the grade `g`: a scheme, a section for every state, and the old cells,
every cell of grade at most `g` or of scope other than the ground set. -/
structure SLvl (g : ℕ) where
  /-- The scheme. -/
  S : Scheme.{u} (m + 2) /-- The section of a state. -/
  σs : CProf I → Fin S.card → Label.{u} /-- The old cells. -/
  embed : Fin I.amalgam.card ↪o Fin S.card /-- Every cell has grade at most `g` or scope other
  than the ground set. -/
  inv : ∀ d, S.toCellScheme.grade d ≤ g ∨ S.toCellScheme.scope d ≠ univ

variable {g : ℕ}

/-- **The forgetful level**: the section of an amalgam profile is that of the state with the cutoff
`⊥`. -/
def SLvl.forget (N : SLvl I g) : Lvl I g := ⟨N.S, fun P ↦ N.σs (withCut P ⊥), N.embed, N.inv⟩

/-- **A level as a state level**, reading the amalgam part of a state. -/
def Lvl.toS (L : Lvl I g) : SLvl I g := ⟨L.S, fun P ↦ L.σ (camal P), L.embed, L.inv⟩

/-- **A good state level** for a predicate `A` on states (see the module docstring). -/
structure SLvl.Good (A : CProf I → Prop) (N : SLvl I g) : Prop where
  lowerEmb : I.amalgam.toCellScheme.IsLowerEmbedding N.S.toCellScheme N.embed
  scope_embed : ∀ d, N.S.toCellScheme.scope (N.embed d) = I.amalgam.toCellScheme.scope d
  comap_rows : N.S.rows.comap lowerEmb = I.amalgam.rows
  mem_range : ∀ z, N.S.toCellScheme.scope z ≠ univ → z ∈ Set.range N.embed
  faces : N.S.toCellScheme.faces = I.amalgam.toCellScheme.faces
  wf : N.S.IsWellFormed
  coded : N.S.IsCoded
  consistent : N.S.rows.IsConsistent
  lawful : ∀ P : CProf I, IsCutLawful I g (camal P) → A P →
    N.S.rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g) fun z ↦ N.σs P z
  mem : ∀ P : CProf I, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, N.σs P z ∈ codeGrid (g + 1) (bound I)
  literal : ∀ P d, N.σs P (N.embed d) = P (Sum.inl d)
  capAgree : ∀ P P' : CProf I, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) → ∀ h : Label.{u},
    IsSelfVisible (g + 1) h → IsShort (g + 1) h → (∀ f, min (P f) h = min (P' f) h) →
    ∀ z, min (N.σs P z) h = min (N.σs P' z) h
  readable : ∀ Q : Prof I, orbitCode (g + 1) Q = Q → (∀ d, Q d ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, IsReadableAt (g + 1) Q (N.σs (withCut Q ⊥) z)
  lift : ∀ x ∈ (Pts : Finset (Fin (m + 2))), ∀ j ≤ g,
    N.S.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
      ⟨erase_subset _ _, le_rfl⟩
  complete : ∀ j, 0 < j → j ≤ g →
    ∃ z, N.S.toCellScheme.gradedIndex z = ((univ : Finset (Fin (m + 2))), j)

variable {A : CProf I → Prop}

/-- **A good state level forgets to a good level**, when `A` holds with the cutoff `⊥`. -/
theorem SLvl.Good.forget {N : SLvl I g} (hN : N.Good A) (hA0 : ∀ W : Prof I, A (withCut W ⊥)) :
    N.forget.Good where
  lowerEmb := hN.lowerEmb
  scope_embed := hN.scope_embed
  comap_rows := hN.comap_rows
  mem_range := hN.mem_range
  faces := hN.faces
  wf := hN.wf
  coded := hN.coded
  consistent := hN.consistent
  lawful P hP := hN.lawful _ hP (hA0 P)
  mem P hP := hN.mem _ fun f ↦ by
    rcases f with d | z
    exacts [hP d, mem_insert_self _ _]
  literal P d := hN.literal _ d
  capAgree P P' hP h hh hs hag := hN.capAgree _ _ (fun f ↦ by
      rcases f with d | z
      exacts [hP d, mem_insert_self _ _]) h hh hs fun f ↦ by
    rcases f with d | z
    exacts [hag d, rfl]
  readable := hN.readable
  lift := hN.lift
  complete := hN.complete

/-- **A good level is a good state level** reading the amalgam part, for every predicate. -/
theorem Lvl.Good.toS {L : Lvl I g} (hL : L.Good) (A : CProf I → Prop) : L.toS.Good A where
  lowerEmb := hL.lowerEmb
  scope_embed := hL.scope_embed
  comap_rows := hL.comap_rows
  mem_range := hL.mem_range
  faces := hL.faces
  wf := hL.wf
  coded := hL.coded
  consistent := hL.consistent
  lawful P hP _ := hL.lawful (camal P) hP
  mem P hP := hL.mem (camal P) fun _ ↦ hP _
  literal P d := hL.literal (camal P) d
  capAgree P P' hP h hh hs hag := hL.capAgree (camal P) (camal P') (fun _ ↦ hP _) h hh hs
    fun _ ↦ hag _
  readable := hL.readable
  lift := hL.lift
  complete := hL.complete

/-- No cell of a state level at the grade `g` lies above `(univ, g + 1)`. -/
theorem SLvl.not_le (N : SLvl I g) (d : Fin N.S.card) :
    ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ N.S.toCellScheme.gradedIndex d :=
  N.forget.not_le d

/-- **The cover of `(univ, g + 1)`** in a good state level: a cell below `(univ, g + 1)` lies below
`(univ, g)` or below one of the coatoms at the grade `g + 1`. -/
theorem SLvl.Good.mem_below_cover {N : SLvl I g} (hN : N.Good A) {x y : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset _)) (hy : y ∈ (Pts : Finset _)) (hxy : x ≠ y) (z : Fin N.S.card)
    (hz : z ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
    z ∈ N.S.toCellScheme.below (univ.erase x, g + 1) ∨
      z ∈ N.S.toCellScheme.below (univ, g) ∨ z ∈ N.S.toCellScheme.below (univ.erase y, g + 1) := by
  have hgi (d : Fin I.amalgam.card) :
      N.S.toCellScheme.gradedIndex (N.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
    Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)
  by_cases hzg : N.S.toCellScheme.grade z ≤ g
  · exact .inr (.inl ⟨subset_univ _, hzg⟩)
  obtain ⟨d, rfl⟩ := hN.mem_range z ((N.inv z).resolve_left hzg)
  have hd : I.amalgam.toCellScheme.grade d ≤ g + 1 := by
    have := hz.2
    rwa [hgi] at this
  rcases I.scope_subset_or hx hy hxy d with h | h
  · refine .inl ?_
    rw [CellScheme.mem_below, hgi]; exact ⟨h, hd⟩
  · refine .inr (.inr ?_)
    rw [CellScheme.mem_below, hgi]; exact ⟨h, hd⟩

/-! ### State codes and state catalogues -/

/-- The **splice of a state** at the grade `k`: the splice of its amalgam part, its cutoff. -/
noncomputable abbrev hatS (k : ℕ) (P : CProf I) : CProf I :=
  withCut (hat I k (camal P)) (P (Sum.inr ()))

/-- The **state code** at the grade `k`: the orbit code over all fields of the splice. -/
noncomputable abbrev scode (k : ℕ) (P : CProf I) : CProf I := orbitCode k (hatS k P)

theorem card_fields : Fintype.card (Fin I.amalgam.card ⊕ Unit) = I.amalgam.card + 1 := by simp

/-- The state code lies in the code grid. -/
theorem scode_mem_codeGrid (k : ℕ) (P : CProf I) (f : Fin I.amalgam.card ⊕ Unit) :
    scode k P f ∈ codeGrid k (bound I) :=
  orbitMap_mem_codeGrid (by rw [card_fields]; simp only [bound]; omega) _

variable (I) in
open Classical in
/-- The **state catalogue** of `A` at the grade `k`: the states with values in the code grid,
amalgam part lawful on the cut, fixed by the orbit code over all fields, satisfying `A`. -/
noncomputable def sCat (k : ℕ) (A : CProf I → Prop) : Finset (CProf I) :=
  (Fintype.piFinset fun _ ↦ codeGrid k (bound I)).filter fun P ↦
    IsCutLawful I k (camal P) ∧ orbitCode k P = P ∧ A P

theorem mem_sCat {k : ℕ} {P : CProf I} : P ∈ sCat I k A ↔
    (∀ f, P f ∈ codeGrid k (bound I)) ∧ IsCutLawful I k (camal P) ∧ orbitCode k P = P ∧
      A P := by
  classical
  simp only [sCat, Finset.mem_filter, Fintype.mem_piFinset]

/-- The splice of a state with amalgam part lawful on the cut has amalgam part lawful on the cut. -/
theorem isCutLawful_camal_scode {k : ℕ} {P : CProf I} (hP : IsCutLawful I k (camal P)) :
    IsCutLawful I k (camal (scode k P)) := by
  obtain ⟨hC, hD⟩ := isCutLawful_hat hP
  exact ⟨hC.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap k (hatS k P))
      fun _ ↦ orbitMap_eq_bot_iff.mp,
    hD.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap k (hatS k P))
      fun _ ↦ orbitMap_eq_bot_iff.mp⟩

/-- **The state code of a state lies in the state catalogue** when it satisfies `A`. -/
theorem scode_mem_sCat {k : ℕ} {P : CProf I} (hP : IsCutLawful I k (camal P))
    (hA : A (scode k P)) : scode k P ∈ sCat I k A :=
  mem_sCat.mpr ⟨scode_mem_codeGrid k P, isCutLawful_camal_scode hP, orbitCode_orbitCode, hA⟩

/-- **The state code of a profile with the cutoff `⊥`** is its code with the cutoff `⊥`. -/
theorem scode_withCut_bot (k : ℕ) (W : Prof I) : scode k (withCut W ⊥) = withCut (code k W) ⊥ :=
  orbitCode_withCut_bot

/-- The splices of states agreeing capped agree capped. -/
theorem min_hatS_eq {k : ℕ} {P P' : CProf I} {h : Label.{u}}
    (hag : ∀ f, min (P f) h = min (P' f) h) (f : Fin I.amalgam.card ⊕ Unit) :
    min (hatS k P f) h = min (hatS k P' f) h := by
  rcases f with d | z
  · exact min_hat_eq (fun d ↦ hag (Sum.inl d)) d
  · exact hag _

theorem hatS_mem_codeGrid {k K B : ℕ} {P : CProf I} (hP : ∀ f, P f ∈ codeGrid K B)
    (f : Fin I.amalgam.card ⊕ Unit) : hatS k P f ∈ codeGrid K B := by
  rcases f with d | z
  · exact hat_mem_codeGrid (fun d ↦ hP (Sum.inl d)) d
  · exact hP _

/-! ### The next state level -/

section Next

variable (N : SLvl I g) (C : Finset (CProf I))

/-- The **row labelling of a state** over a state level: its section at the cells of the level,
and the agreement heights with the states of `C`, cutoff included. -/
noncomputable def SLvl.Φs (R : CProf I) : Fin (N.S.card + C.card) → Label.{u} :=
  Fin.append (N.σs R) fun i ↦ agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm i).1

/-- The scheme of the next state level: one cell at `(univ, g + 1)` per state of `C`. -/
noncomputable abbrev SLvl.sS : Scheme.{u} (m + 2) :=
  N.S.appendFullCells (g + 1) C.card (fun i ↦ N.Φs C (C.equivFin.symm i).1) N.not_le

/-- The section of the next state level: at the cells of grade at most `g + 1`, the row labelling
of the state code, read by the upper decoder of the splice; above, the section of the level. -/
noncomputable def SLvl.nextσ (P : CProf I) : Fin (N.S.card + C.card) → Label.{u} := fun z ↦
  if (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) (hatS (g + 1) P) (N.Φs C (scode (g + 1) P) z)
  else Fin.append (N.σs P) (fun _ ↦ ⊥) z

/-- **The next state level** on `C`, at the grade `g + 1`. -/
noncomputable def SLvl.next : SLvl I (g + 1) where
  S := N.sS C
  σs := N.nextσ C
  embed := N.embed.trans (Fin.castAddOrderEmb _)
  inv d := by
    induction d using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (N.inv d).imp_left fun h ↦ h.trans (Nat.le_succ g)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

variable {N C}

@[simp] theorem SLvl.Φs_castAdd (R : CProf I) (e : Fin N.S.card) :
    N.Φs C R (Fin.castAdd _ e) = N.σs R e := Fin.append_left _ _ e

@[simp] theorem SLvl.Φs_natAdd (R : CProf I) (i : Fin C.card) :
    N.Φs C R (Fin.natAdd _ i) = agreementHeight (grid (g + 1) (bound I)) R (C.equivFin.symm i).1 :=
  Fin.append_right _ _ i

theorem SLvl.nextσ_of_le {P : CProf I} {z : Fin (N.S.card + C.card)}
    (hz : (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1) :
    N.nextσ C P z =
      upperDecoderAt (g + 1) (g + 2) (bound I) (hatS (g + 1) P) (N.Φs C (scode (g + 1) P) z) := by
  unfold SLvl.nextσ; exact ite_eq_left hz

variable (hN : N.Good A)
include hN

theorem SLvl.Good.Φs_mem_codeGrid {R : CProf I} (hR : ∀ f, R f ∈ codeGrid (g + 1) (bound I))
    (z : Fin (N.S.card + C.card)) : N.Φs C R z ∈ codeGrid (g + 1) (bound I) := by
  induction z using Fin.addCases with
  | left e => rw [SLvl.Φs_castAdd]; exact hN.mem R hR e
  | right i =>
    rw [SLvl.Φs_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

theorem SLvl.Good.exists_old_of_lt {z : Fin (N.S.card + C.card)}
    (hz : ¬ (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1) :
    ∃ d, z = Fin.castAdd _ (N.embed d) := by
  induction z using Fin.addCases with
  | right i => exact absurd (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le hz
  | left e =>
    rw [Scheme.appendFullCellsScheme_grade_castAdd] at hz
    have he : N.S.toCellScheme.scope e ≠ univ := (N.inv e).resolve_left (by omega)
    obtain ⟨d, rfl⟩ := hN.mem_range e he
    exact ⟨d, rfl⟩

theorem SLvl.Good.nextσ_old_of_lt {P : CProf I} {d : Fin I.amalgam.card}
    (hd : ¬ (N.S.appendFullCellsScheme (g + 1) C.card).grade (Fin.castAdd _ (N.embed d)) ≤ g + 1) :
    N.nextσ C P (Fin.castAdd _ (N.embed d)) = P (Sum.inl d) := by
  unfold SLvl.nextσ
  rw [ite_eq_right hd, Fin.append_left, hN.literal]

/-- **The row labelling of a state of `C` is lawful below `(univ, g + 1)`**, for a state with values
in the code grid, amalgam part lawful on the grade-`(g + 1)` cut, satisfying `A`. -/
theorem SLvl.Good.isLawfulBelow_Φs {R : CProf I} (hRC : R ∈ C)
    (hRB : ∀ f, R f ∈ codeGrid (g + 1) (bound I)) (hRc : IsCutLawful I (g + 1) (camal R))
    (hRA : A R) :
    (N.sS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g + 1) fun z ↦ N.Φs C R z := by
  classical
  obtain ⟨hC, hD⟩ := hRc
  have hlow : (N.sS C).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), g)
      fun z ↦ N.Φs C R z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff
      (by rintro ⟨-, h⟩; simp only at h; omega)).mpr ?_
    simpa only [SLvl.Φs_castAdd] using hN.lawful R
      ⟨hC.mono (X := (_, g)) ⟨subset_rfl, by omega⟩, hD.mono (X := (_, g)) ⟨subset_rfl, by omega⟩⟩
      hRA
  have hold (x : Fin (m + 2))
      (hRX : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ camal R d) :
      N.S.rows.IsLawfulBelow (univ.erase x, g + 1) fun e ↦ N.σs R e := by
    have hsp : I.amalgam.toCellScheme.IsSourcePrefix N.S.toCellScheme N.embed
        (univ.erase x, g + 1) :=
      ⟨hN.lowerEmb, hN.scope_embed, fun z hz ↦ hN.mem_range z fun he ↦
        Seed.ne_univ_erase x (univ_subset_iff.mp (he ▸ (hz.1 : N.S.toCellScheme.scope z ⊆ _)))⟩
    rw [← hsp.isLawfulBelow_iff le_rfl, hN.comap_rows]
    exact (Rows.isLawfulBelow_congr (w' := fun d ↦ N.σs R (N.embed d))
      fun d _ ↦ (hN.literal R d).symm).mp hRX
  have hcoat (x : Fin (m + 2))
      (hRX : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ camal R d) :
      (N.sS C).rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ N.Φs C R z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff fun h ↦ Seed.ne_univ_erase x
      (univ_subset_iff.mp h.1)).mpr ?_
    simpa only [SLvl.Φs_castAdd] using hold x hRX
  have hcC := hcoat _ hC
  have hcD := hcoat _ hD
  obtain ⟨ho2, hl2, ha2⟩ := Rows.isLawfulBelow_iff_forall.mp hlow
  obtain ⟨hoC, hlC, haC⟩ := Rows.isLawfulBelow_iff_forall.mp hcC
  obtain ⟨hoD, hlD, haD⟩ := Rows.isLawfulBelow_iff_forall.mp hcD
  have hcases {e : Fin N.S.card}
      (he : Fin.castAdd C.card e ∈
        (N.sS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      Fin.castAdd C.card e ∈ (N.sS C).toCellScheme.below (coatC, g + 1) ∨
        Fin.castAdd C.card e ∈
          (N.sS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g) ∨
        Fin.castAdd C.card e ∈ (N.sS C).toCellScheme.below (coatD, g + 1) := by
    have he' : e ∈ N.S.toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) := by
      have := he
      rwa [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd] at this
    simp only [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hN.mem_below_cover (by simp) (by simp) Seed.last_ne_castSucc e he'
  obtain ⟨i₀, hi₀⟩ := exists_equivFin_eq hRC
  refine Rows.isLawfulBelow_iff_forall.mpr ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      rcases hcases hz with h | h | h
      exacts [hoC _ h, ho2 _ h, hoD _ h]
    | right j =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, SLvl.Φs_natAdd]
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
      have htk : (N.sS C).toCellScheme.grade t ≤ g + 1 := t.2.2.trans_eq
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd N.S (g + 1) _ j))
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, SLvl.Φs_natAdd]
      obtain ⟨t, -⟩ := t
      dsimp only
      induction t using Fin.addCases with
      | left e =>
        rw [SLvl.Φs_castAdd, SLvl.Φs_castAdd]
        exact hN.capAgree R (C.equivFin.symm j).1 hRB κ hκv (isShort_of_mem_grid hκm)
          (fun f ↦ (agreementHeight_spec (bot_mem_grid _ _) R (C.equivFin.symm j).1).2 f) e
      | right j' =>
        rw [SLvl.Φs_natAdd, SLvl.Φs_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      rcases hcases ht with h | h | h
      exacts [haC s _ h hst hg, ha2 s _ h hst hg, haD s _ h hst hg]
    | right j =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [SLvl.Φs_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      exact le_gridPoint_of_mem_codeGrid (hN.Φs_mem_codeGrid hRB s)

/-- **The layer of a state catalogue over a good state level is consistent.** -/
theorem SLvl.Good.sS_consistent (hCsub : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) ∧ A P) :
    (N.sS C).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    have hu := Scheme.appendFullCellsScheme_gradedIndex_natAdd N.S (g + 1) C.card i
    have hm := (C.equivFin.symm i).2
    have h := hN.isLawfulBelow_Φs hm (hCsub _ hm).1 (hCsub _ hm).2.1 (hCsub _ hm).2.2
    change (N.sS C).rows.IsLawfulBelow ((N.sS C).toCellScheme.gradedIndex (Fin.natAdd _ i))
      ((N.sS C).rows.row (Fin.natAdd _ i))
    rw [Scheme.appendFullCells_row_natAdd_eq]
    rw [show (N.sS C).toCellScheme.gradedIndex (Fin.natAdd _ i) =
      ((univ : Finset (Fin (m + 2))), g + 1) from hu]
    exact h
  | left s =>
    have hφ := Scheme.isLowerEmbedding_castAdd (S := N.S) (g + 1) C.card
      (fun i ↦ N.Φs C (C.equivFin.symm i).1) N.not_le
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [Scheme.comap_rows_castAdd]
    convert hN.consistent s using 1
    funext t
    exact congrArg (fun R : N.S.toCellScheme.Rows ↦ R.row s t) Scheme.comap_rows_castAdd

omit hN in
/-- Capped lifts below a pair not above `(univ, g + 1)` are those of the level. -/
theorem SLvl.cappedLift_sS_iff {X Y : Finset (Fin (m + 2)) × ℕ} (hXY : X ≤ Y)
    (hY : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ Y) :
    (N.sS C).rows.CappedLift hXY ↔ N.S.rows.CappedLift hXY :=
  Scheme.cappedLift_appendFullCells_iff hXY hY

end Next

/-! ### The next state level on a state catalogue is good -/

section NextGood

variable {N : SLvl I g}

local notation "𝒮" => sCat I (g + 1) A

/-- **The next state level on the state catalogue of `A` is good**, over a good state level, for
`g + 1 ≤ m`, when `A` holds with the cutoff `⊥`, the state code keeps `A`, and the layer lifts
from the two coatoms at `g + 1`. -/
theorem SLvl.Good.next (hN : N.Good A) (hgm : g + 1 ≤ m) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAc : ∀ P : CProf I, A P → A (scode (g + 1) P))
    (hlift : ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      (N.sS 𝒮).rows.CappedLift (X := (univ.erase x, g + 1))
        (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩) :
    (N.next 𝒮).Good A := by
  have hCsub : ∀ P ∈ 𝒮, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) ∧ A P := fun P hP ↦
    ⟨(mem_sCat.mp hP).1, (mem_sCat.mp hP).2.1, (mem_sCat.mp hP).2.2.2⟩
  have hemb := Scheme.isLowerEmbedding_castAdd (S := N.S) (g + 1) (𝒮).card
    (fun i ↦ N.Φs 𝒮 ((𝒮).equivFin.symm i).1) N.not_le
  have hcard : 2 * Fintype.card (Fin I.amalgam.card ⊕ Unit) = bound I := by
    rw [card_fields]; simp only [bound]; ring
  refine
    { lowerEmb := hemb.comp hN.lowerEmb
      scope_embed := fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (hN.scope_embed d)
      comap_rows := ?_
      mem_range := ?_
      faces := hN.faces
      wf := Scheme.isWellFormed_appendFullCells (M := (𝒮).card)
        (r := fun i ↦ N.Φs 𝒮 ((𝒮).equivFin.symm i).1) (h := N.not_le) hN.wf (by omega)
        (by omega)
      coded := Scheme.isCoded_appendFullCells (h := N.not_le) hN.coded fun i d ↦
        lt_omega0_sq_of_mem_codeGrid (hN.Φs_mem_codeGrid (hCsub _ ((𝒮).equivFin.symm i).2).1 d)
      consistent := hN.sS_consistent hCsub
      lawful := fun P hP hPA ↦ ?_
      mem := fun P hP z ↦ ?_
      literal := fun P d ↦ ?_
      capAgree := fun P P' hP h hh hs hag z ↦ ?_
      readable := fun Q hQ hQB z ↦ ?_
      lift := fun x hx j hj ↦ ?_
      complete := fun j hj0 hj ↦ ?_ }
  · have h := Rows.comap_comap (N.sS 𝒮).rows hemb hN.lowerEmb
    rw [Scheme.comap_rows_castAdd, hN.comap_rows] at h
    exact h.symm
  · intro z hz
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : N.S.toCellScheme.scope e ≠ univ := by
        have := (Scheme.appendFullCellsScheme_scope_castAdd N.S (g + 1) (𝒮).card e)
        exact fun h ↦ hz (this.trans h)
      obtain ⟨d, rfl⟩ := hN.mem_range e hz'
      exact ⟨d, rfl⟩
  · -- lawful
    have hQ := scode_mem_sCat (A := A) hP (hAc P hPA)
    have h := (hN.isLawfulBelow_Φs hQ (hCsub _ hQ).1 (hCsub _ hQ).2.1
      (hCsub _ hQ).2.2).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := hatS (g + 1) P) (B := bound I) (K := g + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    refine (Rows.isLawfulBelow_congr (R := (N.sS 𝒮).rows)
      (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hatS (g + 1) P)
        (N.Φs 𝒮 (scode (g + 1) P) z)) (w' := N.nextσ 𝒮 P) fun z hz ↦ ?_).mp h
    exact (SLvl.nextσ_of_le hz.2).symm
  · -- mem
    change N.nextσ 𝒮 P z ∈ _
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.nextσ_of_le hz]
      exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hatS_mem_codeGrid hP)
        (hN.Φs_mem_codeGrid (scode_mem_codeGrid _ _) z)
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.nextσ_old_of_lt hz]
      exact hP _
  · -- literal
    change N.nextσ 𝒮 P (Fin.castAdd _ (N.embed d)) = P (Sum.inl d)
    by_cases hd : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade
        (Fin.castAdd _ (N.embed d)) ≤ g + 1
    · rw [SLvl.nextσ_of_le hd, SLvl.Φs_castAdd, hN.literal]
      change upperDecoderAt (g + 1) (g + 2) (bound I) (hatS (g + 1) P)
        (orbitCode (g + 1) (hatS (g + 1) P) (Sum.inl d)) = P (Sum.inl d)
      rw [upperDecoderAt_orbitCode]
      rw [Scheme.appendFullCellsScheme_grade_castAdd, hN.lowerEmb.grade_eq] at hd
      exact hat_of_le hd
    · exact hN.nextσ_old_of_lt hd
  · -- capAgree
    change min (N.nextσ 𝒮 P z) h = min (N.nextσ 𝒮 P' z) h
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.nextσ_of_le hz, SLvl.nextσ_of_le hz]
      refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
        (fun f ↦ le_gridPoint_of_mem_codeGrid (hatS_mem_codeGrid hP f)) (min_hatS_eq hag)
        (N.Φs 𝒮) (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
      have hcB (f : Fin I.amalgam.card ⊕ Unit) : c f ∈ codeGrid (g + 1) (bound I) :=
        hcard ▸ hc f
      have hcB' (f : Fin I.amalgam.card ⊕ Unit) : c' f ∈ codeGrid (g + 1) (bound I) :=
        hcard ▸ hc' f
      induction z using Fin.addCases with
      | left e =>
        rw [SLvl.Φs_castAdd, SLvl.Φs_castAdd]
        exact hN.capAgree c c' hcB Γ hΓv hΓs hcc e
      | right i =>
        rw [SLvl.Φs_natAdd, SLvl.Φs_natAdd]
        exact min_agreementHeight_eq_of_isShort hΓv hΓs (fun f ↦ ⟨hcB f, hcB' f⟩) hcc _
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.nextσ_old_of_lt hz, hN.nextσ_old_of_lt hz]
      exact hag _
  · -- readable
    change IsReadableAt (g + 1 + 1) Q (N.nextσ 𝒮 (withCut Q ⊥) z)
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.nextσ_of_le hz, ← isReadableAt_withCut_bot_iff]
      have hQ' : orbitCode (g + 1 + 1) (withCut Q ⊥) = withCut Q ⊥ := by
        rw [orbitCode_withCut_bot, hQ]
      refine isReadableAt_upperDecoderAt_of_mem hQ' (by omega)
        (hatS_mem_codeGrid fun f ↦ ?_) (fun f ↦ ?_)
        (hN.Φs_mem_codeGrid (scode_mem_codeGrid _ _) z)
      · rcases f with d | u
        exacts [hQB d, mem_insert_self _ _]
      · rcases f with d | u
        · by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
          · change IsReadableAt _ _ (hat I (g + 1) Q d)
            rw [hat_of_le hd]; exact isReadableAt_apply (withCut Q ⊥) (Sum.inl d)
          · change IsReadableAt _ _ (hat I (g + 1) Q d)
            rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
        · exact .inl rfl
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.nextσ_old_of_lt hz]
      exact isReadableAt_apply Q d
  · -- lift
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (SLvl.cappedLift_sS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hN.lift x hx j (by omega))
    · exact hlift x hx
  · -- complete
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨e, he⟩ := hN.complete j hj0 (by omega)
      exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
    · have hbot : (fun _ ↦ ⊥ : CProf I) ∈ 𝒮 := by
        refine mem_sCat.mpr ⟨fun _ ↦ mem_insert_self _ _, (bot_mem_cat (I := I) _ |> mem_cat.mp).1,
          funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl, ?_⟩
        convert hA0 (fun _ ↦ ⊥) using 1
        funext f; rcases f with d | z <;> rfl
      obtain ⟨i₀, -⟩ := exists_equivFin_eq hbot
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

end NextGood

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateLevel

/-!
# The state tower above the controllers

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the levels above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

Over a good level `L` at the grade `g` (the levels below the controllers, indexed by amalgam
profiles), **the state tower** (`ProfileTower.sTower`) is `L` read as a state level, then the next
state levels on the state catalogues of a predicate `A` at the grades `g + 1, g + 2, …`.  The layer
at `K = g + 1` is the layer of controllers; every layer above has one cell per state.

**Good and extending at `⊥`** (`ProfileTower.sTower_good`,
`ProfileTower.SLvl.Good.hasBotExtension_next`, compiled in this repository).  Up to the grade `m`,
the state tower is good when `A` holds with the cutoff `⊥` and is kept by the state codes from
`K` on, given the lift of every layer from the two coatoms (`ProfileTower.STowerLifts`, the
hypothesis: for the LOW clause, the LOW step at every grade from `K` to `m`); the forgetful level
of every layer extends at `⊥`.

**The LOW clause is kept by the state codes** (`ProfileTower.lowPred_scode`, compiled in this
repository): the designated fields have grade at most `K`, where the splice keeps them, and the
orbit map is a witness with suppressor `⊤` at `K`.

**Separated states** (`ProfileTower.SepInv`, `ProfileTower.cutoffCut_lt_of_sepInv`, compiled in
this repository).  A state is separated when its owner and donor tops carry its cutoff and its
proper donor values lie in keys strictly below the key of its cutoff at every grade; its cutoff cut
then lies below its cutoff.  The partner of a canonical state whose owner carries its cutoff is
canonical (`ProfileTower.orbitCode_update_cutoffCut`).

The bottom state, the two chain bounds of the state tower and the separation of state codes, which
served the reading of the actual state by the state tower given its lifts, remain on the research
branch `research/port-low-padded`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.Label

/-- **Labels in strictly smaller blocks have strictly smaller keys at every grade**: if `a` and `c`
have the keys `ω * b + j` and `ω * b' + j` at `j` with `b < b'`, then the key of `a` is below that
of `c` at every grade. -/
theorem visibilityReplace_lt_of_block_lt {a c : Label.{u}} {j b b' : ℕ}
    (ha : visibilityReplace j j a = gridPoint j b) (hc : visibilityReplace j j c = gridPoint j b')
    (hbb : b < b') (k : ℕ) : visibilityReplace k k a < visibilityReplace k k c := by
  have hdiv {x : Label.{u}} {n : ℕ} (hx : visibilityReplace j j x = gridPoint j n) :
      ∃ o : Ordinal.{u}, x = ((o : WithTop Ordinal.{u}) : Label.{u}) ∧ o / Ordinal.omega0 = n := by
    induction x using recBotCoeTop with
    | bot => rw [visibilityReplace_bot] at hx; exact absurd hx.symm (gridPoint_ne_bot _ _)
    | top => rw [visibilityReplace_top] at hx; exact absurd hx.symm (gridPoint_ne_top _ _)
    | coe o =>
      refine ⟨o, rfl, ?_⟩
      have h1 : Ordinal.visibilityReplace j j o = Ordinal.omega0 * n + j :=
        WithTop.coe_injective (WithBot.coe_injective hx)
      rw [← Ordinal.visibilityReplace_div j j o, h1, Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
        Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 j), add_zero]
  obtain ⟨o, rfl, ho⟩ := hdiv ha
  obtain ⟨o', rfl, ho'⟩ := hdiv hc
  have hlt : Ordinal.visibilityReplace k k o < Ordinal.visibilityReplace k k o' := by
    have h1 := Ordinal.lt_mul_div_add (Ordinal.visibilityReplace k k o) Ordinal.omega0_ne_zero
    have h2 := Ordinal.mul_div_le (Ordinal.visibilityReplace k k o') Ordinal.omega0
    rw [Ordinal.visibilityReplace_div] at h1 h2
    rw [ho] at h1
    rw [ho'] at h2
    refine h1.trans_le (le_trans ?_ h2)
    rw [← mul_add_one]
    have hb1 : ((b : Ordinal.{u}) + 1) ≤ (b' : Ordinal.{u}) := by exact_mod_cast hbb
    gcongr
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hlt)

end VaughtConjecture.Label

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### Extension at `⊥` through a state layer -/

section Bot

variable {g : ℕ} {N : SLvl I g} {A : CProf I → Prop}

local notation "𝒮" => sCat I (g + 1) A

/-- The old cells of a good state level are a source prefix off the ground set. -/
theorem SLvl.Good.isLawfulBelow_old_iff (hN : N.Good A) {X : Finset (Fin (m + 2)) × ℕ}
    (hX : X.1 ≠ univ) {w : Fin N.S.card → Label.{u}} :
    N.S.rows.IsLawfulBelow X (fun z ↦ w z) ↔
      I.amalgam.rows.IsLawfulBelow X (fun d ↦ w (N.embed d)) := by
  have h : I.amalgam.toCellScheme.IsSourcePrefix N.S.toCellScheme N.embed X :=
    ⟨hN.lowerEmb, hN.scope_embed, fun z hz ↦ hN.mem_range z fun he ↦
      hX (univ_subset_iff.mp (he ▸ (hz.1 : N.S.toCellScheme.scope z ⊆ X.1)))⟩
  rw [← h.isLawfulBelow_iff le_rfl, hN.comap_rows]
  rfl

/-- **The forgetful level of the next state level extends at `⊥`**: the decoded row of the state
of the old labels with the cutoff `⊥`. -/
theorem SLvl.Good.hasBotExtension_next (hN : N.Good A) (hA0 : ∀ W : Prof I, A (withCut W ⊥)) :
    (N.next 𝒮).forget.HasBotExtension := by
  classical
  change ∀ w : Fin (N.sS 𝒮).card → Label.{u},
    (N.sS 𝒮).rows.IsLawfulBelow (coatC, g + 1) (fun z ↦ w z) →
    (N.sS 𝒮).rows.IsLawfulBelow (coatD, g + 1) (fun z ↦ w z) →
    ∃ r : (N.sS 𝒮).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (N.sS 𝒮).rows.IsLawfulBelow (univ, g + 1) r ∧
        ∀ z, (N.sS 𝒮).toCellScheme.scope z.1 ≠ univ → r z = w z
  intro w hwC hwD
  set W : Prof I := fun d ↦
    if I.amalgam.toCellScheme.grade d ≤ g + 1 then w (Fin.castAdd _ (N.embed d)) else ⊥ with hW
  have hWc (x : Fin (m + 2))
      (hw : (N.sS 𝒮).rows.IsLawfulBelow (univ.erase x, g + 1) fun z ↦ w z) :
      I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) fun d ↦ W d := by
    have h1 := (Scheme.isLawfulBelow_appendFullCells_iff (v := w)
      (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1))).mp hw
    have h2 := (hN.isLawfulBelow_old_iff (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
    exact (Rows.isLawfulBelow_congr (R := I.amalgam.rows) (X := (univ.erase x, g + 1))
      fun d hd ↦ (show W d = _ from ite_eq_left hd.2).symm).mp h2
  have hWcut : IsCutLawful I (g + 1) W := ⟨hWc _ hwC, hWc _ hwD⟩
  set Q : CProf I := withCut (code (g + 1) W) ⊥ with hQ
  have hQC : Q ∈ 𝒮 := mem_sCat.mpr ⟨fun f ↦ by
      rcases f with d | z
      exacts [code_mem_codeGrid _ _ _, mem_insert_self _ _],
    (mem_cat.mp (code_mem_cat_of_isCutLawful hWcut)).1,
    by rw [hQ, orbitCode_withCut_bot, orbitCode_orbitCode], hA0 _⟩
  have hQW (d : Fin I.amalgam.card) :
      min (code (g + 1) W d) (gridPoint (g + 1) 0) = min (hat I (g + 1) W d)
        (gridPoint (g + 1) 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder (g + 1) (hat I (g + 1) W) (gridPoint (g + 1) 0) (N.Φs 𝒮 Q z),
    (hN.isLawfulBelow_Φs hQC (mem_sCat.mp hQC).1 (mem_sCat.mp hQC).2.1
      (mem_sCat.mp hQC).2.2.2).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint _ 0) (gridPoint_ne_bot _ 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot _ 0)), fun z hz ↦ ?_⟩
  obtain ⟨z, hzm⟩ := z
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hz
  | left e =>
    have hne : N.S.toCellScheme.scope e ≠ univ := by
      rwa [show (N.sS 𝒮).toCellScheme.scope (Fin.castAdd _ e) = N.S.toCellScheme.scope e from
        Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _] at hz
    obtain ⟨d, rfl⟩ := hN.mem_range e hne
    have hd : I.amalgam.toCellScheme.grade d ≤ g + 1 := by
      have := hzm.2
      rwa [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
        show N.S.toCellScheme.gradedIndex (N.embed d) = I.amalgam.toCellScheme.gradedIndex d from
          Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)] at this
    change orbitDecoder (g + 1) (hat I (g + 1) W) (gridPoint (g + 1) 0)
      (N.Φs 𝒮 Q (Fin.castAdd _ (N.embed d))) = w (Fin.castAdd _ (N.embed d))
    rw [SLvl.Φs_castAdd, hN.literal]
    change orbitDecoder (g + 1) (hat I (g + 1) W) (gridPoint (g + 1) 0)
      (orbitCode (g + 1) (hat I (g + 1) W) d) = _
    rw [orbitDecoder_orbitCode hQW d, hat_of_le hd]
    exact ite_eq_left hd

end Bot

/-! ### The LOW clause is kept by the state codes -/

section Low

variable {K : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o r : Fin I.amalgam.card}

/-- **The LOW clause is kept by the state code at a grade `j ≥ K`**, when the designated fields
have grade at most `K`. -/
theorem lowPred_scode (hF : FieldsLE K N T o) (hr : I.amalgam.toCellScheme.grade r ≤ K) {j : ℕ}
    (hj : K ≤ j) {P : CProf I} (h : lowPred K N T o r P) : lowPred K N T o r (scode j P) := by
  have hhat : ∀ d, I.amalgam.toCellScheme.grade d ≤ K → hatS j P (Sum.inl d) = P (Sum.inl d) :=
    fun d hd ↦ hat_of_le (hd.trans hj)
  have h1 : lowPred K N T o r (hatS j P) := by
    intro hlt x hx
    have hdm : donorMax N (hatS j P) = donorMax N P := donorMax_congr fun f hf ↦ by
      obtain ⟨d, rfl, hd⟩ := hF.1 f hf
      exact hhat d hd
    have hfr : Label.frontier K (Sum.inl o) (Sum.inl r) (hatS j P) =
        Label.frontier K (Sum.inl o) (Sum.inl r) P := by
      unfold Label.frontier
      rw [hhat o hF.2.2, hhat r hr]
    obtain ⟨d, rfl, hd⟩ := hF.2.1 x hx
    rw [hdm] at hlt
    have := h hlt _ hx
    rw [hfr, hhat d hd]
    exact this
  exact h1.map (isWitness_orbitMap j (hatS j P)) (stepSuppressor_of_le hj)

end Low

/-! ### The state tower -/

section Tower

variable {g : ℕ} (L : Lvl I g) (A : CProf I → Prop)

/-- **The state tower** over a level `L` at the grade `g`: `L` read as a state level, then the next
state levels on the state catalogues of `A`. -/
noncomputable def sTower : (J : ℕ) → SLvl I (g + J)
  | 0 => L.toS
  | J + 1 => (sTower J).next (sCat I (g + J + 1) A)

/-- **The lifts of the state tower** below the layer `J₀`: every layer at a grade `g + J + 1` with
`J < J₀` lifts capped from the two coatoms into the full face at its grade. -/
def STowerLifts (J₀ : ℕ) : Prop :=
  ∀ J < J₀, ∀ x ∈ (Pts : Finset (Fin (m + 2))),
    ((sTower L A J).sS (sCat I (g + J + 1) A)).rows.CappedLift (X := (univ.erase x, g + J + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + J + 1)) ⟨erase_subset _ _, le_rfl⟩

variable {L A}

/-- **The state tower is good up to the grade `m`**, given its lifts, when `A` holds with the
cutoff `⊥` and is kept by the state codes at the grades above `g`. -/
theorem sTower_good (hL : L.Good) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAc : ∀ j, g + 1 ≤ j → ∀ P : CProf I, A P → A (scode j P)) {J₀ : ℕ}
    (hlift : STowerLifts L A J₀) : ∀ J, J ≤ J₀ → g + J ≤ m → (sTower L A J).Good A
  | 0, _, _ => hL.toS A
  | J + 1, hJ, hm => (sTower_good hL hA0 hAc hlift J (by omega) (by omega)).next (by omega) hA0
      (hAc _ (by omega)) (hlift J (by omega))

/-- The agreement height with the partner is at most the lowered cutoff. -/
theorem agreementHeight_update_le {G : Finset Label.{u}} (hG : ⊥ ∈ G) (s : CProf I)
    {c : Label.{u}} (hc : c < s (Sum.inr ())) :
    agreementHeight G s (Function.update s (Sum.inr ()) c) ≤ c := by
  by_contra hgt
  rw [not_le] at hgt
  have h := (agreementHeight_spec hG s (Function.update s (Sum.inr ()) c)).2 (Sum.inr ())
  rw [Function.update_self, min_eq_left hgt.le] at h
  exact (lt_min hc hgt).ne' h

local notation "𝒦" => sCat I (g + 1) A

end Tower

/-! ### The separator of the actual state -/

section Sep

variable {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o : Fin I.amalgam.card}

variable (N T o) in
/-- A state is **separated** when its owner and donor tops carry its cutoff, other than `⊥`, and its
proper donor values other than `⊥` lie in keys strictly below the key of its cutoff at every
grade. -/
def SepInv (P : CProf I) : Prop :=
  P (Sum.inr ()) ≠ ⊥ ∧ P (Sum.inl o) = P (Sum.inr ()) ∧ (∀ x ∈ T, P x = P (Sum.inr ())) ∧
    ∀ f ∈ N, P f ≠ ⊥ → ∀ k, visibilityReplace k k (P f) < visibilityReplace k k (P (Sum.inr ()))

/-- **The cutoff cut of a separated state code lies below its cutoff.** -/
theorem cutoffCut_lt_of_sepInv {K : ℕ} {P : CProf I} (h : SepInv N T o P) :
    cutoffCut K N P < P (Sum.inr ()) := by
  rcases N.eq_empty_or_nonempty with he | hne
  · rw [cutoffCut, donorMax, he, sup_empty, visibilityReplace_bot]
    exact bot_lt_iff_ne_bot.mpr h.1
  obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_sup _ hne P
  rw [cutoffCut, donorMax, hfeq]
  by_cases hf0 : P f = ⊥
  · rw [hf0, visibilityReplace_bot]; exact bot_lt_iff_ne_bot.mpr h.1
  have hlt := h.2.2.2 f hf hf0 K
  by_contra hge
  rw [not_lt] at hge
  have := visibilityReplace_le_of_le le_rfl (isSelfVisible_visibilityReplace_self K (P f)) hge
  exact absurd this (not_le.mpr hlt)

/-- **The partner of a canonical state whose owner carries its cutoff is canonical**: lowering
the cutoff to the cutoff cut keeps the keys (the old cutoff key stays at the owner, the cutoff cut
has the key of the donor maximum) and the orbit keys (the cutoff cut is self-visible), so the orbit
map is unchanged, and it fixes the cutoff cut, a grid point of the code block of its key. -/
theorem orbitCode_update_cutoffCut {k : ℕ} {o' : Fin I.amalgam.card} (hNi : Sum.inr () ∉ N)
    {s : CProf I} (hs : orbitCode k s = s) (ho : s (Sum.inl o') = s (Sum.inr ())) :
    orbitCode k (Function.update s (Sum.inr ()) (cutoffCut k N s)) =
      Function.update s (Sum.inr ()) (cutoffCut k N s) := by
  classical
  set c := cutoffCut k N s with hc
  set s' := Function.update s (Sum.inr ()) c with hs'
  have hval (f : Fin I.amalgam.card ⊕ Unit) (hf : f ≠ Sum.inr ()) : s' f = s f :=
    Function.update_of_ne hf _ _
  have hfix (y : Label.{u}) (hy : ∃ f, s f = y) : orbitMap k s y = y := by
    obtain ⟨f, rfl⟩ := hy
    exact congrFun hs f
  -- the cutoff cut is `⊥` or the key of a value at a proper field
  have hcases : c = ⊥ ∨ ∃ f ∈ N, s f ≠ ⊥ ∧ c = visibilityReplace k k (s f) := by
    rcases N.eq_empty_or_nonempty with he | hne
    · left; rw [hc, cutoffCut, donorMax, he, sup_empty, visibilityReplace_bot]
    obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_sup _ hne s
    by_cases hf0 : s f = ⊥
    · left; rw [hc, cutoffCut, donorMax, hfeq, hf0, visibilityReplace_bot]
    · right; exact ⟨f, hf, hf0, by rw [hc, cutoffCut, donorMax, hfeq]⟩
  have hcsv : IsSelfVisible k c := isSelfVisible_cutoffCut s
  have hinr_ne (f : Fin I.amalgam.card ⊕ Unit) (hf : f ∈ N) : f ≠ Sum.inr () :=
    fun h ↦ hNi (h ▸ hf)
  -- the keys
  have hkeys (y : Label.{u}) (hy : y ≠ ⊥) :
      (∃ f, s f ≠ ⊥ ∧ visibilityReplace k k (s f) = y) ↔
        ∃ f, s' f ≠ ⊥ ∧ visibilityReplace k k (s' f) = y := by
    constructor
    · rintro ⟨f, hf0, hfy⟩
      by_cases hf : f = Sum.inr ()
      · subst hf
        refine ⟨Sum.inl o', ?_, ?_⟩
        · rw [hval _ Sum.inl_ne_inr, ho]; exact hf0
        · rw [hval _ Sum.inl_ne_inr, ho]; exact hfy
      · exact ⟨f, by rw [hval f hf]; exact hf0, by rw [hval f hf]; exact hfy⟩
    · rintro ⟨f, hf0, hfy⟩
      by_cases hf : f = Sum.inr ()
      · subst hf
        rw [hs', Function.update_self] at hf0 hfy
        rcases hcases with h0 | ⟨f', hf', hf'0, hcf⟩
        · exact absurd h0 hf0
        · refine ⟨f', hf'0, ?_⟩
          rw [← hfy, hcf, visibilityReplace_self_visibilityReplace le_rfl]
      · exact ⟨f, by rw [← hval f hf]; exact hf0, by rw [← hval f hf]; exact hfy⟩
  have hkey (x : Label.{u}) : IsKey k s' x ↔ IsKey k s x := by
    by_cases hx : x = ⊥
    · subst hx
      exact ⟨fun h ↦ absurd rfl h.ne_bot, fun h ↦ absurd rfl h.ne_bot⟩
    have hRx : visibilityReplace k k x ≠ ⊥ := by rwa [Ne, visibilityReplace_eq_bot_iff]
    exact (hkeys _ hRx).symm
  have horb (x : Label.{u}) : IsOrbitKey k s' x ↔ IsOrbitKey k s x := by
    constructor
    · rintro ⟨f, hfx, hf⟩
      by_cases hfi : f = Sum.inr ()
      · subst hfi
        rw [hs', Function.update_self] at hf
        exact absurd hcsv hf
      · exact ⟨f, by rw [← hval f hfi]; exact hfx, by rw [← hval f hfi]; exact hf⟩
    · rintro ⟨f, hfx, hf⟩
      by_cases hfi : f = Sum.inr ()
      · subst hfi
        exact ⟨Sum.inl o', by rw [hval _ Sum.inl_ne_inr, ho]; exact hfx,
          by rw [hval _ Sum.inl_ne_inr, ho]; exact hf⟩
      · exact ⟨f, by rw [hval f hfi]; exact hfx, by rw [hval f hfi]; exact hf⟩
  have hrank (x : Label.{u}) : keyRank k s' x = keyRank k s x := by
    unfold keyRank valueRank
    congr 1
    ext y
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨f, rfl⟩, hy, hyx⟩
      have hf0 : s' f ≠ ⊥ := fun h ↦ hy (by rw [h, visibilityReplace_bot])
      obtain ⟨f', -, hf'⟩ := (hkeys _ hy).mpr ⟨f, hf0, rfl⟩
      exact ⟨⟨f', hf'⟩, hy, hyx⟩
    · rintro ⟨⟨f, rfl⟩, hy, hyx⟩
      have hf0 : s f ≠ ⊥ := fun h ↦ hy (by rw [h, visibilityReplace_bot])
      obtain ⟨f', -, hf'⟩ := (hkeys _ hy).mp ⟨f, hf0, rfl⟩
      exact ⟨⟨f', hf'⟩, hy, hyx⟩
  have hmap (x : Label.{u}) : orbitMap k s' x = orbitMap k s x :=
    orbitMap_congr (hrank x) (hkey x) (horb x)
  funext f
  rw [orbitCode_apply, hmap]
  by_cases hfi : f = Sum.inr ()
  · subst hfi
    rw [hs', Function.update_self]
    rcases hcases with h0 | ⟨f', -, hf'0, hcf⟩
    · rw [h0, orbitMap_bot]
    · have hsf : orbitMap k s (s f') = s f' := hfix _ ⟨f', rfl⟩
      have hgp : c = gridPoint k (codeBlock k s (s f')) := by
        rw [hcf, ← hsf, visibilityReplace_orbitMap hf'0, hsf]
      have hc0 : c ≠ ⊥ := by rw [hgp]; exact gridPoint_ne_bot _ _
      have hcb : codeBlock k s c = codeBlock k s (s f') :=
        codeBlock_congr (by rw [hcf, visibilityReplace_self_visibilityReplace le_rfl])
      by_cases hco : IsOrbitKey k s c
      · rw [orbitMap_of_isOrbitKey hco, hcb, ← hgp]
        exact moveToBlock_eq_self (k := k) rfl
      · rw [orbitMap_of_not_isOrbitKey hc0 hco, hcb, ← hgp]
  · rw [hval f hfi]
    exact hfix _ ⟨f, rfl⟩

end Sep

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateLift
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateTower

/-!
# The capped lift of a state layer from the state step

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the lifts of the state
tower); semantic contract, items 3 and 8.

This file reduces the capped lift of a state layer to a **state step** on the amalgam, the state
form of the catalogue step of `VaughtConjecture.Extension.TowerCatalogueLayer`; the padded tower
(`VaughtConjecture.Continuation.LowPaddedTower`) lifts through it.

**Readability at the states** (`ProfileTower.SLvl.ReadableS`).  The extension through a state
layer at a positive cap decodes the row of the orbit code `Q` of a state over all fields with the
orbit decoder of the state at the cap, and needs the section of the level at `Q` read literally
below the cap: readable for `Q`.  `ProfileTower.SLvl.Good` asks readability only at the states with
the cutoff `⊥` (what the forgetful level needs); the extension needs it at every canonical state.
It holds at every next state level (`ProfileTower.SLvl.Good.readableS_next`) and at a canonical
next level read as a state level (`ProfileTower.Lvl.Good.readableS_toS_next`), since both sections
are upper decoders of splices of the state, readable for any canonical reader whose values they
take (`Label.isReadableAt_upperDecoderAt_of_mem`); compiled in this repository.

**The extension through a state layer** (`ProfileTower.SLvl.Good.exists_extension_s`,
`ProfileTower.SLvl.Good.exists_extension_s_bot`, compiled in this repository): as for the
catalogue layer, with the orbit code over all fields of the state `withCut W β` in place of the
orbit code of `W` with the cutoff `β`; the serving state is canonical over all fields, so the code
agrees with it capped at the cap (`Label.min_orbitCode_eq` over the fields).

**The state step** (`ProfileTower.SLvl.SCatStep`) and **the lift**
(`ProfileTower.SLvl.Good.cappedLift_sS`, compiled in this repository): at every state `P` of the
catalogue and every positive cap self-visible and short at `g + 1`, every labelling lawful below the
coatom agreeing there with `P` capped at the cap is, at the amalgam cells below the coatom, an
amalgam profile `W` lawful on the cut whose state `withCut W β`, for some `β`, agrees with `P`
capped at the cap, cutoff included, with orbit code over all fields satisfying `A`.  The cap `⊥`
needs no hypothesis (`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom` on the forgetful level).

**The lifts of the state tower from the steps on the amalgam**
(`ProfileTower.sTowerLifts_of_amalgam`, compiled in this repository): for any predicate `A`
holding with the cutoff `⊥` and kept by the state codes and the orbit codes, the steps for states
on the amalgam at every layer (`ProfileTower.STowerAmalgamSteps`) give the lifts of the state
tower (`ProfileTower.STowerLifts`).  The lifts from the frontier steps
(`ProfileTower.sTowerLifts_of_frontier`), with the frontier step and the joint cutoff, remain on
the research branch `research/port-low-padded`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {g : ℕ} {A : CProf I → Prop}

/-! ### Readability at the states -/

/-- **Readability at the canonical states**: the section of a state level at every state fixed by
the orbit code over all fields at `g + 1`, with values in the code grid, is readable for it. -/
def SLvl.ReadableS (N : SLvl I g) : Prop :=
  ∀ Q : CProf I, orbitCode (g + 1) Q = Q → (∀ f, Q f ∈ codeGrid (g + 1) (bound I)) →
    ∀ z, IsReadableAt (g + 1) Q (N.σs Q z)

/-- The splice of a state is readable for the state. -/
theorem isReadableAt_hatS (k K : ℕ) (Q : CProf I) (f : Fin I.amalgam.card ⊕ Unit) :
    IsReadableAt K Q (hatS k Q f) := by
  rcases f with d | z
  · by_cases hd : I.amalgam.toCellScheme.grade d ≤ k
    · change IsReadableAt K Q (hat I k (camal Q) d)
      rw [hat_of_le hd]; exact isReadableAt_apply Q (Sum.inl d)
    · change IsReadableAt K Q (hat I k (camal Q) d)
      rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
  · exact isReadableAt_apply Q _

/-- **A next state level is readable at the canonical states.** -/
theorem SLvl.Good.readableS_next {N : SLvl I g} (hN : N.Good A) (C : Finset (CProf I)) :
    (N.next C).ReadableS := by
  intro Q hQ hQB z
  change IsReadableAt (g + 1 + 1) Q (N.nextσ C Q z)
  by_cases hz : (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1
  · rw [SLvl.nextσ_of_le hz]
    refine isReadableAt_upperDecoderAt_of_mem (B' := bound I) hQ (by omega)
      (hatS_mem_codeGrid hQB)
      (isReadableAt_hatS _ _ Q) ?_
    induction z using Fin.addCases with
    | left e => rw [SLvl.Φs_castAdd]; exact hN.mem _ (scode_mem_codeGrid _ _) e
    | right i =>
      rw [SLvl.Φs_natAdd]
      exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
    rw [hN.nextσ_old_of_lt hz]
    exact isReadableAt_apply Q _

/-- **A canonical next level read as a state level is readable at the canonical states.** -/
theorem Lvl.Good.readableS_toS_next {L : Lvl I g} (hL : L.Good) : L.next.toS.ReadableS := by
  intro Q hQ hQB z
  change IsReadableAt (g + 1 + 1) Q (L.nextσ (camal Q) z)
  by_cases hz : (L.S.appendFullCellsScheme (g + 1) (cat I (g + 1)).card).grade z ≤ g + 1
  · rw [Lvl.nextσ_of_le hz]
    refine isReadableAt_upperDecoderAt_of_mem hQ (by omega)
      (hat_mem_codeGrid fun d ↦ hQB (Sum.inl d)) (fun d ↦ ?_)
      (hL.Φ_mem_codeGrid (code_mem_codeGrid _ _) z)
    exact isReadableAt_hatS (g + 1) _ Q (Sum.inl d)
  · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt hz
    rw [hL.nextσ_old_of_lt hz]
    exact isReadableAt_apply Q (Sum.inl d)

/-! ### The extension through a state layer -/

section Ext

variable {N : SLvl I g}

local notation "𝒮" => sCat I (g + 1) A

/-- A cell of a state layer of scope other than the ground set below `(univ, g + 1)` is an old
amalgam cell of grade at most `g + 1`. -/
theorem SLvl.Good.exists_old_sS (hN : N.Good A) {C : Finset (CProf I)} {z : Fin (N.sS C).card}
    (hz : z ∈ (N.sS C).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1))
    (hne : (N.sS C).toCellScheme.scope z ≠ univ) :
    ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧ z = Fin.castAdd _ (N.embed d) := by
  induction z using Fin.addCases with
  | right j => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j) hne
  | left e =>
    rw [Scheme.appendFullCellsScheme_scope_castAdd] at hne
    obtain ⟨d, rfl⟩ := hN.mem_range e hne
    refine ⟨d, ?_, rfl⟩
    have := hz.2
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd,
      show N.S.toCellScheme.gradedIndex (N.embed d) = I.amalgam.toCellScheme.gradedIndex d from
        Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)] at this
    exact this

/-- A cell of a state layer of graded index `(univ, g + 1)` is a new cell. -/
theorem SLvl.exists_natAdd_eq_sS (N : SLvl I g) {C : Finset (CProf I)} {u : Fin (N.sS C).card}
    (hu : (N.sS C).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), g + 1)) :
    ∃ i, Fin.natAdd _ i = u := by
  by_cases hlt : (u : ℕ) < N.S.card
  · refine absurd ?_ (N.not_le ⟨u, hlt⟩)
    rw [← Scheme.appendFullCellsScheme_gradedIndex_of_lt hlt]
    exact hu.ge
  · have hu' : (u : ℕ) < N.S.card + C.card := u.2
    exact ⟨⟨u - N.S.card, by omega⟩, Fin.ext (by simp; omega)⟩

/-- **Extension through a state layer at a positive cap.**  Let `P` be a state of the catalogue,
`h` self-visible and short at `g + 1`, other than `⊥`, and `V = withCut W β` a state agreeing with
`P` capped at `h` whose orbit code over all fields lies in the catalogue.  Then some labelling
lawful below `(univ, g + 1)` reads `W` at the old cells of grade at most `g + 1` and agrees with
the row of `P` capped at `h`. -/
theorem SLvl.Good.exists_extension_s (hN : N.Good A) (hR : N.ReadableS) {P : CProf I}
    (hP : P ∈ 𝒮) {h : Label.{u}} (hh : IsSelfVisible (g + 1) h) (hs : IsShort (g + 1) h)
    (hb : h ≠ ⊥) {W : Prof I} {β : Label.{u}}
    (hVP : ∀ f, min (withCut W β f) h = min (P f) h)
    (hQC : orbitCode (g + 1) (withCut W β) ∈ 𝒮) :
    ∃ q : (N.sS 𝒮).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (N.sS 𝒮).rows.IsLawfulBelow (univ, g + 1) q ∧
      (∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (N.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            show N.S.toCellScheme.gradedIndex (N.embed d) =
              I.amalgam.toCellScheme.gradedIndex d from
              Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)]
          exact ⟨subset_univ _, hd⟩⟩ = W d) ∧
      ∀ z, min (q z) h = min (N.Φs 𝒮 P z) h := by
  set V : CProf I := withCut W β with hV
  set Q : CProf I := orbitCode (g + 1) V with hQ
  obtain ⟨hPB, -, hPo, -⟩ := mem_sCat.mp hP
  obtain ⟨hQB, hQc, hQo, hQA⟩ := mem_sCat.mp hQC
  have hQP (f : Fin I.amalgam.card ⊕ Unit) : min (Q f) h = min (P f) h :=
    min_orbitCode_eq hh hs hPo hVP f
  have hQV (f : Fin I.amalgam.card ⊕ Unit) : min (orbitCode (g + 1) V f) h = min (V f) h :=
    (hQP f).trans (hVP f).symm
  have hag (z : (N.sS 𝒮).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
      min (orbitDecoder (g + 1) V h (N.Φs 𝒮 Q z)) h = min (N.Φs 𝒮 P z) h := by
    obtain ⟨z, -⟩ := z
    induction z using Fin.addCases with
    | left e =>
      rw [min_orbitDecoder_eq_of_isReadableAt hh hQV (by
          rw [SLvl.Φs_castAdd]
          exact hR Q hQo hQB e),
        SLvl.Φs_castAdd, SLvl.Φs_castAdd]
      exact hN.capAgree Q P hQB h hh hs hQP e
    | right j =>
      rw [SLvl.Φs_natAdd, SLvl.Φs_natAdd,
        min_orbitDecoder_eq (isSelfVisible_of_mem_grid (agreementHeight_spec
          (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs (fun f ↦ ⟨hQB f, hPB f⟩) hQP _
  refine ⟨fun z ↦ orbitDecoder (g + 1) V h (N.Φs 𝒮 Q z),
    (hN.isLawfulBelow_Φs hQC hQB hQc hQA).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder hh hb) (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun d hd ↦ ?_,
    hag⟩
  change orbitDecoder (g + 1) V h (N.Φs 𝒮 Q (Fin.castAdd _ (N.embed d))) = W d
  rw [SLvl.Φs_castAdd, hN.literal, hQ, orbitDecoder_orbitCode hQV (Sum.inl d)]
  rfl

/-- **Extension through a state layer at the cap `⊥`**: an amalgam profile lawful on the cut whose
state with the cutoff `⊥` has its orbit code in the catalogue extends. -/
theorem SLvl.Good.exists_extension_s_bot (hN : N.Good A) {W : Prof I}
    (hQC : withCut (orbitCode (g + 1) W) ⊥ ∈ 𝒮) :
    ∃ q : (N.sS 𝒮).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1) → Label.{u},
      (N.sS 𝒮).rows.IsLawfulBelow (univ, g + 1) q ∧
      ∀ d (hd : I.amalgam.toCellScheme.grade d ≤ g + 1),
        q ⟨Fin.castAdd _ (N.embed d), by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd,
            show N.S.toCellScheme.gradedIndex (N.embed d) =
              I.amalgam.toCellScheme.gradedIndex d from
              Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)]
          exact ⟨subset_univ _, hd⟩⟩ = W d := by
  set Q : CProf I := withCut (orbitCode (g + 1) W) ⊥ with hQ
  obtain ⟨hQB, hQc, -, hQA⟩ := mem_sCat.mp hQC
  have hQW (d : Fin I.amalgam.card) :
      min (orbitCode (g + 1) W d) (gridPoint (g + 1) 0) = min (W d) (gridPoint (g + 1) 0) :=
    min_orbitCode_gridPoint_zero d
  refine ⟨fun z ↦ orbitDecoder (g + 1) W (gridPoint (g + 1) 0) (N.Φs 𝒮 Q z),
    (hN.isLawfulBelow_Φs hQC hQB hQc hQA).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_orbitDecoder (isSelfVisible_gridPoint _ 0) (gridPoint_ne_bot _ 0))
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot (gridPoint_ne_bot _ 0)), fun d hd ↦ ?_⟩
  change orbitDecoder (g + 1) W (gridPoint (g + 1) 0)
    (N.Φs 𝒮 Q (Fin.castAdd _ (N.embed d))) = W d
  rw [SLvl.Φs_castAdd, hN.literal]
  exact orbitDecoder_orbitCode hQW d

end Ext


/-! ### The state step and the lift -/

section Lift

variable {N : SLvl I g}

local notation "𝒮" => sCat I (g + 1) A

variable (N A) in
/-- **The state step** from the coatom `univ.erase x` at the grade `g + 1` (see the module
docstring). -/
def SLvl.SCatStep (x : Fin (m + 2)) : Prop :=
  ∀ P ∈ 𝒮, ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
    ∀ w : Fin (N.sS 𝒮).card → Label.{u},
    (N.sS 𝒮).rows.IsLawfulBelow (univ.erase x, g + 1) (fun z ↦ w z) →
    (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
      I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
        min (w (Fin.castAdd _ (N.embed d))) h = min (P (Sum.inl d)) h) →
    ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ g + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (N.embed d))) ∧
      (∀ f, min (withCut W β f) h = min (P f) h) ∧ A (orbitCode (g + 1) (withCut W β))

/-- The orbit code over all fields of a state with amalgam part lawful on the cut lies in the state
catalogue when it satisfies `A`. -/
theorem orbitCode_mem_sCat {P : CProf I} (hP : IsCutLawful I (g + 1) (camal P))
    (hA : A (orbitCode (g + 1) P)) : orbitCode (g + 1) P ∈ 𝒮 := by
  have hB : 2 * Fintype.card (Fin I.amalgam.card ⊕ Unit) ≤ bound I := by
    rw [card_fields]; simp only [bound]; omega
  refine mem_sCat.mpr ⟨fun f ↦ orbitMap_mem_codeGrid hB _, ⟨?_, ?_⟩, orbitCode_orbitCode, hA⟩
  · exact hP.1.map_of_apply_eq_bot (fun d ↦ d.2.2)
      (isWitness_orbitMap (g + 1) P) fun _ ↦ orbitMap_eq_bot_iff.mp
  · exact hP.2.map_of_apply_eq_bot (fun d ↦ d.2.2)
      (isWitness_orbitMap (g + 1) P) fun _ ↦ orbitMap_eq_bot_iff.mp

/-- The orbit code over all fields of a state with amalgam part lawful on the cut lies in the
state catalogue when it satisfies `A`: `ProfileTower.orbitCode_mem_sCat` at `withCut W β`. -/
theorem orbitCode_withCut_mem_sCat {W : Prof I} (hW : IsCutLawful I (g + 1) W) {β : Label.{u}}
    (hA : A (orbitCode (g + 1) (withCut W β))) : orbitCode (g + 1) (withCut W β) ∈ 𝒮 :=
  orbitCode_mem_sCat hW hA

/-- **The capped lift from a coatom into a state layer from the state step**, over a good state
level readable at the canonical states, for `g + 1 ≤ m`, when `A` holds with the cutoff `⊥`: the
one-grade lift `CellScheme.Rows.cappedLift_of_boundary_short` with the boundary triple of the
coatom, the lift of the level at `g`, the cap `⊥` by
`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom` on the forgetful level, and the positive caps by
the state step and `ProfileTower.SLvl.Good.exists_extension_s`. -/
theorem SLvl.Good.cappedLift_sS (hN : N.Good A) (hR : N.ReadableS) (hgm : g + 1 ≤ m)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hstep : N.SCatStep A x) :
    (N.sS 𝒮).rows.CappedLift (X := (univ.erase x, g + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  have hF := hN.forget hA0
  have hCsub : ∀ P ∈ 𝒮, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) ∧ A P := fun P hP ↦
    ⟨(mem_sCat.mp hP).1, (mem_sCat.mp hP).2.1, (mem_sCat.mp hP).2.2.2⟩
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hgi (d : Fin I.amalgam.card) :
      N.S.toCellScheme.gradedIndex (N.embed d) = I.amalgam.toCellScheme.gradedIndex d :=
    Prod.ext (hN.scope_embed d) (hN.lowerEmb.grade_eq d)
  have hlift : (N.sS 𝒮).rows.CappedLift (X := (univ.erase x, g))
      (Y := ((univ : Finset (Fin (m + 2))), g)) ⟨erase_subset _ _, le_rfl⟩ :=
    (SLvl.cappedLift_sS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr (hN.lift x hx g le_rfl)
  obtain ⟨c, hc⟩ := I.exists_gradedIndex_eq (univ.erase x, g + 1)
    ⟨I.erase_mem_faces hx, by omega, show g + 1 ≤ #(univ.erase x) by rw [hcard]; omega⟩
    (Seed.ne_univ_erase x)
  have hle : ((univ.erase x, g + 1) : Finset (Fin (m + 2)) × ℕ) ≤
      ((univ : Finset (Fin (m + 2))), g + 1) := ⟨erase_subset _ _, le_rfl⟩
  have hcoat {z : Fin (N.sS 𝒮).card}
      (hz : z ∈ (N.sS 𝒮).toCellScheme.below (univ.erase x, g + 1)) :
      ∃ d, I.amalgam.toCellScheme.grade d ≤ g + 1 ∧
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x ∧ z = Fin.castAdd _ (N.embed d) := by
    have hne : (N.sS 𝒮).toCellScheme.scope z ≠ univ := fun he ↦
      Seed.ne_univ_erase x (univ_subset_iff.mp (he ▸ (hz.1 :
        (N.sS 𝒮).toCellScheme.scope z ⊆ univ.erase x)))
    obtain ⟨d, hd, rfl⟩ := hN.exists_old_sS ((N.sS 𝒮).toCellScheme.below_mono hle hz) hne
    refine ⟨d, hd, ?_, rfl⟩
    have h1 : (N.sS 𝒮).toCellScheme.gradedIndex (Fin.castAdd _ (N.embed d)) ≤
        (univ.erase x, g + 1) := hz
    rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hgi] at h1
    exact h1.1
  have hbot0 : (fun _ ↦ ⊥ : CProf I) ∈ 𝒮 := by
    refine mem_sCat.mpr ⟨fun _ ↦ mem_insert_self _ _, (bot_mem_cat (I := I) _ |> mem_cat.mp).1,
      funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl, ?_⟩
    convert hA0 (fun _ ↦ ⊥) using 1
    funext f; rcases f with d | z <;> rfl
  obtain ⟨i₀, -⟩ := exists_equivFin_eq hbot0
  refine Rows.cappedLift_of_boundary_short (U := (univ.erase x, g + 1))
    (V := (univ.erase x, g + 1)) (O := (univ.erase x, g + 1)) (erase_subset _ _)
    ⟨Fin.castAdd _ (N.embed c), by
      rw [Scheme.appendFullCellsScheme_gradedIndex_castAdd, hgi, hc]⟩ hlift
    le_rfl le_rfl le_rfl hle hle (fun _ hd _ ↦ hd) (Rows.cappedLift_refl _)
    (Rows.cappedLift_refl _) ?_
    ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩ fun u hu ↦ ?_
  · -- the extension from the boundary at `⊥`
    intro w hw _ _
    have hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ (univ.erase x, g + 1) :=
      fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1)
    have hw' := (Lvl.isLawfulBelow_catS_iff (L := N.forget) (C := 𝒮) (v := w) hX).mpr
      ((Scheme.isLawfulBelow_appendFullCells_iff (v := w) hX).mp hw)
    obtain ⟨W, hW, hWw⟩ := hF.exists_cutLawful_of_coatom (w := w) hgm hx hw'
    have hQC : withCut (orbitCode (g + 1) W) ⊥ ∈ 𝒮 := by
      refine mem_sCat.mpr ⟨fun f ↦ ?_, ⟨hW.1.orbitCode fun d ↦ d.2.2,
        hW.2.orbitCode fun d ↦ d.2.2⟩, by rw [orbitCode_withCut_bot, orbitCode_orbitCode],
        hA0 _⟩
      rcases f with d | z
      · exact codeGrid_mono (B := 2 * I.amalgam.card) (by simp only [bound]; omega)
          (orbitMap_mem_codeGrid (w := W) (by simp) _)
      · exact mem_insert_self _ _
    obtain ⟨q, hq, hqW⟩ := hN.exists_extension_s_bot hQC
    refine ⟨q, hq, fun z hz ↦ ?_, fun _ ↦ by simp⟩
    obtain ⟨z, hzY⟩ := z
    obtain ⟨d, hd, hds, rfl⟩ := hcoat (hz.elim id id)
    have := hqW d hd
    rwa [hWw d hd hds] at this
  · -- the serving state and its row
    obtain ⟨i, rfl⟩ := N.exists_natAdd_eq_sS hu
    set P := ((𝒮).equivFin.symm i).1 with hP_def
    have hP : P ∈ 𝒮 := ((𝒮).equivFin.symm i).2
    obtain ⟨hPB, -, -, -⟩ := mem_sCat.mp hP
    have hrowB (z : (N.sS 𝒮).toCellScheme.below ((univ : Finset (Fin (m + 2))), g + 1)) :
        (N.sS 𝒮).rows.rowBelow _ hu z = N.Φs 𝒮 P z :=
      Scheme.appendFullCells_row_natAdd (S := N.S) (k := g + 1)
        (r := fun i ↦ N.Φs 𝒮 ((𝒮).equivFin.symm i).1) (h := N.not_le) i _
    refine ⟨hN.sS_consistent hCsub _, fun z ↦ ?_, fun z ↦ ?_, fun h hh hs hb ↦ ?_⟩
    · rw [hrowB]; exact isShort_of_mem_codeGrid (hN.Φs_mem_codeGrid hPB _)
    · rw [hrowB]; exact ne_top_of_mem_codeGrid (hN.Φs_mem_codeGrid hPB _)
    · intro w hw _ hwS
      have hwP (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ g + 1)
          (hds : I.amalgam.toCellScheme.scope d ⊆ univ.erase x) :
          min (w (Fin.castAdd _ (N.embed d))) h = min (P (Sum.inl d)) h := by
        have hm : Fin.castAdd (𝒮).card (N.embed d) ∈
            (N.sS 𝒮).toCellScheme.below (univ.erase x, g + 1) := by
          rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_castAdd, hgi]
          exact ⟨hds, hd⟩
        have h1 := hwS ⟨_, (N.sS 𝒮).toCellScheme.below_mono hle hm⟩ (.inl hm)
        rwa [hrowB, SLvl.Φs_castAdd, hN.literal] at h1
      obtain ⟨W, β, hW, hWw, hVP, hAQ⟩ := hstep P hP h hh hs hb w hw hwP
      obtain ⟨q, hq, hqW, hqa⟩ := hN.exists_extension_s hR hP hh hs hb.ne' hVP
        (orbitCode_withCut_mem_sCat hW hAQ)
      refine ⟨q, hq, fun z hz ↦ ?_, fun z ↦ by rw [hrowB]; exact hqa z⟩
      obtain ⟨z, hzY⟩ := z
      obtain ⟨d, hd, hds, rfl⟩ := hcoat (hz.elim id id)
      have := hqW d hd
      rwa [hWw d hd hds] at this

end Lift

/-! ### The state step from the step on the amalgam -/

section Amalgam

variable {N : SLvl I g}

/-- **The state step from the step for states on the amalgam**: a state step on amalgam
labellings below the coatom (`ProfileTower.StateCatStep` has this form),
whose conclusion satisfies `A` before coding, gives the state step of a good state level when `A`
is kept by the orbit code over all fields. -/
theorem SLvl.sCatStep_of_amalgam (hN : N.Good A)
    (hAo : ∀ V : CProf I, A V → A (orbitCode (g + 1) V)) {x : Fin (m + 2)}
    (hstep : ∀ P : CProf I, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) →
      IsCutLawful I (g + 1) (camal P) → A P →
      ∀ h : Label.{u}, IsSelfVisible (g + 1) h → IsShort (g + 1) h → ⊥ < h →
      ∀ a : Prof I, I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1) (fun d ↦ a d) →
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + 1),
        min (a d) h = min (P (Sum.inl d)) h) →
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + 1) W ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + 1), W d = a d) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧ A (withCut W β)) :
    N.SCatStep A x := by
  intro P hP h hh hs hb w hw hwP
  obtain ⟨hPB, hPC, -, hPA⟩ := mem_sCat.mp hP
  have hX : ¬ ((univ : Finset (Fin (m + 2))), g + 1) ≤ (univ.erase x, g + 1) :=
    fun h' ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h'.1)
  have ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, g + 1)
      (fun d ↦ w (Fin.castAdd _ (N.embed d))) :=
    (SLvl.Good.isLawfulBelow_old_iff hN (X := (univ.erase x, g + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp
      ((Scheme.isLawfulBelow_appendFullCells_iff (v := w) hX).mp hw)
  obtain ⟨W, β, hW, hWa, hWP, -, hβ, hA⟩ := hstep P hPB hPC hPA h hh hs hb _ ha
    fun d hd ↦ hwP d hd.2 hd.1
  refine ⟨W, β, hW, fun d hd hds ↦ hWa d ⟨hds, hd⟩, fun f ↦ ?_, hAo _ hA⟩
  rcases f with d | z
  · exact hWP d
  · exact hβ

/-- **The steps for states on the amalgam of the state tower** below the layer `J₀`: the step on
the amalgam at every grade `g + J + 1` with `J < J₀`, from the two coatoms. -/
def STowerAmalgamSteps (g : ℕ) (A : CProf I → Prop) (J₀ : ℕ) : Prop :=
  ∀ J < J₀, ∀ x ∈ (Pts : Finset (Fin (m + 2))),
    ∀ P : CProf I, (∀ f, P f ∈ codeGrid (g + J + 1) (bound I)) →
      IsCutLawful I (g + J + 1) (camal P) → A P →
      ∀ h : Label.{u}, IsSelfVisible (g + J + 1) h → IsShort (g + J + 1) h → ⊥ < h →
      ∀ a : Prof I, I.amalgam.rows.IsLawfulBelow (univ.erase x, g + J + 1) (fun d ↦ a d) →
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + J + 1),
        min (a d) h = min (P (Sum.inl d)) h) →
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (g + J + 1) W ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, g + J + 1), W d = a d) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (g + J + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧ A (withCut W β)

/-- **The state tower lifts from the steps for states on the amalgam**, over a good level read as
a state level readable at the canonical states, up to the grade `m`, when `A` holds with the
cutoff `⊥` and is kept by the state codes and the orbit codes over all fields from `g + 1` on. -/
theorem sTowerLifts_of_amalgam {L : Lvl I g} (hL : L.Good) (hRL : L.toS.ReadableS)
    (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAc : ∀ j, g + 1 ≤ j → ∀ P : CProf I, A P → A (scode j P))
    (hAo : ∀ j, g + 1 ≤ j → ∀ V : CProf I, A V → A (orbitCode j V)) :
    ∀ J₀, g + J₀ ≤ m → STowerAmalgamSteps g A J₀ → STowerLifts L A J₀
  | 0, _, _ => fun J hJ ↦ absurd hJ (Nat.not_lt_zero J)
  | J₀ + 1, hm, hst => by
    have ih := sTowerLifts_of_amalgam hL hRL hA0 hAc hAo J₀ (by omega)
      (fun J hJ ↦ hst J (by omega))
    intro J hJ x hx
    have hgood := sTower_good hL hA0 hAc ih J (by omega) (by omega)
    have hR : (sTower L A J).ReadableS := by
      rcases J with _ | J
      · exact hRL
      · exact (sTower_good hL hA0 hAc ih J (by omega) (by omega)).readableS_next _
    exact hgood.cappedLift_sS hR (by omega) hx hA0
      (SLvl.sCatStep_of_amalgam hgood (hAo _ (by omega)) (hst J hJ x hx))

end Amalgam


/-! ### Readability of the levels from the grade `0` -/

/-- **The level at the grade `0`, read as a state level, is readable at the canonical states**: its
section is the amalgam part of the state, a value of the state. -/
theorem readableS_base₀ : (base₀ I).toS.ReadableS :=
  fun Q _ _ z ↦ isReadableAt_apply Q (Sum.inl z)

/-- **Every level from the grade `0` up to `m`, read as a state level, is readable at the canonical
states** (`ProfileTower.readableS_base₀`, `ProfileTower.Lvl.Good.readableS_toS_next`). -/
theorem readableS_lvlZero : ∀ g, g ≤ m → (lvlZero I g).toS.ReadableS
  | 0, _ => readableS_base₀
  | g + 1, h => (lvlZero_good g (by omega)).readableS_toS_next

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStepLow
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStepTie
-- import VaughtConjecture.Continuation.LowTowerLevel
-- import VaughtConjecture.Continuation.H2General

/-!
# The tie case of the LOW step for every donor

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the LOW step from the
private coatom at the tie); semantic contract, items 3, 4 and 8.

The tie case `StageType.LowStepTie` holds for every LOW family; in particular
`StageType.LowStepTieLow` (the donors whose tops all have grades below `K`) holds.

**The donor face for every LOW family, with no tie premise**
(`StageType.IsLowFamily.exists_raised_of_gap`, in `VaughtConjecture.Continuation.LowGapRaise`).
The ambient donor face, with the gap at the cap, is raised at the frontier through a top cell of the
largest grade of a donor top and spliced with itself above that grade (raising below a gap,
`H2.lawfulAt_raise_below`; the raise of the tops, `StageType.exists_raised_tops`); the capped lift
at the frontier from the root of the private face with this ambient is literal on the root, agrees
with the ambient donor face capped at the cap, and reads every donor top off the root at least at
the frontier.  A LOW family bounds the top grade of the donor by `K`; the tie premise is not used.

**The tie case for every LOW family** (`StageType.IsLowFamily.lowStepTie`,
`StageType.IsLowFamily.lowStepTieLow`, compiled in this repository): from the donor face above.

**The capped lift into the LOW layer, and the LOW level, for every donor**
(`ProfileTower.Lvl.Good.cappedLift_lowS_seed'`, `ProfileTower.Lvl.Good.lowNext'`, compiled in this
repository): the statements of `ProfileTower.Lvl.Good.cappedLift_lowS_seed` and
`ProfileTower.Lvl.Good.lowNext` without the donor top of grade `g + 1`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.StageType

variable {α : Ordinal.{u}} {k K : ℕ} {t' tb : StageType.{u} α (k + 1)} {p : StageType.{u} α k}
  {o r : Fin t'.card}

/-- **The tie case holds at every LOW family**: `StageType.IsLowFamily.exists_raised_of_gap`,
which does not use the tie premise. -/
theorem IsLowFamily.lowStepTie (hF : IsLowFamily K t' tb p o r) :
    LowStepTie K t' tb hF.face_private hF.face_donor o r :=
  fun _ hb hhc _ _ hR hf hag hc htop hlow _ ↦
    hF.exists_raised_of_gap hb hhc hR hf hag hlow hc htop

/-- **The case of a donor without a top of grade `K` holds** at every LOW family
(`StageType.IsLowFamily.lowStepTie`). -/
theorem IsLowFamily.lowStepTieLow (hF : IsLowFamily K t' tb p o r) :
    LowStepTieLow K t' tb hF.face_private hF.face_donor o r :=
  fun _ ↦ hF.lowStepTie

end VaughtConjecture.StageType

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The capped lift from either coatom into the LOW layer for the seed's designations, for every
donor**: `ProfileTower.Lvl.Good.cappedLift_lowS_seed` without a donor top of grade `g + 1`, by
`ProfileTower.Lvl.Good.cappedLift_lowS_seed_of_low` and `StageType.IsLowFamily.lowStepTieLow`. -/
theorem Lvl.Good.cappedLift_lowS_seed' {g : ℕ} {L : Lvl I g} (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS (lowCat I (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).rows.CappedLift
      (X := (univ.erase x, g + 1)) (Y := ((univ : Finset (Fin (m + 2))), g + 1))
      ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_lowS_seed_of_low hgm hs htb
    (StageType.IsLowFamily.lowStepTieLow (hF := ⟨I.isLegal_left, I.isLegal_right,
      I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩)) hx

/-- **The LOW layer over a good level is a good level, for every donor**:
`ProfileTower.Lvl.Good.lowNext` without a donor top of grade `g + 1`, from
`ProfileTower.Lvl.Good.cappedLift_lowS_seed'`. -/
theorem Lvl.Good.lowNext' {g : ℕ} {L : Lvl I g} (hL : L.Good) (hgm : g + 1 ≤ m)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) :
    (L.catNext (lowPred (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).Good :=
  hL.catNext hgm lowPred_withCut_bot fun _ hx ↦ hL.cappedLift_lowS_seed' hgm hs htb hx

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStepLow

/-!
# The LOW step for states, on the amalgam

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the layers of states
above the controllers); semantic contract, items 3, 4 and 8.

Above the controllers the LOW construction indexes the layers by **states**: profiles with a
cutoff (`ProfileTower.CProf`), the cutoff a free field.  The capped lift of a layer of states at a
grade `j` from a coatom reduces, as for `ProfileTower.Lvl.CatStep`, to a statement on the amalgam
alone; for states the catalogue is not normalized, so no orbit code of the profile is taken.

**The step for states** (`ProfileTower.StateCatStep j A x`).  At every state `P` with values in
the code grid at `j`, amalgam part lawful on the grade-`j` cut and satisfying `A`, every cap `h`
self-visible and short at `j` with `⊥ < h`, and every amalgam labelling `a` lawful below the
coatom `univ.erase x` at `j` agreeing there with `P` capped at `h`: some amalgam profile `W`
lawful on the cut, equal to `a` below the coatom and agreeing with `P` capped at `h`, and a cutoff
`β` in the code grid agreeing with that of `P` capped at `h`, with `A (withCut W β)`.

**The step on the amalgam at a positive cap** (`ProfileTower.exists_cutLawful_of_coatom_cap'`,
compiled in this repository): the amalgam form of
`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_cap`, at every grade `0 < j ≤ m`.

**The LOW step for states reduces to its failure mode** (`ProfileTower.LowStateRaise`,
`ProfileTower.stateCatStep_low_of_raise`, compiled in this repository).  For the LOW clause at `K`
(`ProfileTower.lowPred`) with designated fields amalgam cells, take the cutoff
`β = min (P cutoff) h` (in the code grid, `Label.mem_codeGrid_of_le`).  The LOW clause of
`withCut W β` follows from that of `P` (`Label.isLowAt_of_min_eq`) once the frontier condition
holds: if the donor maximum of `W` is below `min (P cutoff) h`, every donor top of `W` is at least
the frontier of `W`.  For the profile `W₀` glued from the coatom (the step on the amalgam at the
cap), this condition fails only when `W₀` is active below the cap and its frontier is above the
cap: the frontier capped at `h` is that of `P`, at most every donor top of `P` by its LOW clause
(`Label.min_frontier_le_of_isLowAt`).  `ProfileTower.LowStateRaise j x` is exactly that case:
some profile lawful on the cut, equal to `W₀` below the coatom and agreeing with `P` capped at
`h`, reads every donor top at least at its frontier.  At the grade `K` it is the tie case (from
the private coatom) and the unserved case (from the donor coatom) of the LOW step.
`ProfileTower.LowStateRepair` is the same conclusion under weaker premises (no code grid, the cap
self-visible at `K` only), so that a repair at `K` applies to truncations of data at `j ≥ K`
(`ProfileTower.LowStateRepair.lowStateRaise`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The step for states -/

variable (I) in
/-- **The step for states** on the amalgam from the coatom `univ.erase x` at the grade `j`, for a
predicate `A` on states: `ProfileTower.Lvl.CatStep` for the catalogue of states, which is not
normalized (see the module docstring).  Open in general. -/
def StateCatStep (j : ℕ) (A : CProf I → Prop) (x : Fin (m + 2)) : Prop :=
  ∀ P : CProf I, (∀ f, P f ∈ codeGrid j (bound I)) → IsCutLawful I j (camal P) → A P →
    ∀ h : Label.{u}, IsSelfVisible j h → IsShort j h → ⊥ < h →
    ∀ a : Prof I, I.amalgam.rows.IsLawfulBelow (univ.erase x, j) (fun d ↦ a d) →
    (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), min (a d) h = min (P (Sum.inl d)) h) →
    ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid j (bound I) ∧
      min β h = min (P (Sum.inr ())) h ∧ A (withCut W β)

/-- **The step on the amalgam at a positive cap**: for `0 < j ≤ m`, a profile `P` lawful on the
grade-`j` cut and a cap `h` self-visible at `j`, every amalgam labelling lawful below a coatom at
`j` and agreeing there with `P` capped at `h` extends to a profile lawful on the cut, agreeing
with `P` capped at `h`: its trace on the common face is lifted into the other coatom in the cap
ball of `P` (bountifulness of the amalgam), and the cells above the cut keep `P`. -/
theorem exists_cutLawful_of_coatom_cap' {j : ℕ} (hj0 : 0 < j) (hjm : j ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {P : Prof I} (hP : IsCutLawful I j P)
    {h : Label.{u}} (hh : IsSelfVisible j h) {a : Prof I}
    (ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, j) fun d ↦ a d)
    (haP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), min (a d) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      ∀ d, min (W d) h = min (P d) h :=
  exists_isCutLawful_of_coatom hj0 hjm hx hh hP ha haP

/-! ### The LOW step for states and its failure mode -/

variable (I) in
/-- **The failure mode of the LOW step for states** at the grade `j` from the coatom
`univ.erase x` (open in general): for a state `P` with values in the code grid, amalgam part lawful
on the grade-`j` cut and LOW at `K`, a cap `h` self-visible and short at `j` with `⊥ < h`, and a
profile `W₀` lawful on the cut agreeing with `P` capped at `h`, active below the cap (its donor
maximum below `min (P cutoff) h`) with frontier above the cap, some profile lawful on the cut,
equal to `W₀` below the coatom and agreeing with `P` capped at `h`, reads every donor top at least
at its frontier. -/
def LowStateRaise (K j : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) (x : Fin (m + 2)) : Prop :=
  ∀ P : CProf I, (∀ f, P f ∈ codeGrid j (bound I)) → IsCutLawful I j (camal P) →
    lowPred K N T o r P → ∀ h : Label.{u}, IsSelfVisible j h → IsShort j h → ⊥ < h →
    ∀ W₀ : Prof I, IsCutLawful I j W₀ → (∀ d, min (W₀ d) h = min (P (Sum.inl d)) h) →
    donorMax N (withCut W₀ ⊥) < min (P (Sum.inr ())) h →
    h < frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) →
    ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = W₀ d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
      ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y

variable (I) in
/-- **The repair of the failure mode** at the grade `j` from the coatom `univ.erase x`: the
conclusion of `ProfileTower.LowStateRaise` under weaker premises (no code grid, the cap only
self-visible at `K`). -/
def LowStateRepair (K j : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (T : Set (Fin I.amalgam.card ⊕ Unit)) (o r : Fin I.amalgam.card) (x : Fin (m + 2)) : Prop :=
  ∀ P : CProf I, IsCutLawful I j (camal P) → lowPred K N T o r P →
    ∀ h : Label.{u}, IsSelfVisible K h → ⊥ < h →
    ∀ W₀ : Prof I, IsCutLawful I j W₀ → (∀ d, min (W₀ d) h = min (P (Sum.inl d)) h) →
    donorMax N (withCut W₀ ⊥) < min (P (Sum.inr ())) h →
    h < frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) →
    ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = W₀ d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
      ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y

/-- The repair gives the failure mode of the step, for `K ≤ j`. -/
theorem LowStateRepair.lowStateRaise {K j : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
    {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {x : Fin (m + 2)}
    (hKj : K ≤ j) (h : LowStateRepair I K j N T o r x) : LowStateRaise I K j N T o r x :=
  fun P _ hPC hPlow h' hh _ hb W₀ hW₀ hW₀P hact hfh ↦
    h P hPC hPlow h' (hh.mono hKj) hb W₀ hW₀ hW₀P hact hfh

variable {K j : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o r : Fin I.amalgam.card}

/-- **The LOW clause of a state from the frontier condition**: for a state `P` LOW at `K`, a cap
`h` self-visible at `K` and a profile `W` agreeing with the amalgam part of `P` capped at `h`
whose donor tops are at least its frontier whenever its donor maximum is below
`min (P cutoff) h`, the state of `W` with the cutoff `min (P cutoff) h` is LOW at `K`
(`Label.isLowAt_of_min_eq`). -/
theorem lowPred_withCut_of_frontier (hN : Sum.inr () ∉ N) (hT : Sum.inr () ∉ T) {P : CProf I}
    (hP : lowPred K N T o r P) {h : Label.{u}} {W : Prof I}
    (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
    (hfr : donorMax N (withCut W ⊥) < min (P (Sum.inr ())) h →
      ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y) :
    lowPred K N T o r (withCut W (min (P (Sum.inr ())) h)) := by
  set u : CProf I := withCut W (min (P (Sum.inr ())) h) with hu
  have hag : ∀ f, min (u f) h = min (P f) h := by
    rintro (d | z)
    · exact hWP d
    · cases z
      change min (min (P (Sum.inr ())) h) h = _
      rw [min_assoc, min_self]
  have hNu : donorMax N u = donorMax N (withCut W ⊥) := donorMax_congr fun f hf ↦ by
    rcases f with d | z
    · rfl
    · cases z; exact absurd hf hN
  refine isLowAt_of_min_eq hP hag (min_le_right _ _) fun hact y hy ↦ ?_
  rw [hNu] at hact
  have h1 := hfr hact y hy
  rcases y with y | z
  · exact h1
  · cases z; exact absurd hy hT

/-- **The LOW step for states from its failure mode.**  For `0 < j ≤ m` and the LOW clause at
`K` with designated fields amalgam cells (`Sum.inr ()` neither a proper donor field nor a donor
top), the step for states (`ProfileTower.StateCatStep`) holds from the coatom `univ.erase x`
given its failure mode (`ProfileTower.LowStateRaise`): glue the coatom data at the cap
(`ProfileTower.exists_cutLawful_of_coatom_cap'`); off the failure mode the glued profile already
satisfies the frontier condition (inactive below the cap, or frontier at most the cap, where the
LOW clause of `P` applies); take the cutoff `min (P cutoff) h`
(`ProfileTower.lowPred_withCut_of_frontier`). -/
theorem stateCatStep_low_of_raise (hj0 : 0 < j) (hjm : j ≤ m) (hKj : K ≤ j)
    (hN : Sum.inr () ∉ N) (hT : Sum.inr () ∉ T) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hR : LowStateRaise I K j N T o r x) :
    StateCatStep I j (lowPred K N T o r) x := by
  intro P hPB hPC hPlow h hh hs hb a ha haP
  obtain ⟨W₀, hW₀, hW₀a, hW₀P⟩ := exists_cutLawful_of_coatom_cap' hj0 hjm hx hPC hh ha haP
  have hhK : IsSelfVisible K h := hh.mono hKj
  -- a profile with the frontier condition, equal to `a` below the coatom
  obtain ⟨W, hW, hWa, hWP, hfr⟩ : ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
      (donorMax N (withCut W ⊥) < min (P (Sum.inr ())) h →
        ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y) := by
    by_cases hact : donorMax N (withCut W₀ ⊥) < min (P (Sum.inr ())) h
    swap
    · exact ⟨W₀, hW₀, hW₀a, hW₀P, fun h' ↦ absurd h' hact⟩
    by_cases hfh : frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) ≤ h
    · refine ⟨W₀, hW₀, hW₀a, hW₀P, fun _ y hy ↦ ?_⟩
      -- the serving state is active and reads every donor top above its frontier
      have hag : ∀ f ∈ N, min (withCut W₀ ⊥ f) h = min (P f) h := by
        rintro (d | z) hf
        · exact hW₀P d
        · cases z; exact absurd hf hN
      have hMh : donorMax N (withCut W₀ ⊥) < h := hact.trans_le (min_le_right _ _)
      have hPact : donorMax N P < P (Sum.inr ()) := by
        rw [← donorMax_eq_of_min_eq hag hMh]
        exact hact.trans_le (min_le_left _ _)
      have hgap := min_frontier_le_of_isLowAt (f := withCut W₀ ⊥) hPlow hPact hhK (hW₀P o)
        (hW₀P r) y hy
      rw [min_eq_left hfh] at hgap
      rcases y with y | z
      · have h2 : frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) ≤ min (W₀ y) h := by
          rw [hW₀P y]; exact le_min hgap hfh
        exact h2.trans (min_le_left _ _)
      · cases z; exact absurd hy hT
    obtain ⟨W, hW, hWW₀, hWP, hfr⟩ :=
      hR P hPB hPC hPlow h hh hs hb W₀ hW₀ hW₀P hact (not_le.mp hfh)
    exact ⟨W, hW, fun d hd ↦ (hWW₀ d hd).trans (hW₀a d hd), hWP, fun _ ↦ hfr⟩
  refine ⟨W, min (P (Sum.inr ())) h, hW, hWa, hWP, ?_, by rw [min_assoc, min_self],
    lowPred_withCut_of_frontier hN hT hPlow hWP hfr⟩
  rcases le_total (P (Sum.inr ())) h with hle | hle
  · rw [min_eq_left hle]; exact hPB _
  · rw [min_eq_right hle]; exact mem_codeGrid_of_le hh hs (hPB _) hle

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateStepBase
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateStep

/-!
# The LOW step for states at the grade of the controllers

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the layer of states at
the grade of the controllers); semantic contract, items 3, 4 and 8.

At the grade `K` of the controllers the failure mode of the LOW step for states
(`ProfileTower.LowStateRaise`) is the situation of the LOW step on the amalgam: a profile `W₀`
lawful on the cut, agreeing with the serving state capped at the cap `h`, active below the cap
with frontier above it.  The repairs are those of the LOW step, now with no open case.

**From the donor coatom** (`ProfileTower.lowStateRaise_donor`, compiled in this repository): the
private face of `W₀` is replaced by a section with frontier at most the cap and the same root
(`StageType.IsSourceGapContextAt.exists_frontier_le_of_unserved`, with the unserved case below the
full grade `StageType.lowStepUnserved_of_le`); the frontier is then at most every donor top (at
most the cap, or below the cap by the LOW clause of the serving state).

**From the private coatom** (`ProfileTower.lowStateRaise_private`, compiled in this repository):
the donor face is replaced by one literal on the root, agreeing with the serving state capped at
the cap and reading every donor top off the root at least at the prescribed frontier
(`StageType.IsLowFamily.exists_raised_of_gap`: the raise of the donor tops through a top of the
largest grade, with the root restored by a capped lift, with no tie premise and no donor raising);
the root tops are at least the frontier by the strict source gaps.

**The step for states at `K`** (`ProfileTower.stateCatStep_low_seed`, compiled in this repository):
for the LOW designations of a seed whose private context is a source-gap context of grade
`K = g + 1 ≤ m` with the lost point last and whose donor has top grade at most `K`, the step for
states (`ProfileTower.StateCatStep`) holds at `K` from both coatoms, with no open hypothesis.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
  {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {g : ℕ}

/-- **The repair of the failure mode of the LOW step for states at `K`, from the donor
coatom** (`ProfileTower.LowStateRepair`).  For the
private context a source-gap context of grade `g + 1 ≤ m` with the lost point last, owner and lost
top the copies `o`, `r`, the proper donor fields and the donor tops cells below the donor coatom,
and the proper root cells proper donor fields: the private face of `W₀` is lowered to frontier at
most the cap with the same root (`StageType.lowStepUnserved_of_le`). -/
theorem lowStateRaise_donor (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N) :
    LowStateRepair I (g + 1) (g + 1) N T o r (Fin.castSucc (Fin.last m)) := by
  classical
  intro P hPC hPlow h hh hb A hA hAP hact hfh
  have hU := StageType.lowStepUnserved_of_le I.isLegal_left hs hgm I.restrictFace_face_left
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ A d := hA.1
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ A d := hA.2
  have hfinish (W : Prof I) (hWC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ W d)
      (hWD : ∀ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : ∀ x ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤
        withCutoff W ⊥ x) :
      ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase (Fin.castSucc (Fin.last m)), g + 1),
          W d = A d) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
        ∀ y ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y :=
    ⟨W, ⟨hWC, (Rows.isLawfulBelow_congr fun d hd ↦ hWD d hd).mpr hAlD⟩, hWD, hWP, hfr⟩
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
  refine hfinish W hWC hWD hWP fun x hx ↦ ?_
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


/-- **The repair of the failure mode of the LOW step for states at `K`, from the private
coatom** (`ProfileTower.LowStateRepair`).  For the
private context a source-gap context of grade `g + 1 ≤ m` with the lost point last, the donor of
top grade at most `g + 1`, owner and lost top the copies `o`, `r`, the donor tops the copies of the
tops of the donor, the copies of the proper donor cells of grade at most `g + 1` proper donor
fields, and the proper donor fields below the donor coatom: the donor face is raised
(`StageType.IsLowFamily.exists_raised_of_gap`). -/
theorem lowStateRaise_private {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1)
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, g + 1))
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ g + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N) :
    LowStateRepair I (g + 1) (g + 1) N T o r (Fin.last (m + 1)) := by
  classical
  intro P hPC hPlow h hh hb A hA hAP hact hfh
  have hPD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ P (Sum.inl d) := hPC.2
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, g + 1) fun d ↦ A d := hA.1
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ A d := hA.2
  have hfinish (W : Prof I) (hWD : I.amalgam.rows.IsLawfulBelow (coatD, g + 1) fun d ↦ W d)
      (hWC : ∀ d ∈ I.amalgam.toCellScheme.below (coatC, g + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : ∀ x ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤
        withCutoff W ⊥ x) :
      ∃ W : Prof I, IsCutLawful I (g + 1) W ∧
        (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase (Fin.last (m + 1)), g + 1), W d = A d) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
        ∀ y ∈ T, frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y :=
    ⟨W, ⟨(Rows.isLawfulBelow_congr fun d hd ↦ hWC d hd).mpr hAlC, hWD⟩, hWC, hWP, hfr⟩
  have hMh : donorMax N (withCutoff A ⊥) < h := hact.trans_le (min_le_right _ _)
  have hNP : ∀ f ∈ N, P f = withCutoff A ⊥ f := by
    intro f hf
    obtain ⟨e, rfl, -⟩ := hNQ f hf
    exact eq_of_min_eq_of_lt (hAP e) ((le_donorMax (a := withCutoff A ⊥) hf).trans_lt hMh)
  have hPact : donorMax N P < P (Sum.inr ()) := by
    rw [donorMax_congr hNP]
    exact hact.trans_le (min_le_left _ _)
  set c := frontier (g + 1) (Sum.inl o) (Sum.inl r) (withCutoff A ⊥) with hc_def
  have hgap : ∀ x ∈ T, min c h ≤ P x := fun x hx ↦
    min_frontier_le_of_isLowAt hPlow hPact hh (hAP o) (hAP r) x hx
  have hhc : h < c := hfh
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
    hF.exists_raised_of_gap hb hhc hR hf hag hlow hcf htop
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
  refine hfinish W hWD hWC hWP fun x hx ↦ ?_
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


/-- **The repair at `K` for the LOW designations of a seed**, over the proper donor fields of grade
at most `K` (`ProfileTower.lowStateRaise_private`, `ProfileTower.lowStateRaise_donor`), from both
coatoms. -/
theorem lowStateRepair_seed (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    LowStateRepair I (g + 1) (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o') (StageType.faceCell I.restrictFace_left r')
      x := by
  classical
  have hNQ : ∀ f ∈ lowN I (g + 1), ∃ d, f = Sum.inl d ∧
      d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    exact ⟨_, rfl, faceCell_right_mem_below (mem_filter.mp ht).2.2⟩
  have hTQ : ∀ f ∈ lowT I, ∃ d, f = Sum.inl d ∧
      d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) := by
    rintro f ⟨t, ht, rfl⟩
    exact ⟨_, rfl, faceCell_right_mem_below (StageType.topGrade_le_iff.mp htb t ht)⟩
  have hNroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ lowN I (g + 1) := by
    intro i hi hl hit
    obtain ⟨y, rfl⟩ := StageType.exists_faceCell_eq_of_last_notMem I.restrictFace_face_left hl
    rw [StageType.faceCell_faceCell I.restrictFace_left I.restrictFace_right
      I.restrictFace_face_left I.restrictFace_face_right y]
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · rw [StageType.label_faceCell, ← StageType.label_faceCell I.restrictFace_face_left y]
      exact hit
    · rw [StageType.grade_faceCell, ← StageType.grade_faceCell I.restrictFace_face_left y]
      exact hi
  simp only [Pts, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact lowStateRaise_private hs htb rfl rfl hNQ (fun f hf ↦ hf) (fun t ht ↦ ⟨t, ht, rfl⟩)
      fun t ht htK ↦ mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht, htK⟩, rfl⟩
  · exact lowStateRaise_donor hgm hs rfl rfl hNQ hTQ hNroot

/-- **The LOW step for states at the grade of the controllers**, for the LOW designations of a
seed (`ProfileTower.lowN`, `ProfileTower.lowT`, the copies of the owner and the lost top), when the
private context is a source-gap context of grade `g + 1 ≤ m` with the lost point last and the
donor has top grade at most `g + 1`: the step for states holds from both coatoms
(`ProfileTower.stateCatStep_low_of_raise`, `ProfileTower.lowStateRaise_donor`,
`ProfileTower.lowStateRaise_private`, through `ProfileTower.lowStateRepair_seed`). -/
theorem stateCatStep_low_seed (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    StateCatStep I (g + 1) (lowPred (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r')) x := by
  classical
  have hN : Sum.inr () ∉ lowN I (g + 1) := fun hf ↦ by
    obtain ⟨t, -, ht⟩ := mem_image.mp hf
    cases ht
  have hT : Sum.inr () ∉ lowT I := fun hf ↦ by
    obtain ⟨t, -, ht⟩ := hf
    cases ht
  exact stateCatStep_low_of_raise (Nat.succ_pos g) hgm le_rfl hN hT hx
    ((lowStateRepair_seed hgm hs htb hx).lowStateRaise le_rfl)

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateStepAbove
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateStepBase

/-!
# The LOW step for states above the controllers, below the cap

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the layers of states
above the controllers); semantic contract, items 3, 4 and 8.

The LOW clause reads only fields of grade at most `K` (the owner, the lost top, the proper donor
fields, the donor tops).  At a grade `j > K` the failure mode of the LOW step for states
(`ProfileTower.LowStateRaise`) is repaired at the grade `K` and kept above `K`, provided the
cells of grade in `(K, j]` carry labels at most the cap.

**Splicing above a grade, below the cap** (`CellScheme.Rows.isLawfulBelow_splice_of_le_cap`,
compiled in this repository).  Let `V` be lawful below `(B, j)` and `h` a label with `V`
at most `h` at every cell below `(B, j)` of grade in `(K, j]`.  A labelling `U` lawful below
`(B, K)`, equal to `V` where `V` is below `h` and at least `h` where `V` is at least `h`, spliced
with `V` above `K`, is lawful below `(B, j)`.  At a cell `s` of grade in `(K, j]` the locality is
that of `V`: `V s ≤ h`, and capping at `V s` erases every change (a changed cell carries labels at
least `h` in both).  The order and availability laws hold grade by grade.  (The strict form at the
faces is `H2.lawfulAt_raise_below`; here the gap may be attained, `V s ≤ h`.)

**The repair above the controllers below the cap** (`ProfileTower.lowStateRepair_of_le_cap`,
compiled in this repository).  At a grade `j ≥ K`, with the designated fields of grade at most `K`:
given the repair at `K` (`ProfileTower.LowStateRepair` at `(K, K)`, compiled for the LOW
designations of a seed in `VaughtConjecture.Continuation.LowStateStepBase`), every instance of the
failure mode at `j` whose profile `W₀` is at most the cap at every cell of grade in `(K, j]` is
repaired: the repair of the truncation at `K`, spliced with `W₀` above `K`.  It agrees with the
state capped at the cap (the repair does at grades at most `K`, `W₀` above), equals `W₀` below the
coatom, and its frontier and donor tops are those of the repair.

**Not claimed.**  The failure mode at `j > K` when `W₀` has a cell of grade in `(K, j]` above the
cap is open: a cell of grade in `(K, j]` read above the cap may read a donor top below its own
label, so the tops cannot be raised without moving it, and the frontier is self-visible at `K`,
not at `j`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.CellScheme.Rows

open Finset Label

variable {ι β : Type*} {D : CellScheme ι β} {R : D.Rows.{u}}

/-- **Splicing above a grade, below the cap.**  For `V` lawful below `(B, j)` and at
most `h` at every cell below `(B, j)` of grade in `(K, j]`, and `U` lawful below `(B, K)`, equal to
`V` at every cell below `(B, K)` that `V` reads below `h`, and at least `h` at every cell below
`(B, K)` that `V` reads at least at `h`: the labelling equal to `U` at the cells of grade at most
`K` and to `V` at the others is lawful below `(B, j)`.  Locality at a cell `s` of grade in
`(K, j]`: `V s ≤ h`, and at a cell `d` below `s` with `V d ≥ h` both `U d` and `V d` are at least
`h ≥ V s`, so both minima are `V s`. -/
theorem isLawfulBelow_splice_of_le_cap {B : Finset β} {K j : ℕ} {h : Label.{u}}
    {U V : ι → Label.{u}} (hU : R.IsLawfulBelow (B, K) fun d ↦ U d)
    (hV : R.IsLawfulBelow (B, j) fun d ↦ V d)
    (hmid : ∀ d ∈ D.below (B, j), K < D.grade d → V d ≤ h)
    (hlo : ∀ d ∈ D.below (B, K), V d < h → U d = V d)
    (hhi : ∀ d ∈ D.below (B, K), h ≤ V d → h ≤ U d) :
    R.IsLawfulBelow (B, j) fun d ↦ if D.grade d ≤ K then U d else V d := by
  classical
  obtain ⟨hUo, hUl, hUa⟩ := isLawfulBelow_iff_forall.mp hU
  obtain ⟨hVo, hVl, hVa⟩ := isLawfulBelow_iff_forall.mp hV
  have hmemK {d : ι} (hd : d ∈ D.below (B, j)) (hdK : D.grade d ≤ K) : d ∈ D.below (B, K) :=
    ⟨hd.1, hdK⟩
  refine (isLawfulBelow_iff_forall (w := fun d ↦ if D.grade d ≤ K then U d else V d)).mpr
    ⟨fun d hd ↦ ?_, fun s hs ↦ ?_, fun s u hu hsu hg ↦ ?_⟩
  · split_ifs with hdK
    · exact hUo d (hmemK hd hdK)
    · exact hVo d hd
  · by_cases hsK : D.grade s ≤ K
    · have he : (fun d : D.below (D.gradedIndex s) ↦
          min (if D.grade d.1 ≤ K then U d.1 else V d.1) (if D.grade s ≤ K then U s else V s)) =
          fun d ↦ min (U d.1) (U s) := by
        funext d
        have hdK : D.grade d.1 ≤ K := d.2.2.trans hsK
        rw [ite_eq_left hdK, ite_eq_left hsK]
      rw [he]
      exact hUl s (hmemK hs hsK)
    · have hVs : V s ≤ h := hmid s hs (not_le.mp hsK)
      have he : (fun d : D.below (D.gradedIndex s) ↦
          min (if D.grade d.1 ≤ K then U d.1 else V d.1) (if D.grade s ≤ K then U s else V s)) =
          fun d ↦ min (V d.1) (V s) := by
        funext d
        rw [ite_eq_right hsK]
        split_ifs with hdK
        · have hdB : d.1 ∈ D.below (B, K) := hmemK (mem_below_of_le d.2 hs) hdK
          rcases lt_or_ge (V d.1) h with hd | hd
          · rw [hlo d.1 hdB hd]
          · rw [min_eq_right (hVs.trans (hhi d.1 hdB hd)), min_eq_right (hVs.trans hd)]
        · rfl
      rw [he]
      exact hVl s hs
  · have hgv (v : ι) (hv : D.gradedIndex v = D.gradedIndex u) : D.grade v = D.grade u :=
      congrArg Prod.snd hv
    by_cases huK : D.grade u ≤ K
    · obtain ⟨v, hv, hle⟩ := hUa s u (hmemK hu huK) hsu hg
      refine ⟨v, hv, ?_⟩
      rw [ite_eq_left (hg ▸ huK), ite_eq_left ((hgv v hv).trans_le huK)]
      exact hle
    · obtain ⟨v, hv, hle⟩ := hVa s u hu hsu hg
      refine ⟨v, hv, ?_⟩
      rw [ite_eq_right (hg ▸ huK), ite_eq_right (by rw [hgv v hv]; exact huK)]
      exact hle

end VaughtConjecture.CellScheme.Rows

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- A profile lawful on the grade-`j` cut is lawful on the grade-`K` cut, `K ≤ j`. -/
theorem IsCutLawful.mono' {K j : ℕ} (hKj : K ≤ j) {W : Prof I} (hW : IsCutLawful I j W) :
    IsCutLawful I K W :=
  ⟨hW.1.mono (X := (coatC, K)) ⟨subset_rfl, hKj⟩, hW.2.mono (X := (coatD, K)) ⟨subset_rfl, hKj⟩⟩

variable {K j : ℕ} {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o r : Fin I.amalgam.card}

/-- **The repair above the controllers, below the cap.**  For `K ≤ j`, the owner, the lost top
and the donor tops amalgam cells of grade at most `K`, and the repair at `K` from the coatom
`univ.erase x` (`ProfileTower.LowStateRepair` at `(K, K)`): every instance of the failure mode at
`j` (a state `P` lawful on the grade-`j` cut and LOW, a cap `h` self-visible at `K`, a profile `W₀`
lawful on the grade-`j` cut agreeing with `P` capped at `h`, active below the cap, with frontier
above the cap) whose profile `W₀` is at most `h` at every cell of grade in `(K, j]` is repaired at
`j`: the repair of the truncation at `K`, spliced with `W₀` above `K`
(`CellScheme.Rows.isLawfulBelow_splice_of_le_cap` on both coatoms). -/
theorem lowStateRepair_of_le_cap (hKj : K ≤ j) {x : Fin (m + 2)}
    (hoK : I.amalgam.toCellScheme.grade o ≤ K) (hrK : I.amalgam.toCellScheme.grade r ≤ K)
    (hTK : ∀ y ∈ T, ∃ d, y = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ K)
    (hrep : LowStateRepair I K K N T o r x) {P : CProf I} (hPC : IsCutLawful I j (camal P))
    (hPlow : lowPred K N T o r P) {h : Label.{u}} (hh : IsSelfVisible K h) (hb : ⊥ < h)
    {W₀ : Prof I} (hW₀ : IsCutLawful I j W₀) (hW₀P : ∀ d, min (W₀ d) h = min (P (Sum.inl d)) h)
    (hact : donorMax N (withCut W₀ ⊥) < min (P (Sum.inr ())) h)
    (hfh : h < frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥))
    (hle : ∀ d, K < I.amalgam.toCellScheme.grade d → I.amalgam.toCellScheme.grade d ≤ j →
      W₀ d ≤ h) :
    ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = W₀ d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
      ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y := by
  classical
  obtain ⟨WK, hWK, hWKW₀, hWKP, hWKfr⟩ := hrep P (hPC.mono' hKj) hPlow h hh hb W₀
    (hW₀.mono' hKj) hW₀P hact hfh
  set W : Prof I := fun d ↦ if I.amalgam.toCellScheme.grade d ≤ K then WK d else W₀ d with hW
  have hWle (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ K) : W d = WK d :=
    ite_eq_left hd
  have hWgt (d : Fin I.amalgam.card) (hd : ¬ I.amalgam.toCellScheme.grade d ≤ K) : W d = W₀ d :=
    ite_eq_right hd
  -- `WK` and `W₀` agree capped at `h`
  have hag (d : Fin I.amalgam.card) : min (WK d) h = min (W₀ d) h := (hWKP d).trans (hW₀P d).symm
  have hlo (d : Fin I.amalgam.card) (hd : W₀ d < h) : WK d = W₀ d :=
    eq_of_min_eq_of_lt (hag d).symm hd
  have hhi (d : Fin I.amalgam.card) (hd : h ≤ W₀ d) : h ≤ WK d := by
    have h1 := hag d
    rw [min_eq_right hd] at h1
    exact min_eq_right_iff.mp h1
  have hcut (B : Finset (Fin (m + 2))) (hWKB : I.amalgam.rows.IsLawfulBelow (B, K) fun d ↦ WK d)
      (hW₀B : I.amalgam.rows.IsLawfulBelow (B, j) fun d ↦ W₀ d) :
      I.amalgam.rows.IsLawfulBelow (B, j) fun d ↦ W d :=
    Rows.isLawfulBelow_splice_of_le_cap hWKB hW₀B (fun d hd hKd ↦ hle d hKd hd.2)
      (fun d _ hd ↦ hlo d hd) fun d _ hd ↦ hhi d hd
  refine ⟨W, ⟨hcut _ hWK.1 hW₀.1, hcut _ hWK.2 hW₀.2⟩, fun d hd ↦ ?_, fun d ↦ ?_, ?_⟩
  · by_cases hdK : I.amalgam.toCellScheme.grade d ≤ K
    · rw [hWle d hdK]; exact hWKW₀ d ⟨hd.1, hdK⟩
    · exact hWgt d hdK
  · by_cases hdK : I.amalgam.toCellScheme.grade d ≤ K
    · rw [hWle d hdK]; exact hWKP d
    · rw [hWgt d hdK]; exact hW₀P d
  · intro y hy
    have hfr : frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) =
        frontier K (Sum.inl o) (Sum.inl r) (withCut WK ⊥) := by
      unfold Label.frontier
      change min (W o) (visibilityReplace K K (W r)) = min (WK o) (visibilityReplace K K (WK r))
      rw [hWle o hoK, hWle r hrK]
    obtain ⟨d, rfl, hdK⟩ := hTK y hy
    rw [hfr]
    change _ ≤ W d
    rw [hWle d hdK]
    exact hWKfr _ hy

/-- **The LOW step for states at a grade `j ≥ K`, for the states below the cap above `K`.**  For
`0 < j ≤ m`, `K ≤ j`, the designated fields amalgam cells (`Sum.inr ()` neither a proper donor field
nor a donor top) with the owner, the lost top and the donor tops of grade at most `K`, and the
repair at `K` from the coatom `univ.erase x`: the conclusion of `ProfileTower.StateCatStep` at `j`
holds at every state `P` whose labels at the cells of grade in `(K, j]` are below the cap `h`.
The glued profile `W₀` (`ProfileTower.exists_cutLawful_of_coatom_cap'`) then equals `P` there,
so the failure mode is repaired by `ProfileTower.lowStateRepair_of_le_cap`; the rest is the proof
of `ProfileTower.stateCatStep_low_of_raise`. -/
theorem stateCatStep_low_of_lt_cap (hj0 : 0 < j) (hjm : j ≤ m) (hKj : K ≤ j)
    (hN : Sum.inr () ∉ N) (hT : Sum.inr () ∉ T) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hoK : I.amalgam.toCellScheme.grade o ≤ K) (hrK : I.amalgam.toCellScheme.grade r ≤ K)
    (hTK : ∀ y ∈ T, ∃ d, y = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ K)
    (hrep : LowStateRepair I K K N T o r x) (P : CProf I) (hPB : ∀ f, P f ∈ codeGrid j (bound I))
    (hPC : IsCutLawful I j (camal P)) (hPlow : lowPred K N T o r P) (h : Label.{u})
    (hh : IsSelfVisible j h) (hs : IsShort j h) (hb : ⊥ < h)
    (hPh : ∀ d, K < I.amalgam.toCellScheme.grade d → I.amalgam.toCellScheme.grade d ≤ j →
      P (Sum.inl d) < h)
    (a : Prof I) (ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, j) (fun d ↦ a d))
    (haP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j),
      min (a d) h = min (P (Sum.inl d)) h) :
    ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid j (bound I) ∧
      min β h = min (P (Sum.inr ())) h ∧ lowPred K N T o r (withCut W β) := by
  obtain ⟨W₀, hW₀, hW₀a, hW₀P⟩ := exists_cutLawful_of_coatom_cap' hj0 hjm hx hPC hh ha haP
  have hhK : IsSelfVisible K h := hh.mono hKj
  obtain ⟨W, hW, hWa, hWP, hfr⟩ : ∃ W : Prof I, IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧
      (donorMax N (withCut W ⊥) < min (P (Sum.inr ())) h →
        ∀ y ∈ T, frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) ≤ withCut W ⊥ y) := by
    by_cases hact : donorMax N (withCut W₀ ⊥) < min (P (Sum.inr ())) h
    swap
    · exact ⟨W₀, hW₀, hW₀a, hW₀P, fun h' ↦ absurd h' hact⟩
    by_cases hfh : frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) ≤ h
    · refine ⟨W₀, hW₀, hW₀a, hW₀P, fun _ y hy ↦ ?_⟩
      have hag : ∀ f ∈ N, min (withCut W₀ ⊥ f) h = min (P f) h := by
        rintro (d | z) hf
        · exact hW₀P d
        · cases z; exact absurd hf hN
      have hMh : donorMax N (withCut W₀ ⊥) < h := hact.trans_le (min_le_right _ _)
      have hPact : donorMax N P < P (Sum.inr ()) := by
        rw [← donorMax_eq_of_min_eq hag hMh]
        exact hact.trans_le (min_le_left _ _)
      have hgap := min_frontier_le_of_isLowAt (f := withCut W₀ ⊥) hPlow hPact hhK (hW₀P o)
        (hW₀P r) y hy
      rw [min_eq_left hfh] at hgap
      rcases y with y | z
      · have h2 : frontier K (Sum.inl o) (Sum.inl r) (withCut W₀ ⊥) ≤ min (W₀ y) h := by
          rw [hW₀P y]; exact le_min hgap hfh
        exact h2.trans (min_le_left _ _)
      · cases z; exact absurd hy hT
    -- above `K` the glued profile is the state, below the cap
    have hle (d : Fin I.amalgam.card) (hKd : K < I.amalgam.toCellScheme.grade d)
        (hdj : I.amalgam.toCellScheme.grade d ≤ j) : W₀ d ≤ h :=
      (eq_of_min_eq_of_lt (hW₀P d).symm (hPh d hKd hdj)).le.trans (hPh d hKd hdj).le
    obtain ⟨W, hW, hWW₀, hWP, hfr⟩ := lowStateRepair_of_le_cap hKj hoK hrK hTK hrep hPC hPlow
      hhK hb hW₀ hW₀P hact (not_le.mp hfh) hle
    exact ⟨W, hW, fun d hd ↦ (hWW₀ d hd).trans (hW₀a d hd), hWP, fun _ ↦ hfr⟩
  refine ⟨W, min (P (Sum.inr ())) h, hW, hWa, hWP, ?_, by rw [min_assoc, min_self],
    lowPred_withCut_of_frontier hN hT hPlow hWP hfr⟩
  rcases le_total (P (Sum.inr ())) h with hle | hle
  · rw [min_eq_left hle]; exact hPB _
  · rw [min_eq_right hle]; exact mem_codeGrid_of_le hh hs (hPB _) hle

/-- **The LOW step for states at every grade `j ∈ [K, m]` for the LOW designations of a seed, for
the states below the cap above `K`**: `ProfileTower.stateCatStep_low_of_lt_cap` with the repair
at `K = g + 1` from both coatoms (`ProfileTower.lowStateRaise_private`,
`ProfileTower.lowStateRaise_donor`), when the private context is a source-gap context of grade
`g + 1 ≤ m` with the lost point last and the donor has top grade at most `g + 1`. -/
theorem stateCatStep_low_seed_of_lt_cap {g : ℕ} (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) (hKj : g + 1 ≤ j) (hjm : j ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (P : CProf I)
    (hPB : ∀ f, P f ∈ codeGrid j (bound I)) (hPC : IsCutLawful I j (camal P))
    (hPlow : lowPred (g + 1) (lowN I (g + 1)) (lowT I) (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r') P) (h : Label.{u})
    (hh : IsSelfVisible j h) (hsh : IsShort j h) (hb : ⊥ < h)
    (hPh : ∀ d, g + 1 < I.amalgam.toCellScheme.grade d → I.amalgam.toCellScheme.grade d ≤ j →
      P (Sum.inl d) < h)
    (a : Prof I) (ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, j) (fun d ↦ a d))
    (haP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j),
      min (a d) h = min (P (Sum.inl d)) h) :
    ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I j W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, j), W d = a d) ∧
      (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid j (bound I) ∧
      min β h = min (P (Sum.inr ())) h ∧
      lowPred (g + 1) (lowN I (g + 1)) (lowT I) (StageType.faceCell I.restrictFace_left o')
        (StageType.faceCell I.restrictFace_left r') (withCut W β) := by
  classical
  have hNQ : ∀ f ∈ lowN I (g + 1), ∃ d, f = Sum.inl d ∧
      d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    exact ⟨_, rfl, faceCell_right_mem_below (mem_filter.mp ht).2.2⟩
  have hTQ : ∀ f ∈ lowT I, ∃ d, f = Sum.inl d ∧
      d ∈ I.amalgam.toCellScheme.below (coatD, g + 1) := by
    rintro f ⟨t, ht, rfl⟩
    exact ⟨_, rfl, faceCell_right_mem_below (StageType.topGrade_le_iff.mp htb t ht)⟩
  have hNroot : ∀ i, I.left.toCellScheme.grade i ≤ g + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ lowN I (g + 1) := by
    intro i hi hl hit
    obtain ⟨y, rfl⟩ := StageType.exists_faceCell_eq_of_last_notMem I.restrictFace_face_left hl
    rw [StageType.faceCell_faceCell I.restrictFace_left I.restrictFace_right
      I.restrictFace_face_left I.restrictFace_face_right y]
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · rw [StageType.label_faceCell, ← StageType.label_faceCell I.restrictFace_face_left y]
      exact hit
    · rw [StageType.grade_faceCell, ← StageType.grade_faceCell I.restrictFace_face_left y]
      exact hi
  have hN : Sum.inr () ∉ lowN I (g + 1) := fun hf ↦ by obtain ⟨d, hd, -⟩ := hNQ _ hf; cases hd
  have hT : Sum.inr () ∉ lowT I := fun hf ↦ by obtain ⟨d, hd, -⟩ := hTQ _ hf; cases hd
  have hoK : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left o') ≤ g + 1 := by
    rw [StageType.grade_faceCell]; exact hs.grade_owner.le
  have hrK : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left r') ≤ g + 1 := by
    rw [StageType.grade_faceCell]
    exact hs.topGrade_eq ▸ StageType.grade_le_topGrade hs.label_lost
  have hTK : ∀ y ∈ lowT I, ∃ d, y = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ g + 1 :=
    fun y hy ↦ by
      obtain ⟨d, rfl, hd⟩ := hTQ y hy
      exact ⟨d, rfl, hd.2⟩
  have hrep : LowStateRepair I (g + 1) (g + 1) (lowN I (g + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r') x := by
    simp only [Pts, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lowStateRaise_private hs htb rfl rfl hNQ (fun f hf ↦ hf) (fun t ht ↦ ⟨t, ht, rfl⟩)
        fun t ht htK ↦ mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht, htK⟩, rfl⟩
    · exact lowStateRaise_donor hgm hs rfl rfl hNQ hTQ hNroot
  exact stateCatStep_low_of_lt_cap (by omega) hjm hKj hN hT hx hoK hrK hTK hrep P hPB hPC hPlow h
    hh hsh hb hPh a ha haP

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowPaddedStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowDisplayLayer
-- import VaughtConjecture.Continuation.LowStateStepAbove

/-!
# The LOW step for states over the proper donor fields of every grade

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the layers of states
above the controllers); semantic contract, items 3, 4 and 8.

The LOW clause of the state catalogues (`ProfileTower.lowPred`) takes its donor maximum over a set
of proper donor fields.  Over the proper donor fields of grade at most `K` (`ProfileTower.lowN`)
the step for states above `K` meets the rigid and the held readings of
`VaughtConjecture.Continuation.LowStateContract`.  This file takes the donor maximum over the
proper donor fields of **every** grade (`ProfileTower.lowNAll`), as the display itself does
(`StageType.properDonorFields`).

**The orbit code keeps the clause** (`ProfileTower.lowPred_orbitCode`, compiled in this
repository): the orbit map over all fields is a witness with suppressor `⊤` at `K`, whatever the
fields of the donor maximum.  The state code of the state tower (`ProfileTower.scode`) splices
the fields above its grade to `⊥` first, and that splice does not keep the clause
(`ProfileTower.not_lowPred_scode_of_high`); a tower whose code is the orbit code of the state
itself keeps it.

**The root above the donor maximum is excluded** (`ProfileTower.not_donorMax_lt_of_subset_coatD`,
compiled in this repository; not used by the step).  Both the rigid and the held configurations
ask a copy `u` of a cell below both coatoms, of the grade of the layer, read above the donor
maximum of the serving state.  Over every grade such a cell above the top grade of the donor is a
proper donor field (`ProfileTower.mem_lowNAll_of_subset_coatD`); capped agreement with a state
active below the cap reads it at the value of the state, at most the donor maximum.

**The step from the repair at `K`** (`ProfileTower.LowStateRepair.of_subset`,
`ProfileTower.lowStateRaise_of_repair`, compiled in this repository).  A repair of the failure mode
at `K` for a smaller set of proper donor fields is one for a larger set: the serving state is
active over the larger set, so its donor tops are at least its cutoff and its frontier, and its
cutoff lowered to the cap makes it LOW over the smaller set.  The failure mode at a grade `j ≥ K`
is then repaired by the repair at `K` on the profile cut at `K`, lifted on the other coatom from
`K` to `j` at the cap (bountifulness of the amalgam), the cells below both coatoms of grade in
`(K, j]` being proper donor fields below the cap and so fixed by the cap.  Every cell of grade at
most `K` carries the repair at `K`: the frontier and the donor tops are those of the repair.

**The step for the seed at every grade from `K` on** (`ProfileTower.stateCatStep_lowAll_seed`,
compiled in this repository): for the LOW designations of a seed whose private context is a
source-gap context of grade `K = g + 1 ≤ m` with the lost point last and whose donor has top grade
at most `K`, the step for states (`ProfileTower.StateCatStep`) holds at every grade
`j ∈ [K, m]` from both coatoms, for the clause over the proper donor fields of every grade, with
no hypothesis: the repairs at `K` are `ProfileTower.lowStateRaise_private` and
`ProfileTower.lowStateRaise_donor`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The orbit code keeps the clause -/

/-- **The orbit code over all fields keeps the LOW clause** at every grade `j ≥ K`, for every set
of proper donor fields. -/
theorem lowPred_orbitCode {K j : ℕ} (hj : K ≤ j) {N : Finset (Fin I.amalgam.card ⊕ Unit)}
    {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {P : CProf I}
    (h : lowPred K N T o r P) : lowPred K N T o r (orbitCode j P) :=
  h.map (isWitness_orbitMap j P) (stepSuppressor_of_le hj)

/-! ### The root above the donor maximum is excluded -/

/-- **A proper donor field below the cap is read at the state**: for a state `P` with donor
maximum below the cap `h`, every labelling agreeing with `P` capped at `h` at a proper donor field
`u` reads it at most at the donor maximum.  Not used by the step for states; the form of the
exclusion is `ProfileTower.not_donorMax_lt_of_subset_coatD`. -/
theorem not_donorMax_lt_of_mem {N : Finset (Fin I.amalgam.card ⊕ Unit)} {P : CProf I}
    {h : Label.{u}} (hMh : donorMax N P < h) {a : Prof I} {u : Fin I.amalgam.card}
    (hu : Sum.inl u ∈ N) (hau : min (a u) h = min (P (Sum.inl u)) h) :
    ¬ donorMax N P < a u := by
  have hPu : P (Sum.inl u) ≤ donorMax N P := le_donorMax hu
  have hau' : a u = P (Sum.inl u) := eq_of_min_eq_of_lt hau.symm (hPu.trans_lt hMh)
  rw [hau']
  exact not_lt.mpr hPu

/-- **A cell on the donor coatom above the top grade of the donor is a proper donor field of the
seed.** -/
theorem mem_lowNAll_of_subset_coatD {K : ℕ} (htb : I.right.topGrade ≤ K) {d : Fin I.amalgam.card}
    (hd : I.amalgam.toCellScheme.scope d ⊆ coatD) (hK : K < I.amalgam.toCellScheme.grade d) :
    Sum.inl d ∈ lowNAll I := by
  classical
  obtain ⟨t, rfl⟩ := StageType.exists_faceCell_eq I.restrictFace_right
    (Scheme.mem_visibleCells.mpr fun z hz ↦ by
      obtain ⟨a, -, ha⟩ := mem_map.mp (Coatom.univ_map_right.ge (hd hz))
      exact ⟨a, ha⟩)
  refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, fun ht ↦ ?_⟩, rfl⟩
  have := StageType.topGrade_le_iff.mp htb t ht
  rw [StageType.grade_faceCell] at hK
  omega

/-- **The rigid and held configurations are excluded over every grade**: for a state `P` with
donor maximum over the proper donor fields of every grade below the cap `h`, no labelling agreeing
with `P` capped at `h` reads a cell on the donor coatom above the top grade of the donor (in
particular a cell below both coatoms at a grade above `K`) above that donor maximum.  This is the
hypothesis `donorMax Nf P < a u` of `ProfileTower.SLvl.Good.not_cappedLift_sS_of_rigid` and
`ProfileTower.SLvl.Good.not_cappedLift_sS_of_held` over every grade; it is not used by the step
for states, which needs only `ProfileTower.mem_lowNAll_of_subset_coatD`. -/
theorem not_donorMax_lt_of_subset_coatD {K : ℕ} (htb : I.right.topGrade ≤ K) {P : CProf I}
    {h : Label.{u}} (hMh : donorMax (lowNAll I) P < h) {a : Prof I} {u : Fin I.amalgam.card}
    (hu : I.amalgam.toCellScheme.scope u ⊆ coatD) (hK : K < I.amalgam.toCellScheme.grade u)
    (hau : min (a u) h = min (P (Sum.inl u)) h) : ¬ donorMax (lowNAll I) P < a u :=
  not_donorMax_lt_of_mem hMh (mem_lowNAll_of_subset_coatD htb hu hK) hau

/-! ### The repair over a larger set of proper donor fields -/

variable {K j : ℕ} {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card}

/-- **A repair at `(K, j)` over a set of proper donor fields is one over every larger set**, the
donor tops and the fields amalgam cells: the serving state, active over the larger set, has its
donor tops at least its cutoff and its frontier; with its cutoff lowered to the cap it is LOW over
the smaller set. -/
theorem LowStateRepair.of_subset {N N' : Finset (Fin I.amalgam.card ⊕ Unit)} {x : Fin (m + 2)}
    (hNN : N ⊆ N') (hN' : Sum.inr () ∉ N') (hT : ∀ y ∈ T, ∃ d, y = Sum.inl d)
    (h : LowStateRepair I K j N T o r x) : LowStateRepair I K j N' T o r x := by
  intro P hPC hPlow c hc hb W₀ hW₀ hW₀P hact hfh
  set P' : CProf I := withCut (camal P) (min (P (Sum.inr ())) c) with hP'
  have hag : ∀ f ∈ N', min (withCut W₀ ⊥ f) c = min (P f) c := by
    rintro (d | z) hf
    · exact hW₀P d
    · cases z; exact absurd hf hN'
  have hMh : donorMax N' (withCut W₀ ⊥) < c := hact.trans_le (min_le_right _ _)
  have hPact : donorMax N' P < P (Sum.inr ()) := by
    rw [← donorMax_eq_of_min_eq hag hMh]
    exact hact.trans_le (min_le_left _ _)
  have hP'low : lowPred K N T o r P' := by
    intro _ y hy
    obtain ⟨d, rfl⟩ := hT y hy
    exact le_trans (max_le_max (min_le_left _ _) le_rfl) (hPlow hPact (Sum.inl d) hy)
  have hle : donorMax N (withCut W₀ ⊥) ≤ donorMax N' (withCut W₀ ⊥) := Finset.sup_mono hNN
  have hact' : donorMax N (withCut W₀ ⊥) < min (P' (Sum.inr ())) c := by
    -- the cutoff of the lowered state is `min (P cutoff) c`
    change _ < min (min (P (Sum.inr ())) c) c
    rw [min_assoc, min_self]
    exact hle.trans_lt hact
  exact h P' hPC hP'low c hc hb W₀ hW₀ hW₀P hact' hfh

/-! ### The repair at a grade `j ≥ K` from the repair at `K` -/

/-- **The failure mode at a grade `j ≥ K` from the repair at `K`.**  Let the owner, the lost top
and the donor tops be amalgam cells of grade at most `K`, and every cell below both coatoms of
grade in `(K, j]` a proper donor field.  The repair at `K` from the coatom `univ.erase x`
(`ProfileTower.LowStateRepair` at `(K, K)`) repairs the failure mode at `j`
(`ProfileTower.LowStateRaise`): the repair `WK` of the profile cut at `K`, the profile `W₀` below
the coatom `univ.erase x`, and on the other coatom the lift of `WK` from `K` to `j` in the cap ball
of `W₀` at the cap (bountifulness of the amalgam).  Below both coatoms the lift is `W₀`: at the
grades at most `K` the repair is literal on the coatom, above `K` the cells are proper donor fields
of `W₀`, below the cap, which the cap keeps.  At every cell of grade at most `K` the result is
`WK`, so its frontier and its donor tops are those of the repair. -/
theorem lowStateRaise_of_repair {N : Finset (Fin I.amalgam.card ⊕ Unit)} (hK0 : 0 < K)
    (hKj : K ≤ j) (hjm : j ≤ m) {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
    (hoK : I.amalgam.toCellScheme.grade o ≤ K) (hrK : I.amalgam.toCellScheme.grade r ≤ K)
    (hTK : ∀ y ∈ T, ∃ d, y = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ K)
    (hshield : ∀ d, I.amalgam.toCellScheme.scope d ⊆ coatC →
      I.amalgam.toCellScheme.scope d ⊆ coatD → K < I.amalgam.toCellScheme.grade d →
        Sum.inl d ∈ N)
    (hrep : LowStateRepair I K K N T o r x) : LowStateRaise I K j N T o r x := by
  classical
  intro P _ hPC hPlow h hh _ hb W₀ hW₀ hW₀P hact hfh
  obtain ⟨WK, hWK, hWKW₀, hWKP, hWKfr⟩ := hrep P (hPC.mono' hKj) hPlow h (hh.mono hKj) hb W₀
    (hW₀.mono' hKj) hW₀P hact hfh
  obtain ⟨y, hy, hxy⟩ := Seed.exists_other hx
  have hcard (z : Fin (m + 2)) : #(univ.erase z) = m + 1 := Seed.card_erase z
  have hXY : ((univ.erase y, K) : Finset (Fin (m + 2)) × ℕ) ≤ (univ.erase y, j) :=
    ⟨subset_rfl, hKj⟩
  have hlift : I.amalgam.rows.CappedLift hXY := I.isBountiful
    ⟨I.erase_mem_faces hy, hK0, show K ≤ #(univ.erase y) by rw [hcard]; omega⟩
    ⟨I.erase_mem_faces hy, hK0.trans_le hKj, show j ≤ #(univ.erase y) by rw [hcard]; omega⟩ hXY
  obtain ⟨q', hq', hq'W₀, hq'WK⟩ := (Rows.cappedLift_iff_forall_exists hXY).mp hlift h hh
    (fun d ↦ WK d) (fun d ↦ W₀ d) (hWK.isLawfulBelow_erase hy) (hW₀.isLawfulBelow_erase hy)
    fun d ↦ (hW₀P d.1).trans (hWKP d.1).symm
  -- the donor maximum of `W₀` lies below the cap
  have hMh : donorMax N (withCut W₀ ⊥) < h := hact.trans_le (min_le_right _ _)
  -- below both coatoms the lift is `W₀`
  have hboth (d : Fin I.amalgam.card) (hdx : d ∈ I.amalgam.toCellScheme.below (univ.erase x, j))
      (hdy : d ∈ I.amalgam.toCellScheme.below (univ.erase y, j)) : q' ⟨d, hdy⟩ = W₀ d := by
    by_cases hdK : I.amalgam.toCellScheme.grade d ≤ K
    · have h1 := hq'WK ⟨d, ⟨hdy.1, hdK⟩⟩
      -- the lift at the inclusion of a cell below `(univ.erase y, K)` is the lift at that cell
      change q' ⟨d, hdy⟩ = WK d at h1
      rw [h1]
      exact hWKW₀ d ⟨hdx.1, hdK⟩
    · have hsub : I.amalgam.toCellScheme.scope d ⊆ coatC ∧
          I.amalgam.toCellScheme.scope d ⊆ coatD := by
        rcases Seed.pair_cases hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hdx.1, hdy.1⟩, ⟨hdy.1, hdx.1⟩]
      have hdN := hshield d hsub.1 hsub.2 (not_le.mp hdK)
      have hW₀d : W₀ d < h :=
        (le_donorMax (a := withCut W₀ ⊥) hdN).trans_lt hMh
      exact eq_of_min_eq_of_lt (hq'W₀ ⟨d, hdy⟩).symm hW₀d
  set W : Prof I := fun d ↦
    if d ∈ I.amalgam.toCellScheme.below (univ.erase x, j) then W₀ d
    else if hd : d ∈ I.amalgam.toCellScheme.below (univ.erase y, j) then q' ⟨d, hd⟩
    else W₀ d with hW
  have hWx (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase x, j)) :
      W d = W₀ d := ite_eq_left hd
  have hWy (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (univ.erase y, j)) :
      W d = q' ⟨d, hd⟩ := by
    by_cases hdx : d ∈ I.amalgam.toCellScheme.below (univ.erase x, j)
    · rw [hWx d hdx]; exact (hboth d hdx hd).symm
    · exact (ite_eq_right hdx).trans (dite_eq_left hd)
  have hWo (d : Fin I.amalgam.card) (hdx : d ∉ I.amalgam.toCellScheme.below (univ.erase x, j))
      (hdy : d ∉ I.amalgam.toCellScheme.below (univ.erase y, j)) : W d = W₀ d :=
    (ite_eq_right hdx).trans (dite_eq_right hdy)
  -- `W` is the repair at the cells of grade at most `K`
  have hWK' (d : Fin I.amalgam.card) (hd : I.amalgam.toCellScheme.grade d ≤ K) : W d = WK d := by
    rcases I.scope_subset_or hx hy hxy d with hsx | hsy
    · rw [hWx d ⟨hsx, hd.trans hKj⟩]
      exact (hWKW₀ d ⟨hsx, hd⟩).symm
    · rw [hWy d ⟨hsy, hd.trans hKj⟩]
      exact hq'WK ⟨d, ⟨hsy, hd⟩⟩
  have hWlx : I.amalgam.rows.IsLawfulBelow (univ.erase x, j) fun d ↦ W d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hWx d hd).symm).mp (hW₀.isLawfulBelow_erase hx)
  have hWly : I.amalgam.rows.IsLawfulBelow (univ.erase y, j) fun d ↦ W d := by
    convert hq' using 1
    funext d
    exact hWy d.1 d.2
  refine ⟨W, lawful_pair hx hy hxy hWlx hWly, hWx, fun d ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hdx : d ∈ I.amalgam.toCellScheme.below (univ.erase x, j)
    · rw [hWx d hdx]; exact hW₀P d
    · by_cases hdy : d ∈ I.amalgam.toCellScheme.below (univ.erase y, j)
      · rw [hWy d hdy, hq'W₀ ⟨d, hdy⟩]; exact hW₀P d
      · rw [hWo d hdx hdy]; exact hW₀P d
  · obtain ⟨e, rfl, he⟩ := hTK z hz
    have hfr : frontier K (Sum.inl o) (Sum.inl r) (withCut W ⊥) =
        frontier K (Sum.inl o) (Sum.inl r) (withCut WK ⊥) := by
      unfold Label.frontier
      -- the frontier reads the owner and the lost top
      change min (W o) (visibilityReplace K K (W r)) = min (WK o) (visibilityReplace K K (WK r))
      rw [hWK' o hoK, hWK' r hrK]
    rw [hfr]
    -- the donor top of the state of `W` is the label of `W` at its cell
    change _ ≤ W e
    rw [hWK' e he]
    exact hWKfr _ hz

/-! ### The step for the seed over every grade -/

variable {g : ℕ}

/-- **The step for states at every grade `j ∈ [K, m]` for the LOW designations of a seed, over
the proper donor fields of every grade**, when the private context is a source-gap context of
grade `K = g + 1 ≤ m` with the lost point last and the donor has top grade at most `K`: from both
coatoms, with no hypothesis (`ProfileTower.stateCatStep_low_of_raise`,
`ProfileTower.lowStateRaise_of_repair`, `ProfileTower.LowStateRepair.of_subset`,
`ProfileTower.lowStateRepair_seed`). -/
theorem stateCatStep_lowAll_seed {j : ℕ} (hgm : g + 1 ≤ m) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ g + 1) (hKj : g + 1 ≤ j) (hjm : j ≤ m) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    StateCatStep I j (lowPred (g + 1) (lowNAll I) (lowT I)
      (StageType.faceCell I.restrictFace_left o') (StageType.faceCell I.restrictFace_left r'))
      x := by
  have hTQ : ∀ f ∈ lowT I, ∃ d, f = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ g + 1 := by
    rintro f ⟨t, ht, rfl⟩
    exact ⟨_, rfl, by
      rw [StageType.grade_faceCell]; exact StageType.topGrade_le_iff.mp htb t ht⟩
  have hT : Sum.inr () ∉ lowT I := fun hf ↦ by obtain ⟨d, hd, -⟩ := hTQ _ hf; cases hd
  have hoK : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left o') ≤ g + 1 := by
    rw [StageType.grade_faceCell]; exact hs.grade_owner.le
  have hrK : I.amalgam.toCellScheme.grade (StageType.faceCell I.restrictFace_left r') ≤ g + 1 := by
    rw [StageType.grade_faceCell]
    exact hs.topGrade_eq ▸ StageType.grade_le_topGrade hs.label_lost
  refine stateCatStep_low_of_raise (by omega) hjm hKj inr_notMem_lowNAll hT hx
    (lowStateRaise_of_repair (Nat.succ_pos g) hKj hjm hx hoK hrK hTQ
      (fun d _ hdD hdK ↦ mem_lowNAll_of_subset_coatD htb hdD hdK)
      ((lowStateRepair_seed hgm hs htb hx).of_subset (lowN_subset_lowNAll _) inr_notMem_lowNAll
        fun y hy ↦ by obtain ⟨d, rfl, -⟩ := hTQ y hy; exact ⟨d, rfl⟩))

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowPaddedTower
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateLift
-- import VaughtConjecture.Continuation.LowPaddedStep

/-!
# The padded state tower: states keep their fields above the layer

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the levels above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

The state tower of `VaughtConjecture.Continuation.LowStateTower` reads, at each layer, the row of
the **state code** of a state: the orbit code of its splice, the fields above the grade of the
layer set to `⊥`.  The LOW clause over the proper donor fields of every grade
(`ProfileTower.lowNAll`) is not kept by that splice (`ProfileTower.not_lowPred_scode_of_high`).
The **padded** tower reads the row of the orbit code over all fields of the state itself: a state
keeps its fields above the grade of the layer, and the orbit code keeps the clause
(`ProfileTower.lowPred_orbitCode`).

**The padded next state level** (`ProfileTower.SLvl.pnext`, `ProfileTower.SLvl.Good.pnext`,
compiled in this repository).  The scheme is that of the next state level
(`ProfileTower.SLvl.sS`: one cell of full scope per state of a catalogue, its row the section of
the level and the agreement heights, cutoff included); the section reads, at the cells of grade at
most `g + 1`, the row of the orbit code of the state through the upper decoder of the state.  Over
a good state level, on the state catalogue of a predicate `A` holding with the cutoff `⊥` and kept
by the orbit code, the padded next level is good given the lift of the layer, readable at the
canonical states (`ProfileTower.SLvl.Good.readableS_pnext`), and its forgetful level extends at
`⊥` (the scheme is that of `ProfileTower.SLvl.next`, `ProfileTower.SLvl.Good.hasBotExtension_next`).

**The padded tower** (`ProfileTower.pTower`, `ProfileTower.pTower_good`,
`ProfileTower.pTowerLifts_of_amalgam`, compiled in this repository): `L` read as a state level,
then the padded next levels on the state catalogues of `A`; good up to the grade `m` given its
lifts, and the lifts follow from the steps for states on the amalgam
(`ProfileTower.STowerAmalgamSteps`) through `ProfileTower.SLvl.Good.cappedLift_sS`, which holds
over every good state level readable at the canonical states.

**The chain bounds and the separator** (`ProfileTower.le_pTower_hi`, `ProfileTower.pTower_lo_le`,
`ProfileTower.sepInv_orbitCode`, compiled in this repository): those of the state tower, with the
**padded bottom state** (`ProfileTower.pBot`: the orbit code at `g + J + 1`, …, `g + 2`).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {g : ℕ}

/-! ### The padded next state level -/

section PNext

variable (N : SLvl I g) (C : Finset (CProf I))

/-- The **padded section** of the next state level: at the cells of grade at most `g + 1`, the
row labelling of the orbit code over all fields of the state, read by the upper decoder of the
state; above, the section of the level. -/
noncomputable def SLvl.pnextσ (P : CProf I) : Fin (N.S.card + C.card) → Label.{u} := fun z ↦
  if (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1 then
    upperDecoderAt (g + 1) (g + 2) (bound I) P (N.Φs C (orbitCode (g + 1) P) z)
  else Fin.append (N.σs P) (fun _ ↦ ⊥) z

/-- **The padded next state level** on `C`, at the grade `g + 1`: the scheme of the next state
level with the padded section. -/
noncomputable def SLvl.pnext : SLvl I (g + 1) where
  S := N.sS C
  σs := N.pnextσ C
  embed := N.embed.trans (Fin.castAddOrderEmb _)
  inv := (N.next C).inv

variable {N C}

/-- The padded section at a cell of grade at most `g + 1` is the upper decoder of the state at the
row labelling of its orbit code. -/
theorem SLvl.pnextσ_of_le {P : CProf I} {z : Fin (N.S.card + C.card)}
    (hz : (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1) :
    N.pnextσ C P z =
      upperDecoderAt (g + 1) (g + 2) (bound I) P (N.Φs C (orbitCode (g + 1) P) z) := by
  unfold SLvl.pnextσ; exact ite_eq_left hz

/-- The padded section at an old cell of grade above `g + 1` is the state itself. -/
theorem SLvl.Good.pnextσ_old_of_lt {A : CProf I → Prop} (hN : N.Good A) {P : CProf I}
    {d : Fin I.amalgam.card}
    (hd : ¬ (N.S.appendFullCellsScheme (g + 1) C.card).grade (Fin.castAdd _ (N.embed d)) ≤ g + 1) :
    N.pnextσ C P (Fin.castAdd _ (N.embed d)) = P (Sum.inl d) := by
  unfold SLvl.pnextσ
  rw [ite_eq_right hd, Fin.append_left, hN.literal]

/-- The padded next level has the scheme of the next level. -/
theorem SLvl.pnext_S : (N.pnext C).S = (N.next C).S := rfl

end PNext

section PNextGood

variable {N : SLvl I g} {A : CProf I → Prop}

local notation "𝒮" => sCat I (g + 1) A

/-- The orbit code over all fields of a state lies in the code grid with the block bound of the
seed. -/
theorem orbitCode_mem_codeGrid (k : ℕ) (P : CProf I) (f : Fin I.amalgam.card ⊕ Unit) :
    orbitCode k P f ∈ codeGrid k (bound I) :=
  orbitMap_mem_codeGrid (by rw [card_fields]; simp only [bound]; omega) _

/-- **The padded next state level on the state catalogue of `A` is good**, over a good state
level, for `g + 1 ≤ m`, when `A` holds with the cutoff `⊥`, the orbit code at `g + 1` keeps `A`,
and the layer lifts from the two coatoms at `g + 1`. -/
theorem SLvl.Good.pnext (hN : N.Good A) (hgm : g + 1 ≤ m) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAo : ∀ P : CProf I, A P → A (orbitCode (g + 1) P))
    (hlift : ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      (N.sS 𝒮).rows.CappedLift (X := (univ.erase x, g + 1))
        (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩) :
    (N.pnext 𝒮).Good A := by
  have hCsub : ∀ P ∈ 𝒮, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) ∧ A P := fun P hP ↦
    ⟨(mem_sCat.mp hP).1, (mem_sCat.mp hP).2.1, (mem_sCat.mp hP).2.2.2⟩
  have hcard : 2 * Fintype.card (Fin I.amalgam.card ⊕ Unit) = bound I := by
    rw [card_fields]; simp only [bound]; ring
  have hemb := Scheme.isLowerEmbedding_castAdd (S := N.S) (g + 1) (𝒮).card
    (fun i ↦ N.Φs 𝒮 ((𝒮).equivFin.symm i).1) N.not_le
  refine
    { lowerEmb := hemb.comp hN.lowerEmb
      scope_embed := fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (hN.scope_embed d)
      comap_rows := ?_
      mem_range := ?_
      faces := hN.faces
      wf := Scheme.isWellFormed_appendFullCells (M := (𝒮).card)
        (r := fun i ↦ N.Φs 𝒮 ((𝒮).equivFin.symm i).1) (h := N.not_le) hN.wf (by omega)
        (by omega)
      coded := Scheme.isCoded_appendFullCells (h := N.not_le) hN.coded fun i d ↦
        lt_omega0_sq_of_mem_codeGrid (hN.Φs_mem_codeGrid (hCsub _ ((𝒮).equivFin.symm i).2).1 d)
      consistent := hN.sS_consistent hCsub
      lawful := fun P hP hPA ↦ ?_
      mem := fun P hP z ↦ ?_
      literal := fun P d ↦ ?_
      capAgree := fun P P' hP h hh hs hag z ↦ ?_
      readable := fun Q hQ hQB z ↦ ?_
      lift := fun x hx j hj ↦ ?_
      complete := fun j hj0 hj ↦ ?_ }
  · have h := Rows.comap_comap (N.sS 𝒮).rows hemb hN.lowerEmb
    rw [Scheme.comap_rows_castAdd, hN.comap_rows] at h
    exact h.symm
  · intro z hz
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : N.S.toCellScheme.scope e ≠ univ := by
        have := (Scheme.appendFullCellsScheme_scope_castAdd N.S (g + 1) (𝒮).card e)
        exact fun h ↦ hz (this.trans h)
      obtain ⟨d, rfl⟩ := hN.mem_range e hz'
      exact ⟨d, rfl⟩
  · -- lawful
    have hQ := orbitCode_mem_sCat (A := A) hP (hAo P hPA)
    have h := (hN.isLawfulBelow_Φs hQ (hCsub _ hQ).1 (hCsub _ hQ).2.1
      (hCsub _ hQ).2.2).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := P) (B := bound I) (K := g + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    refine (Rows.isLawfulBelow_congr (R := (N.sS 𝒮).rows)
      (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) P
        (N.Φs 𝒮 (orbitCode (g + 1) P) z)) (w' := N.pnextσ 𝒮 P) fun z hz ↦ ?_).mp h
    exact (SLvl.pnextσ_of_le hz.2).symm
  · -- mem
    -- the section of the padded next level, by definition
    change N.pnextσ 𝒮 P z ∈ _
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.pnextσ_of_le hz]
      exact upperDecoderAt_mem_codeGrid_of_mem (by omega) hP
        (hN.Φs_mem_codeGrid (orbitCode_mem_codeGrid _ _) z)
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.pnextσ_old_of_lt hz]
      exact hP _
  · -- literal
    -- the section of the padded next level, by definition
    change N.pnextσ 𝒮 P (Fin.castAdd _ (N.embed d)) = P (Sum.inl d)
    by_cases hd : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade
        (Fin.castAdd _ (N.embed d)) ≤ g + 1
    · rw [SLvl.pnextσ_of_le hd, SLvl.Φs_castAdd, hN.literal]
      exact upperDecoderAt_orbitCode _
    · exact hN.pnextσ_old_of_lt hd
  · -- capAgree
    -- the section of the padded next level, by definition
    change min (N.pnextσ 𝒮 P z) h = min (N.pnextσ 𝒮 P' z) h
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.pnextσ_of_le hz, SLvl.pnextσ_of_le hz]
      refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
        (fun f ↦ le_gridPoint_of_mem_codeGrid (hP f)) hag
        (N.Φs 𝒮) (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
      have hcB (f : Fin I.amalgam.card ⊕ Unit) : c f ∈ codeGrid (g + 1) (bound I) :=
        hcard ▸ hc f
      have hcB' (f : Fin I.amalgam.card ⊕ Unit) : c' f ∈ codeGrid (g + 1) (bound I) :=
        hcard ▸ hc' f
      induction z using Fin.addCases with
      | left e =>
        rw [SLvl.Φs_castAdd, SLvl.Φs_castAdd]
        exact hN.capAgree c c' hcB Γ hΓv hΓs hcc e
      | right i =>
        rw [SLvl.Φs_natAdd, SLvl.Φs_natAdd]
        exact min_agreementHeight_eq_of_isShort hΓv hΓs (fun f ↦ ⟨hcB f, hcB' f⟩) hcc _
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.pnextσ_old_of_lt hz, hN.pnextσ_old_of_lt hz]
      exact hag _
  · -- readable
    -- the section of the padded next level at the state with the cutoff `⊥`, by definition
    change IsReadableAt (g + 1 + 1) Q (N.pnextσ 𝒮 (withCut Q ⊥) z)
    by_cases hz : (N.S.appendFullCellsScheme (g + 1) (𝒮).card).grade z ≤ g + 1
    · rw [SLvl.pnextσ_of_le hz, ← isReadableAt_withCut_bot_iff]
      have hQ' : orbitCode (g + 1 + 1) (withCut Q ⊥) = withCut Q ⊥ := by
        rw [orbitCode_withCut_bot, hQ]
      refine isReadableAt_upperDecoderAt_of_mem hQ' (by omega) (fun f ↦ ?_)
        (fun f ↦ isReadableAt_apply (withCut Q ⊥) f)
        (hN.Φs_mem_codeGrid (orbitCode_mem_codeGrid _ _) z)
      rcases f with d | u
      exacts [hQB d, mem_insert_self _ _]
    · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
      rw [hN.pnextσ_old_of_lt hz]
      exact isReadableAt_apply Q d
  · -- lift
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (SLvl.cappedLift_sS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hN.lift x hx j (by omega))
    · exact hlift x hx
  · -- complete
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨e, he⟩ := hN.complete j hj0 (by omega)
      exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
    · have hbot : (fun _ ↦ ⊥ : CProf I) ∈ 𝒮 := by
        refine mem_sCat.mpr ⟨fun _ ↦ mem_insert_self _ _, (bot_mem_cat (I := I) _ |> mem_cat.mp).1,
          funext fun _ ↦ orbitCode_eq_bot_iff.mpr rfl, ?_⟩
        convert hA0 (fun _ ↦ ⊥) using 1
        funext f; rcases f with d | z <;> rfl
      obtain ⟨i₀, -⟩ := exists_equivFin_eq hbot
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-- **A padded next state level is readable at the canonical states.** -/
theorem SLvl.Good.readableS_pnext (hN : N.Good A) (C : Finset (CProf I)) :
    (N.pnext C).ReadableS := by
  intro Q hQ hQB z
  -- the section of the padded next level, by definition
  change IsReadableAt (g + 1 + 1) Q (N.pnextσ C Q z)
  by_cases hz : (N.S.appendFullCellsScheme (g + 1) C.card).grade z ≤ g + 1
  · rw [SLvl.pnextσ_of_le hz]
    refine isReadableAt_upperDecoderAt_of_mem (B' := bound I) hQ (by omega) hQB
      (fun f ↦ isReadableAt_apply Q f) ?_
    induction z using Fin.addCases with
    | left e => rw [SLvl.Φs_castAdd]; exact hN.mem _ (orbitCode_mem_codeGrid _ _) e
    | right i =>
      rw [SLvl.Φs_natAdd]
      exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · obtain ⟨d, rfl⟩ := hN.exists_old_of_lt hz
    rw [hN.pnextσ_old_of_lt hz]
    exact isReadableAt_apply Q _

/-- **The forgetful level of the padded next state level extends at `⊥`**: its scheme is that of
the next state level (`ProfileTower.SLvl.Good.hasBotExtension_next`). -/
theorem SLvl.Good.hasBotExtension_pnext (hN : N.Good A) (hA0 : ∀ W : Prof I, A (withCut W ⊥)) :
    (N.pnext 𝒮).forget.HasBotExtension :=
  hN.hasBotExtension_next hA0

end PNextGood

/-! ### The padded tower -/

section Tower

variable (L : Lvl I g) (A : CProf I → Prop)

/-- **The padded tower** over a level `L` at the grade `g`: `L` read as a state level, then the
padded next state levels on the state catalogues of `A`. -/
noncomputable def pTower : (J : ℕ) → SLvl I (g + J)
  | 0 => L.toS
  | J + 1 => (pTower J).pnext (sCat I (g + J + 1) A)

/-- **The lifts of the padded tower** below the layer `J₀`: every layer at a grade `g + J + 1`
with `J < J₀` lifts capped from the two coatoms into the full face at its grade. -/
def PTowerLifts (J₀ : ℕ) : Prop :=
  ∀ J < J₀, ∀ x ∈ (Pts : Finset (Fin (m + 2))),
    ((pTower L A J).sS (sCat I (g + J + 1) A)).rows.CappedLift (X := (univ.erase x, g + J + 1))
      (Y := ((univ : Finset (Fin (m + 2))), g + J + 1)) ⟨erase_subset _ _, le_rfl⟩

variable {L A}

/-- **The padded tower is good up to the grade `m`**, given its lifts, when `A` holds with the
cutoff `⊥` and is kept by the orbit codes at the grades above `g`. -/
theorem pTower_good (hL : L.Good) (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAo : ∀ j, g + 1 ≤ j → ∀ P : CProf I, A P → A (orbitCode j P)) {J₀ : ℕ}
    (hlift : PTowerLifts L A J₀) : ∀ J, J ≤ J₀ → g + J ≤ m → (pTower L A J).Good A
  | 0, _, _ => hL.toS A
  | J + 1, hJ, hm => (pTower_good hL hA0 hAo hlift J (by omega) (by omega)).pnext (by omega) hA0
      (hAo _ (by omega)) (hlift J (by omega))

/-- **The padded tower lifts from the steps for states on the amalgam**, over a good level read
as a state level readable at the canonical states, up to the grade `m`, when `A` holds with the
cutoff `⊥` and is kept by the orbit codes over all fields from `g + 1` on. -/
theorem pTowerLifts_of_amalgam (hL : L.Good) (hRL : L.toS.ReadableS)
    (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hAo : ∀ j, g + 1 ≤ j → ∀ V : CProf I, A V → A (orbitCode j V)) :
    ∀ J₀, g + J₀ ≤ m → STowerAmalgamSteps g A J₀ → PTowerLifts L A J₀
  | 0, _, _ => fun J hJ ↦ absurd hJ (Nat.not_lt_zero J)
  | J₀ + 1, hm, hst => by
    have ih := pTowerLifts_of_amalgam hL hRL hA0 hAo J₀ (by omega)
      (fun J hJ ↦ hst J (by omega))
    intro J hJ x hx
    have hgood := pTower_good hL hA0 hAo ih J (by omega) (by omega)
    have hR : (pTower L A J).ReadableS := by
      rcases J with _ | J
      · exact hRL
      · exact (pTower_good hL hA0 hAo ih J (by omega) (by omega)).readableS_pnext _
    exact hgood.cappedLift_sS hR (by omega) hx hA0
      (SLvl.sCatStep_of_amalgam hgood (hAo _ (by omega)) (hst J hJ x hx))

/-- The cells of the layer of controllers among those of the layers above. -/
noncomputable def pEmb : (J : ℕ) → Fin (pTower L A 1).S.card → Fin (pTower L A (J + 1)).S.card
  | 0 => id
  | J + 1 => Fin.castAdd _ ∘ pEmb J

/-- **The layer of controllers is a grade prefix of every layer above**, at `K = g + 1`. -/
theorem isGradePrefix_pEmb :
    ∀ J, Scheme.IsGradePrefix (pTower L A 1).S (pTower L A (J + 1)).S (pEmb (L := L) (A := A) J)
      (g + 1)
  | 0 => Scheme.IsGradePrefix.id _ _
  | J + 1 => (Scheme.IsGradePrefix.castAdd (S := (pTower L A (J + 1)).S) (k := g + (J + 1) + 1)
      (M := (sCat I (g + (J + 1) + 1) A).card)
      (r := fun i ↦ (pTower L A (J + 1)).Φs (sCat I (g + (J + 1) + 1) A)
        ((sCat I (g + (J + 1) + 1) A).equivFin.symm i).1)
      (h := (pTower L A (J + 1)).not_le) (by omega)).comp (isGradePrefix_pEmb J)

/-- The old cells of the layers of the padded tower are the old cells of `L`, through the layer
of controllers. -/
theorem pTower_embed :
    ∀ (J : ℕ) (d : Fin I.amalgam.card),
      (pTower L A (J + 1)).embed d = pEmb (L := L) (A := A) J (Fin.castAdd _ (L.embed d))
  | 0, _ => rfl
  | J + 1, d => congrArg (Fin.castAdd _) (pTower_embed J d)

/-- The **padded bottom state** of `P` through `J` layers: the orbit code at `g + J + 1`, …,
`g + 2`. -/
noncomputable def pBot (g : ℕ) : (J : ℕ) → CProf I → CProf I
  | 0 => id
  | J + 1 => fun P ↦ pBot g J (orbitCode (g + J + 2) P)

/-- **A decoder reads the cutoff cut of the donor maximum of an orbit code at the cutoff cut of
the donor maximum of the state**, at the grades `k ≥ K`. -/
theorem upperDecoder_cutoff_orbitCode {K k : ℕ} (hK : K ≤ k)
    (N : Finset (Fin I.amalgam.card ⊕ Unit)) (P : CProf I) :
    upperDecoderAt k (k + 1) (bound I) P
      (visibilityReplace K K (donorMax N (orbitCode k P))) ≤
      visibilityReplace K K (donorMax N P) := by
  have hw := isWitness_upperDecoderAt (k := k) (K := k + 1) (w := P) (B := bound I) (by omega)
  rw [hw.visibilityReplace_comm _ K (by rw [stepSuppressor_of_le hK]; exact le_top) K le_rfl]
  refine monotone_visibilityReplace le_rfl ?_
  rcases N.eq_empty_or_nonempty with he | hne
  · rw [donorMax, he, sup_empty, upperDecoderAt_bot]; exact bot_le
  obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_sup _ hne (orbitCode k P)
  rw [donorMax, hfeq, upperDecoderAt_orbitCode]
  exact le_donorMax hf

local notation "𝒦" => sCat I (g + 1) A

/-- **The first chain bound**: the section of the layer at `g + J + 1` of the padded tower reads
the controller of the orbit code at `K` of the padded bottom state of `P` at least at the cutoff
of `P`. -/
theorem le_pTower_hi : ∀ (J : ℕ) (P : CProf I) (i : Fin (𝒦).card),
    ((𝒦).equivFin.symm i).1 = orbitCode (g + 1) (pBot g J P) →
    P (Sum.inr ()) ≤ (pTower L A (J + 1)).σs P (pEmb J (Fin.natAdd L.S.card i))
  | 0, P, i, hi => by
    -- the layer of controllers is the padded next level of `L` read as a state level
    change P (Sum.inr ()) ≤ L.toS.pnextσ 𝒦 P (Fin.natAdd _ i)
    rw [SLvl.pnextσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_natAdd]), SLvl.Φs_natAdd,
      hi]
    -- the row of the controller of the orbit code reads it at its agreement height with itself
    change P (Sum.inr ()) ≤ upperDecoderAt (g + 1) (g + 2) (bound I) P
      (agreementHeight (grid (g + 1) (bound I)) (orbitCode (g + 1) P) (orbitCode (g + 1) P))
    rw [agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
    have h := upperDecoderAt_orbitCode (k := g + 1) (K := g + 2) (B := bound I) (w := P)
      (Sum.inr ())
    refine le_of_eq_of_le h.symm ((isWitness_upperDecoderAt (by omega)).monotone ?_)
    exact le_gridPoint_of_mem_codeGrid (orbitCode_mem_codeGrid _ _ _)
  | J + 1, P, i, hi => by
    have ih := le_pTower_hi J (orbitCode (g + J + 2) P) i hi
    have hgr : (pTower L A (J + 1)).S.toCellScheme.grade (pEmb J (Fin.natAdd L.S.card i)) =
        g + 1 :=
      ((isGradePrefix_pEmb J).lowerEmb.grade_eq _).trans
        (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
    -- the section of the padded next level at an old controller, by definition
    change P (Sum.inr ()) ≤ (pTower L A (J + 1)).pnextσ (sCat I (g + (J + 1) + 1) A) P
      (Fin.castAdd _ (pEmb J (Fin.natAdd L.S.card i)))
    rw [SLvl.pnextσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_castAdd, hgr]; omega),
      SLvl.Φs_castAdd]
    have h := upperDecoderAt_orbitCode (k := g + J + 2) (K := g + J + 2 + 1) (B := bound I)
      (w := P) (Sum.inr ())
    exact le_of_eq_of_le h.symm ((isWitness_upperDecoderAt (by omega)).monotone ih)

/-- **The second chain bound**: the section of the layer at `g + J + 1` of the padded tower reads
the controller of the partner, over a set `N` of fields, of the orbit code at `K` of the padded
bottom state of `P` at most at the cutoff cut over `N` of `P`, when that partner lowers the
cutoff. -/
theorem pTower_lo_le (N : Finset (Fin I.amalgam.card ⊕ Unit)) :
    ∀ (J : ℕ) (P : CProf I) (i : Fin (𝒦).card),
    ((𝒦).equivFin.symm i).1 = Function.update (orbitCode (g + 1) (pBot g J P)) (Sum.inr ())
      (cutoffCut (g + 1) N (orbitCode (g + 1) (pBot g J P))) →
    cutoffCut (g + 1) N (orbitCode (g + 1) (pBot g J P)) <
      orbitCode (g + 1) (pBot g J P) (Sum.inr ()) →
    (pTower L A (J + 1)).σs P (pEmb J (Fin.natAdd L.S.card i)) ≤ cutoffCut (g + 1) N P
  | 0, P, i, hi, hlt => by
    -- the layer of controllers is the padded next level of `L` read as a state level
    change L.toS.pnextσ 𝒦 P (Fin.natAdd _ i) ≤ _
    rw [SLvl.pnextσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_natAdd]), SLvl.Φs_natAdd,
      hi]
    refine ((isWitness_upperDecoderAt (by omega)).monotone
      (agreementHeight_update_le (bot_mem_grid _ _) _ hlt)).trans ?_
    exact upperDecoder_cutoff_orbitCode le_rfl N P
  | J + 1, P, i, hi, hlt => by
    have ih := pTower_lo_le N J (orbitCode (g + J + 2) P) i hi hlt
    have hgr : (pTower L A (J + 1)).S.toCellScheme.grade (pEmb J (Fin.natAdd L.S.card i)) =
        g + 1 :=
      ((isGradePrefix_pEmb J).lowerEmb.grade_eq _).trans
        (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
    -- the section of the padded next level at an old controller, by definition
    change (pTower L A (J + 1)).pnextσ (sCat I (g + (J + 1) + 1) A) P
      (Fin.castAdd _ (pEmb J (Fin.natAdd L.S.card i))) ≤ _
    rw [SLvl.pnextσ_of_le (by rw [Scheme.appendFullCellsScheme_grade_castAdd, hgr]; omega),
      SLvl.Φs_castAdd]
    exact ((isWitness_upperDecoderAt (by omega)).monotone ih).trans
      (upperDecoder_cutoff_orbitCode (by omega) N P)

end Tower

/-! ### The separator through the orbit code -/

section Sep

variable {N : Finset (Fin I.amalgam.card ⊕ Unit)} {T : Set (Fin I.amalgam.card ⊕ Unit)}
  {o : Fin I.amalgam.card}

/-- **The orbit code keeps separated states**, at every grade. -/
theorem sepInv_orbitCode {j : ℕ} {P : CProf I} (h : SepInv N T o P) :
    SepInv N T o (orbitCode j P) := by
  obtain ⟨h0, ho, hT, hN⟩ := h
  have hkey : IsKey j P (P (Sum.inr ())) := isKey_apply_iff.mpr h0
  refine ⟨?_, ?_, fun x hx ↦ ?_, fun f hf hf0 k ↦ ?_⟩
  · rw [orbitCode_apply, Ne, orbitMap_eq_bot_iff]; exact h0
  · rw [orbitCode_apply, orbitCode_apply, ho]
  · rw [orbitCode_apply, orbitCode_apply, hT _ hx]
  · rw [orbitCode_apply, Ne, orbitMap_eq_bot_iff] at hf0
    have hlt := hN f hf hf0 j
    have hcb := codeBlock_lt_codeBlock hf0 hkey hlt
    exact visibilityReplace_lt_of_block_lt (visibilityReplace_orbitMap hf0)
      (visibilityReplace_orbitMap h0) hcb k

/-- **The padded bottom state of a separated state is separated.** -/
theorem sepInv_pBot {g : ℕ} : ∀ (J : ℕ) (P : CProf I), SepInv N T o P → SepInv N T o (pBot g J P)
  | 0, _, h => h
  | J + 1, _, h => sepInv_pBot J _ (sepInv_orbitCode h)

/-- **The cutoff cut of an orbit code lies in the grid.** -/
theorem cutoffCut_orbitCode_mem_grid (k : ℕ) (N : Finset (Fin I.amalgam.card ⊕ Unit))
    (P : CProf I) : cutoffCut k N (orbitCode k P) ∈ grid k (bound I) := by
  rcases N.eq_empty_or_nonempty with he | hne
  · rw [cutoffCut, donorMax, he, sup_empty, visibilityReplace_bot]; exact bot_mem_grid _ _
  obtain ⟨f, -, hfeq⟩ := exists_mem_eq_sup _ hne (orbitCode k P)
  rw [cutoffCut, donorMax, hfeq]
  by_cases hf0 : P f = ⊥
  · rw [orbitCode_apply, hf0, orbitMap_bot, visibilityReplace_bot]; exact bot_mem_grid _ _
  · rw [orbitCode_apply, visibilityReplace_orbitMap hf0]
    refine gridPoint_mem_grid ((codeBlock_le _ _ _).trans ?_)
    have := keyRank_le_card k P (P f)
    rw [card_fields] at this
    simp only [bound]
    omega

/-- **The padded bottom state of a state with amalgam part lawful on the cut at `g + J + 1` has
amalgam part lawful on the cut at `g + 1`.** -/
theorem isCutLawful_pBot {g : ℕ} : ∀ (J : ℕ) (P : CProf I),
    IsCutLawful I (g + J + 1) (camal P) → IsCutLawful I (g + 1) (camal (pBot g J P))
  | 0, _, h => h
  | J + 1, P, h => isCutLawful_pBot J _ (by
      obtain ⟨hC, hD⟩ := h
      exact ⟨(hC.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap (g + J + 2) P)
          fun _ ↦ orbitMap_eq_bot_iff.mp).mono (X := (_, g + J + 1)) ⟨subset_rfl, by omega⟩,
        (hD.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap (g + J + 2) P)
          fun _ ↦ orbitMap_eq_bot_iff.mp).mono (X := (_, g + J + 1)) ⟨subset_rfl, by omega⟩⟩)

end Sep

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowStateReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowStateTower
-- import VaughtConjecture.Continuation.LowDisplayActual

/-!
# LOW layers from a level reading the actual state

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

**LOW layers from any catalogue of LOW states** (`ProfileTower.ReadsActualOn`,
`ProfileTower.ReadsActualOn.exists_isLowLayer_all`, compiled in this repository, for states LOW
over the proper donor fields of every grade).  The LOW layer of a display
(`ProfileTower.isLowLayer_of_isGradePrefix_all`, `VaughtConjecture.Continuation.LowDisplayLayer`)
uses of the catalogue only that its states lie in the code grid and are LOW; the reading holds for
every such catalogue, in particular for the
state catalogue of the LOW clause (`ProfileTower.sCat`), whose states are normalized by the orbit
code over all fields, not by that of the amalgam part (`ProfileTower.orbitCode_update_cutoffCut`
keeps the partner in it).

**The actual state** (`ProfileTower.actState`: the glued labels with the cutoff `⊤`) is separated
(`ProfileTower.sepInv_actState`).  The padded tower reads it with no hypothesis
(`ProfileTower.exists_isLowLayer_pTower`, `VaughtConjecture.Continuation.LowPaddedReading`).  The
reading of the actual state by the state tower given its lifts
(`ProfileTower.readsActualOn_sTower`), with its chain bounds, remains on the research branch
`research/port-low-padded`.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m g : ℕ} {I : Seed.{u} α m} {L : Lvl I g}

/-! ### LOW layers from any catalogue of LOW states -/

section Layer

variable {D : StageType.{u} α (m + 2)} {o r : Fin I.left.card} {C : Finset (CProf I)}

local notation "𝒜all" => lowPred (g + 1) (lowNAll I) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

variable (C) in
/-- **A level reading the actual state, over a catalogue `C` of LOW states**: a good level `N` at
the grade `m` above the LOW layer over `L`, with a cell `u` of graded index `(univ, m)` whose row,
read by a witness `θ` bounded by `m` reflecting `⊥`, is the glued labels at the old cells of grade
at most `m`, `⊤` at the controller of a state `s` of `C`, and below the stage at the controller of
its partner. -/
def ReadsActualOn (L : Lvl I g) (N : Lvl I m) (ψ : Fin (L.catS C).card → Fin N.S.card) : Prop :=
  ∃ (u : Fin N.S.card) (θ : Label.{u} → Label.{u}) (ilo ihi : Fin C.card),
    N.S.toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), m) ∧
    IsWitness (stepSuppressor m) θ ∧ (∀ x, θ x = ⊥ → x = ⊥) ∧
    (∀ d, I.amalgam.toCellScheme.grade d ≤ m →
      θ (N.S.rowAt u (N.embed d)) = I.amalgam.label d) ∧
    (C.equivFin.symm ilo).1 = Function.update (C.equivFin.symm ihi).1 (Sum.inr ())
      (cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1) ∧
    cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1 ∈ grid (g + 1) (bound I) ∧
    cutoffCut (g + 1) (lowNAll I) (C.equivFin.symm ihi).1 <
      (C.equivFin.symm ihi).1 (Sum.inr ()) ∧
    θ (N.S.rowAt u (ψ (Fin.natAdd L.S.card ihi))) = ⊤ ∧
    θ (N.S.rowAt u (ψ (Fin.natAdd L.S.card ilo))) < α

/-- **The reading from a level reading the actual state over a catalogue of states LOW over the
proper donor fields of every grade**: at a stage that is zero or a limit, a good level at the grade
`m ≥ 1` above the LOW layer (a grade prefix at `g + 1 ≤ m` keeping the old cells) that extends at
`⊥` and reads the actual state gives a legal display with faces the private context and the donor,
literally, with a LOW layer at `g + 1` whose separator is labelled by a proper label and `⊤`. -/
theorem ReadsActualOn.exists_isLowLayer_all (hα : Order.IsSuccPrelimit α) (hL : L.Good)
    (hC : ∀ P ∈ C, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧ 𝒜all P)
    {N : Lvl I m} (hN : N.Good) (hB : N.HasBotExtension) (hm : 1 ≤ m) (hgm : g + 1 ≤ m)
    {ψ : Fin (L.catS C).card → Fin N.S.card}
    (hψ : Scheme.IsGradePrefix (L.catS C) N.S ψ (g + 1))
    (hembed : ∀ d, N.embed d = ψ (Fin.castAdd _ (L.embed d)))
    (h : ReadsActualOn C L N ψ) :
    ∃ (D : StageType.{u} α (m + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
      (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
      (G : Finset Label.{u}) (entry : Fin D.card → LowField D → Label.{u})
      (s : LowField D → Label.{u}) (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧
        D.label hi = ⊤ ∧ IsLowLayer (g + 1) h₁ h₂ o r G entry s lo hi := by
  classical
  obtain ⟨u, θ, ilo, ihi, hu, hθ, hθb, hold, hsep, hmem, hlt, hhi, hlo⟩ := h
  set F := hN.completion hB hm with hF
  have hq₀ := isLawful_decodedLabels hN hθ hθb hu hold fun _ h1 h2 ↦ absurd h2 (by omega)
  obtain ⟨r₁, hr₁, hr₁q⟩ := Scheme.exists_isLawful_fieldLayer (S := N.S) (k := m + 1)
    (hS := N.not_le) hq₀
  have hq : F.scheme.rows.IsLawful (Label.reduce α ∘ r₁) := hr₁.reduce hα
  have hqα (d : Fin F.scheme.card) : AtStage α ((Label.reduce α ∘ r₁) d) := atStage_reduce α _
  have hqe (d : Fin I.amalgam.card) : (Label.reduce α ∘ r₁) (F.embed d) = I.amalgam.label d := by
    -- the label of the completion at an old cell is the reduced row of the decoded labels
    change Label.reduce α (r₁ (Fin.castAdd _ (N.embed d))) = _
    rw [hr₁q, decodedLabels_embed hN hold, (I.amalgam.atStage d).reduce_eq]
  have hP : Scheme.IsGradePrefix (L.catS C) (F.display hq hqα).toScheme
      (Fin.castSucc ∘ Fin.castAdd _ ∘ ψ) (g + 1) :=
    ((F.isGradePrefix_display hq hqα (by omega)).comp
      (Scheme.IsGradePrefix.castAdd (S := N.S) (k := m + 1)
        (M := (N.S.catalogue (m + 1)).card)
        (r := fun i ↦ N.S.fieldRow (m + 1) (N.S.catalogueEntry (m + 1) i))
        (h := N.not_le) (by omega))).comp hψ
  have hface {k : ℕ} {f : Fin k ↪ Fin (m + 2)} (hf : univ.map f ≠ univ)
      {t : StageType.{u} α k} (h : restrictFace f (F.display hq hqα) = some t)
      (h' : restrictFace f I.amalgam = some t) (i : Fin t.card) :
      faceCell h i = (Fin.castSucc ∘ Fin.castAdd _ ∘ ψ)
        (Fin.castAdd C.card (L.embed (faceCell h' i))) := by
    rw [CompletionBelowFullGrade.faceCell_display _ hf h h']
    -- the face cells of the completion are the images of the old cells
    change Fin.castSucc (Fin.castAdd _ (N.embed _)) = _
    rw [hembed]
    rfl
  have hgr (i : Fin C.card) : N.S.toCellScheme.grade (ψ (Fin.natAdd L.S.card i)) ≤ m := by
    rw [hψ.lowerEmb.grade_eq]
    exact (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le.trans hgm
  refine ⟨F.display hq hqα, _, _, _, _, _, _, _, F.isLegal_display hq hqα, fun h' ↦ ?_, ?_,
    isLowLayer_of_isGradePrefix_all hL hC hP (F.restrictFace_left_display hqe)
      (F.restrictFace_right_display hqe)
      (hface Coatom.univ_map_left_ne _ I.restrictFace_left)
      (hface Coatom.univ_map_right_ne _ I.restrictFace_right) hsep hmem hlt⟩
  · have h2 := (CompletionBelowFullGrade.display_label_castSucc F hq hqα _).symm.trans h'
    -- the label of the completion at the lower separator cell
    change Label.reduce α (r₁ (Fin.castAdd _ (ψ (Fin.natAdd L.S.card ilo)))) = ⊤ at h2
    rw [hr₁q, decodedLabels_of_le (hgr ilo), reduce_of_lt hlo] at h2
    exact ne_top_of_lt hlo h2
  · refine (CompletionBelowFullGrade.display_label_castSucc F hq hqα _).trans ?_
    -- the label of the completion at the upper separator cell
    change Label.reduce α (r₁ (Fin.castAdd _ (ψ (Fin.natAdd L.S.card ihi)))) = ⊤
    rw [hr₁q, decodedLabels_of_le (hgr ihi), hhi, reduce_top]

end Layer

/-! ### Rows of a state layer -/

/-- A cell of a state layer reads a cell of the level of grade at most its own through the section
of the level at its state. -/
theorem rowAt_sS_natAdd_castAdd {N : SLvl I g} {C : Finset (CProf I)} (i : Fin C.card)
    {e : Fin N.S.card} (he : N.S.toCellScheme.grade e ≤ g + 1) :
    (N.sS C).rowAt (Fin.natAdd N.S.card i) (Fin.castAdd C.card e) =
      N.σs (C.equivFin.symm i).1 e := by
  have hmem : Fin.castAdd C.card e ∈ (N.sS C).toCellScheme.below
      ((N.sS C).toCellScheme.gradedIndex (Fin.natAdd N.S.card i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, he⟩
  rw [Scheme.rowAt_of_mem hmem, Scheme.appendFullCells_row_natAdd, SLvl.Φs_castAdd]

/-! ### Separated states -/

/-- **A separated state with its cutoff lowered is LOW** for the designations of its fields. -/
theorem lowPred_update_of_sepInv {K : ℕ} {N N' : Finset (Fin I.amalgam.card ⊕ Unit)}
    {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card}
    (hT : ∀ f ∈ T, ∃ d, f = Sum.inl d) {P : CProf I} (h : SepInv N' T o P) {c : Label.{u}}
    (hc : c ≤ P (Sum.inr ())) : lowPred K N T o r (Function.update P (Sum.inr ()) c) := by
  intro _ x hx
  obtain ⟨d, rfl⟩ := hT x hx
  rw [Function.update_self, Function.update_of_ne Sum.inl_ne_inr, h.2.2.1 _ hx]
  refine max_le hc ((min_le_left _ _).trans ?_)
  rw [Function.update_of_ne Sum.inl_ne_inr, h.2.1]

/-! ### The actual state -/

section Actual

variable {J : ℕ} {I : Seed.{u} α (g + J + 2)} {o r : Fin I.left.card}

variable (I) in
/-- The **actual state**: the glued labels with the cutoff `⊤`. -/
abbrev actState : CProf I := withCut (fun d ↦ I.amalgam.label d) ⊤

/-- **The actual state is separated.** -/
theorem sepInv_actState
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last (g + J + 2)) o r) :
    SepInv (lowNAll I) (lowT I) (StageType.faceCell I.restrictFace_left o) (actState I) := by
  classical
  refine ⟨top_ne_bot, (owner_copy hs).1, fun x hx ↦ ?_, fun f hf _ k ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hx
    exact (StageType.label_faceCell _ t).trans ht
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    change visibilityReplace k k (I.amalgam.label _) < visibilityReplace k k ⊤
    rw [StageType.label_faceCell, visibilityReplace_top, lt_top_iff_ne_top, Ne,
      visibilityReplace_eq_top_iff]
    exact (mem_filter.mp ht).2

end Actual

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowPaddedReading
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowPaddedTower
-- import VaughtConjecture.Continuation.LowStateReading

/-!
# The padded tower reads the actual state

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3: the display above the
controllers when the faces carry labels other than `⊥` above `K`); semantic contract, items 3, 4
and 8.

**LOW layers from a catalogue of states LOW over every grade.**  The LOW layer of a display
(`StageType.IsLowLayer`) asks the LOW clause of every controller over the proper donor cells of
the display, of every grade (`StageType.properDonorFields`).  The entry of a state reads its proper
donor fields literally (`ProfileTower.donorMax_lowFields`), so a state LOW over the proper donor
fields of every grade of the seed (`ProfileTower.lowNAll`) has a LOW entry
(`ProfileTower.isLowAt_lowFields_all`); the LOW layer and the reading from a level reading the
actual state hold for such a catalogue (`ProfileTower.isLowLayer_of_isGradePrefix_all`,
`ProfileTower.ReadsActualOn.exists_isLowLayer_all`, in
`VaughtConjecture.Continuation.LowStateReading`).

**The padded tower reads the actual state** (`ProfileTower.exists_isLowLayer_pTower`, compiled in
this repository).  Let `I` be the seed of a LOW family at `K = g + 1 < m = g + J + 2`, `L` the level
from the grade `0` at `g`, and the padded tower of the LOW clause over the proper donor fields of
every grade.  Its lifts are the steps for states of
`VaughtConjecture.Continuation.LowPaddedStep` (`ProfileTower.stateCatStep_lowAll_seed`), so it is
good up to `m` with no hypothesis; its top level reads the actual state (the glued labels with the
cutoff `⊤`): the cell of the orbit code at `m` of the actual state reads every old cell of grade at
most `m` as its glued label, the controller of the padded bottom code `s` as `⊤`
(`ProfileTower.le_pTower_hi` at the cutoff `⊤`), and the controller of the partner of `s` at most
at the cutoff cut of the glued labels, below the stage (`ProfileTower.pTower_lo_le`).  The actual
state is separated, and so is `s` (`ProfileTower.sepInv_orbitCode`).  So every LOW family with
`K < k` has a legal display with a LOW layer at `K` whose separator is labelled by a proper label
and `⊤`, and the faces keep their labels.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m g : ℕ} {I : Seed.{u} α m} {L : Lvl I g}

/-! ### The padded tower reads the actual state -/

section Actual

variable {J : ℕ} {I : Seed.{u} α (g + J + 2)} {o r : Fin I.left.card}

local notation "𝒜all" => lowPred (g + 1) (lowNAll I) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

local notation "𝒦" => sCat I (g + 1) (lowPred (g + 1) (lowNAll I) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r))

/-- **The padded tower of the clause over every grade lifts**, for a LOW family at
`K = g + 1 < m = g + J + 2`: the steps for states at every grade from `K` to `m`
(`ProfileTower.stateCatStep_lowAll_seed`) through `ProfileTower.pTowerLifts_of_amalgam`. -/
theorem pTowerLifts_lowAll
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last (g + J + 2)) o r)
    (htb : I.right.topGrade ≤ g + 1) : PTowerLifts (lvlZero I g) 𝒜all (J + 2) := by
  refine pTowerLifts_of_amalgam (lvlZero_good g (by omega)) (readableS_lvlZero g (by omega))
    (fun W ↦ lowPred_withCut_bot W) (fun j hj P h ↦ lowPred_orbitCode hj h) (J + 2) (by omega) ?_
  intro J' hJ' x hx
  exact stateCatStep_lowAll_seed (by omega) hs htb (by omega) (by omega) hx

/-- **The padded tower of the LOW clause over every grade reads the actual state**, for a LOW
family at `K = g + 1 < m = g + J + 2`, with no hypothesis: the completed display over its top
level is legal, has the private context and the donor as faces, and carries a LOW layer at `K`
whose separator is labelled by a proper label and `⊤`. -/
theorem exists_isLowLayer_pTower (hα : Order.IsSuccPrelimit α)
    (hs : I.left.IsSourceGapContextAt (g + 1) Fin.castSuccEmb (Fin.last (g + J + 2)) o r)
    (htb : I.right.topGrade ≤ g + 1) :
    ∃ (D : StageType.{u} α (g + J + 2 + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
      (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
      (G : Finset Label.{u}) (entry : Fin D.card → LowField D → Label.{u})
      (s : LowField D → Label.{u}) (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧
        D.label hi = ⊤ ∧ IsLowLayer (g + 1) h₁ h₂ o r G entry s lo hi := by
  classical
  set L := lvlZero I g with hLdef
  have hL : L.Good := lvlZero_good g (by omega)
  have hF := fieldsLE_low hs htb
  have hA0 : ∀ W : Prof I, 𝒜all (withCut W ⊥) := fun W ↦ lowPred_withCut_bot W
  have hAo : ∀ j, g + 1 ≤ j → ∀ P : CProf I, 𝒜all P → 𝒜all (orbitCode j P) :=
    fun j hj P h ↦ lowPred_orbitCode hj h
  have hlift := pTowerLifts_lowAll hs htb
  have hgood (J' : ℕ) (hJ' : J' ≤ J + 2) : (pTower L 𝒜all J').Good 𝒜all :=
    pTower_good hL hA0 hAo hlift J' hJ' (by omega)
  have hT' : ∀ f ∈ lowT I, ∃ d, f = Sum.inl d ∧ I.amalgam.toCellScheme.grade d ≤ g + 1 :=
    hF.2.1
  have hTi : ∀ f ∈ lowT I, ∃ d, f = Sum.inl d := fun f hf ↦ by
    obtain ⟨d, h, -⟩ := hT' f hf; exact ⟨d, h⟩
  -- the actual state, its code at the top, the padded bottom state
  set P := actState I with hP
  have hPlow : 𝒜all P := isLowAt_of_forall_top fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := hx
    exact (StageType.label_faceCell _ t).trans ht
  set Q := orbitCode (g + J + 2) P with hQ
  have hQs : SepInv (lowNAll I) (lowT I) (StageType.faceCell I.restrictFace_left o) Q :=
    sepInv_orbitCode (sepInv_actState hs)
  have hQc : IsCutLawful I (g + J + 2) (camal Q) :=
    ⟨(isCutLawful_label (I := I) (g + J + 2)).1.map_of_apply_eq_bot (fun d ↦ d.2.2)
        (isWitness_orbitMap (g + J + 2) P) fun _ ↦ orbitMap_eq_bot_iff.mp,
      (isCutLawful_label (I := I) (g + J + 2)).2.map_of_apply_eq_bot (fun d ↦ d.2.2)
        (isWitness_orbitMap (g + J + 2) P) fun _ ↦ orbitMap_eq_bot_iff.mp⟩
  have hQ𝒮 : Q ∈ sCat I (g + (J + 1) + 1) 𝒜all :=
    orbitCode_mem_sCat (g := g + (J + 1)) (isCutLawful_label _) (hAo _ (by omega) P hPlow)
  obtain ⟨iu, hiu⟩ := exists_equivFin_eq hQ𝒮
  set S := pBot g J Q with hS
  set s := orbitCode (g + 1) S with hsdef
  have hSs := sepInv_pBot (g := g) J Q hQs
  have hss : SepInv (lowNAll I) (lowT I) (StageType.faceCell I.restrictFace_left o) s :=
    sepInv_orbitCode hSs
  have hSc : IsCutLawful I (g + 1) (camal S) := isCutLawful_pBot J Q (by
    obtain ⟨hC, hD⟩ := hQc
    exact ⟨hC.mono (X := (_, g + J + 1)) ⟨subset_rfl, by omega⟩,
      hD.mono (X := (_, g + J + 1)) ⟨subset_rfl, by omega⟩⟩)
  have hsc : IsCutLawful I (g + 1) (camal s) :=
    ⟨hSc.1.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap (g + 1) S)
        fun _ ↦ orbitMap_eq_bot_iff.mp,
      hSc.2.map_of_apply_eq_bot (fun d ↦ d.2.2) (isWitness_orbitMap (g + 1) S)
        fun _ ↦ orbitMap_eq_bot_iff.mp⟩
  set c := cutoffCut (g + 1) (lowNAll I) s with hc
  have hclt : c < s (Sum.inr ()) := cutoffCut_lt_of_sepInv hss
  have hcmem : c ∈ grid (g + 1) (bound I) := cutoffCut_orbitCode_mem_grid _ _ _
  have hsK : s ∈ 𝒦 := by
    refine mem_sCat.mpr ⟨orbitCode_mem_codeGrid _ _, hsc, orbitCode_orbitCode, ?_⟩
    have := lowPred_update_of_sepInv (K := g + 1) (N := lowNAll I)
      (r := StageType.faceCell I.restrictFace_left r) hTi hss le_rfl
    rwa [Function.update_eq_self] at this
  have hpK : Function.update s (Sum.inr ()) c ∈ 𝒦 := by
    refine mem_sCat.mpr ⟨fun f ↦ ?_, ?_,
      orbitCode_update_cutoffCut inr_notMem_lowNAll orbitCode_orbitCode hss.2.1,
      lowPred_update_of_sepInv hTi hss hclt.le⟩
    · rcases f with d | z
      · rw [Function.update_of_ne Sum.inl_ne_inr]; exact orbitCode_mem_codeGrid _ _ _
      · rw [Function.update_self]; exact grid_subset_codeGrid _ _ hcmem
    · have hcam : camal (Function.update s (Sum.inr ()) c) = camal s :=
        funext fun _ ↦ Function.update_of_ne Sum.inl_ne_inr _ _
      rw [hcam]; exact hsc
  obtain ⟨ihi, hihi⟩ := exists_equivFin_eq hsK
  obtain ⟨ilo, hilo⟩ := exists_equivFin_eq hpK
  -- the top state level, its layer below, and the reading
  set N₁ := pTower L 𝒜all (J + 1) with hN₁
  have hN₁ : N₁.Good 𝒜all := hgood (J + 1) (by omega)
  have hN₂ : (pTower L 𝒜all (J + 2)).Good 𝒜all := hgood (J + 2) le_rfl
  set θ := upperDecoderAt (g + J + 2) (g + J + 2 + 1) (bound I) P with hθ
  have hθw : IsWitness (stepSuppressor (g + J + 2)) θ := isWitness_upperDecoderAt (by omega)
  have hgrK (i : Fin (𝒦).card) :
      N₁.S.toCellScheme.grade (pEmb J (Fin.natAdd L.S.card i)) = g + 1 :=
    ((isGradePrefix_pEmb J).lowerEmb.grade_eq _).trans
      (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i)
  have hrow (i : Fin (𝒦).card) :
      (pTower L 𝒜all (J + 2)).S.rowAt (Fin.natAdd N₁.S.card iu)
        (pEmb (J + 1) (Fin.natAdd L.S.card i)) = N₁.σs Q (pEmb J (Fin.natAdd L.S.card i)) := by
    have h := rowAt_sS_natAdd_castAdd (N := N₁) (C := sCat I (g + (J + 1) + 1) 𝒜all) iu
      (e := pEmb J (Fin.natAdd L.S.card i)) (by rw [hgrK]; omega)
    rw [hiu] at h
    exact h
  refine ReadsActualOn.exists_isLowLayer_all hα hL
    (fun R hR ↦ ⟨(mem_sCat.mp hR).1, (mem_sCat.mp hR).2.2.2⟩)
    (N := (pTower L 𝒜all (J + 2)).forget)
    (hN₂.forget hA0) (hN₁.hasBotExtension_pnext hA0) (by omega) (by omega)
    (ψ := pEmb (J + 1)) (isGradePrefix_pEmb (J + 1)) (fun d ↦ pTower_embed (J + 1) d)
    ⟨Fin.natAdd N₁.S.card iu, θ, ilo, ihi, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _,
      hθw, fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot, fun d hd ↦ ?_, by rw [hilo, hihi],
      by rw [hihi]; exact hcmem, by rw [hihi]; exact hclt, ?_, ?_⟩
  · -- the old cells
    -- the row of the cell of the actual code at an old cell, through the scheme of the layer
    change θ ((N₁.sS (sCat I (g + (J + 1) + 1) 𝒜all)).rowAt (Fin.natAdd N₁.S.card iu)
      (Fin.castAdd _ (N₁.embed d))) = _
    rw [rowAt_sS_natAdd_castAdd iu (by rw [hN₁.lowerEmb.grade_eq]; omega), hiu, hN₁.literal]
    exact upperDecoderAt_orbitCode _
  · -- the controller of `s` is read as `⊤`
    -- the row of the cell of the actual code at the controller of `s`
    change θ ((pTower L 𝒜all (J + 2)).S.rowAt (Fin.natAdd N₁.S.card iu)
      (pEmb (J + 1) (Fin.natAdd L.S.card ihi))) = ⊤
    rw [hrow]
    have h1 := le_pTower_hi (L := L) (A := 𝒜all) J Q ihi hihi
    have h2 : θ (Q (Sum.inr ())) = ⊤ := upperDecoderAt_orbitCode _
    exact top_le_iff.mp (h2 ▸ hθw.monotone h1)
  · -- the controller of the partner is read below the stage
    -- the row of the cell of the actual code at the controller of the partner of `s`
    change θ ((pTower L 𝒜all (J + 2)).S.rowAt (Fin.natAdd N₁.S.card iu)
      (pEmb (J + 1) (Fin.natAdd L.S.card ilo))) < α
    rw [hrow]
    have h1 := pTower_lo_le (L := L) (A := 𝒜all) (lowNAll I) J Q ilo hilo hclt
    have h2 := upperDecoder_cutoff_orbitCode (K := g + 1) (k := g + J + 2) (by omega)
      (lowNAll I) P
    refine (hθw.monotone h1).trans_lt (h2.trans_lt ?_)
    rw [visibilityReplace_lt_iff hα]
    refine Finset.sup_lt_iff (WithBot.bot_lt_coe _) |>.mpr fun f hf ↦ ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hf
    -- a proper donor field reads the glued label of a donor cell
    change I.amalgam.label _ < α
    rw [StageType.label_faceCell]
    exact (I.right.atStage t).resolve_right (mem_filter.mp ht).2

end Actual

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowFullGradeCatalogue
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Extension.TowerCatalogueLayer

/-!
# The catalogue layer as the layer of grade `m + 1`

Roadmap, Layer 3 ((R2), the LOW layer at the grade `K = k + 1`).

The capped lift from a coatom into a catalogue layer over a good level
(`ProfileTower.Lvl.Good.cappedLift_catS`) and its cap `⊥` and cap-ball steps on the amalgam
(`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom`,
`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_cap`) were stated for `g + 1 ≤ m`.  On a seed of
`m + 2` points the coatoms have `m + 1` points, so the catalogue layer may sit at the grade
`m + 1`, the largest grade below the apex.

* `ProfileTower.Lvl.Good.cappedLift_catS_succ`: the capped lift for `g + 1 ≤ m + 1`, with the same
  proof (the coatom carries a cell of every grade up to `m + 1`).
* `ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_top`,
  `ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_cap_top`: the steps on the amalgam at the
  grade `m + 1`.  The common face of the two coatoms has `m` points, so it carries no cell of the
  grade `m + 1`: the trace on it is lifted from the graded face `(C ∩ D, m)` into the other coatom
  at the grade `m + 1` (bountifulness of the amalgam between graded faces of different grades), and
  every cell below both coatoms lies below `(C ∩ D, m)`
  (`ProfileTower.exists_isCutLawful_of_coatom_succ`, for every `m`).
* `ProfileTower.Lvl.Good.cappedLift_catS_of_catStep_top`: the capped lift at the grade `m + 1`
  from the catalogue step (`ProfileTower.Lvl.CatStep`).

## References

Bountifulness is [Kni26, Definition 2.5.14]; the catalogue layers are those of [Kni26, §4.3].
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

section Succ

variable {g : ℕ} {L : Lvl I g} {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

/-- **The capped lift from a coatom into the catalogue layer over a good level**, at the grade `g +
1`, for `g + 1 ≤ m + 1`, given the catalogue step on the amalgam:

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
theorem Lvl.Good.cappedLift_catS_succ (hL : L.Good) (hgm : g + 1 ≤ m + 1) {x : Fin (m + 2)}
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
  classical
  have hCsub : ∀ P ∈ 𝒞, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) := fun P hP ↦ ⟨(mem_predCat.mp hP).1, (mem_predCat.mp hP).2.1⟩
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
    obtain ⟨q, hq, hqW⟩ := hL.exists_extension_cat_bot hCsub hQC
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
    refine ⟨hL.catS_consistent hCsub _, fun z ↦ ?_, fun z ↦ ?_, fun h hh hs hb ↦ ?_⟩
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
      obtain ⟨q, hq, hqW, hqa⟩ := hL.exists_extension_cat hCsub hP hPo hh hs hb.ne' hWP hβ
        (mem_predCat_of hW hβB hlow)
      refine ⟨q, hq, fun z hz ↦ ?_, fun z ↦ by rw [hrowB]; exact hqa z⟩
      obtain ⟨z, hzY⟩ := z
      obtain ⟨d, hd, hds, rfl⟩ := hcoat (hz.elim id id)
      have := hqW d hd
      rwa [hWw d hd hds] at this

end Succ

section Top

variable {L : Lvl I m} {A : CProf I → Prop} {C : Finset (CProf I)}

local notation "𝒞" => predCat I (m + 1) A

/-- **The step on the amalgam at a positive cap, with the cap ball of a profile**: for a profile
`P` lawful on the grade-`(m + 1)` cut and a cap `h` self-visible at `m + 1`, every labelling lawful
below a coatom that agrees there with `P` capped at `h` is, at the amalgam cells below the coatom,
an amalgam profile lawful on the cut agreeing everywhere with `P` capped at `h`
(`ProfileTower.exists_isCutLawful_of_coatom_succ` at the old labels). -/
theorem Lvl.Good.exists_cutLawful_of_coatom_cap_top (hL : L.Good)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {P : Prof I}
    (hP : IsCutLawful I (m + 1) P) {h : Label.{u}} (hh : IsSelfVisible (m + 1) h)
    {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, m + 1) (fun z ↦ w z))
    (hwP : ∀ d, I.amalgam.toCellScheme.grade d ≤ m + 1 →
      I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
        min (w (Fin.castAdd _ (L.embed d))) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I (m + 1) W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ m + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      ∀ d, min (W d) h = min (P d) h := by
  have ha : I.amalgam.rows.IsLawfulBelow (univ.erase x, m + 1)
      fun d ↦ w (Fin.castAdd _ (L.embed d)) :=
    (hL.isLawfulBelow_old_iff (X := (univ.erase x, m + 1)) (Seed.ne_univ_erase x)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp ((L.isLawfulBelow_catS_iff (C := C)
        (fun h ↦ Seed.ne_univ_erase x (univ_subset_iff.mp h.1))).mp hw)
  obtain ⟨W, hW, hWa, hWP⟩ := exists_isCutLawful_of_coatom_succ hx hh hP
    (f := fun d ↦ w (Fin.castAdd _ (L.embed d))) ha fun d hd ↦ hwP d hd.2 hd.1
  exact ⟨W, hW, fun d hd hds ↦ hWa d ⟨hds, hd⟩, hWP⟩

/-- **The catalogue step at the cap `⊥`**: every labelling of the catalogue layer
lawful below a coatom at the grade `m + 1` is, at the amalgam cells below the coatom, an amalgam
profile lawful on the grade-`(m + 1)` cut
(`ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_cap_top` at the profile `⊥` and the cap `⊥`). -/
theorem Lvl.Good.exists_cutLawful_of_coatom_top (hL : L.Good) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, m + 1) (fun z ↦ w z)) :
    ∃ W : Prof I, IsCutLawful I (m + 1) W ∧
      ∀ d, I.amalgam.toCellScheme.grade d ≤ m + 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d)) :=
  have ⟨W, hW, hWw, _⟩ := hL.exists_cutLawful_of_coatom_cap_top hx (P := fun _ ↦ ⊥)
    ⟨Rows.isLawfulBelow_const_bot _, Rows.isLawfulBelow_const_bot _⟩ (isSelfVisible_bot _) hw
    fun _ _ _ ↦ by simp
  ⟨W, hW, hWw⟩

/-- **The capped lift from a coatom into the catalogue layer at the grade `m + 1`, from the
catalogue step**: the cap `⊥` is `ProfileTower.Lvl.Good.exists_cutLawful_of_coatom_top`. -/
theorem Lvl.Good.cappedLift_catS_of_catStep_top (hL : L.Good) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hAbot : ∀ W : Prof I, A (withCut W ⊥))
    (hstep : L.CatStep A x) :
    (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  have hA0 : A fun _ ↦ ⊥ := by
    convert hAbot (fun _ ↦ ⊥) using 1
    funext f
    rcases f with d | z <;> rfl
  hL.cappedLift_catS_succ le_rfl hx hA0 (fun _ hw ↦ by
    obtain ⟨W, hW, hWw⟩ := hL.exists_cutLawful_of_coatom_top hx hw
    exact ⟨W, hW, hWw, hAbot _⟩) hstep

end Top

/-! ### The case `m = 0`

The fill of the other coatom and the two steps on the amalgam at the grade `1`, on a seed of `2`
points: no positivity premise on `m`. -/

/-- The fill of the other coatom at the grade `1`, on a seed of `2` points. -/
theorem exists_isCutLawful_of_coatom_succ_zero {I : Seed.{u} α 0} {x : Fin 2}
    (hx : x ∈ (Pts : Finset (Fin 2))) {h : Label.{u}} (hh : IsSelfVisible 1 h)
    {P : Prof I} (hP : IsCutLawful I 1 P) {f : Prof I}
    (hf : I.amalgam.rows.IsLawfulBelow (univ.erase x, 1) fun d ↦ f d)
    (hfP : ∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, 1), min (f d) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I 1 W ∧
      (∀ d ∈ I.amalgam.toCellScheme.below (univ.erase x, 1), W d = f d) ∧
      ∀ d, min (W d) h = min (P d) h :=
  exists_isCutLawful_of_coatom_succ hx hh hP hf hfP

/-- The step on the amalgam with the cap ball of a profile at the grade `1`, for `m = 0`. -/
theorem Lvl.Good.exists_cutLawful_of_coatom_cap_top_zero {I : Seed.{u} α 0} {L : Lvl I 0}
    {C : Finset (CProf I)} (hL : L.Good) {x : Fin 2}
    (hx : x ∈ (Pts : Finset (Fin 2))) {P : Prof I} (hP : IsCutLawful I 1 P) {h : Label.{u}}
    (hh : IsSelfVisible 1 h) {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, 1) (fun z ↦ w z))
    (hwP : ∀ d, I.amalgam.toCellScheme.grade d ≤ 1 → I.amalgam.toCellScheme.scope d ⊆ univ.erase x →
      min (w (Fin.castAdd _ (L.embed d))) h = min (P d) h) :
    ∃ W : Prof I, IsCutLawful I 1 W ∧
      (∀ d, I.amalgam.toCellScheme.grade d ≤ 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d))) ∧
      ∀ d, min (W d) h = min (P d) h :=
  hL.exists_cutLawful_of_coatom_cap_top hx hP hh hw hwP

/-- The step on the amalgam at the cap `⊥` at the grade `1`, for `m = 0`. -/
theorem Lvl.Good.exists_cutLawful_of_coatom_top_zero {I : Seed.{u} α 0} {L : Lvl I 0}
    {C : Finset (CProf I)} (hL : L.Good) {x : Fin 2}
    (hx : x ∈ (Pts : Finset (Fin 2))) {w : Fin (L.catS C).card → Label.{u}}
    (hw : (L.catS C).rows.IsLawfulBelow (univ.erase x, 1) (fun z ↦ w z)) :
    ∃ W : Prof I, IsCutLawful I 1 W ∧
      ∀ d, I.amalgam.toCellScheme.grade d ≤ 1 →
        I.amalgam.toCellScheme.scope d ⊆ univ.erase x → W d = w (Fin.castAdd _ (L.embed d)) :=
  hL.exists_cutLawful_of_coatom_top hx hw

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowFullGradeStep
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowFullGradeCatalogue
-- import VaughtConjecture.Continuation.LowStepTie
-- import VaughtConjecture.Continuation.LowTowerLevel

/-!
# The capped lift into the LOW layer at the grade `m + 1`

Roadmap, Layer 3 ((R2), the LOW layer at the grade `K = k + 1`).

For a seed on `m + 2` points whose private context (on `k + 1 = m + 1` points) is a source-gap
context of grade `K = m + 1` with the lost point last, the owner is the cell of full scope and
grade `m + 1` of the private coatom, and the LOW layer is the catalogue layer at the grade `m + 1`
over a good level at the grade `m`.  The capped lift from either coatom into it
(`ProfileTower.Lvl.Good.cappedLift_lowS_seed_top`) holds under the designations of the seed with
no open hypothesis, as below the full grade (`ProfileTower.Lvl.Good.cappedLift_lowS_seed`):

* the unserved case at the full grade is `StageType.lowStepUnserved`;
* the tie case is that of a donor top of grade `K` (`StageType.lowStepTie_of_top_grade`);
* the two LOW steps from the coatoms (`ProfileTower.Lvl.Good.lowStep_donor_top`,
  `ProfileTower.Lvl.Good.lowStep_private_top`) are those below the full grade with the trace on
  the common face lifted from its graded face of grade `m` (the common face has `m` points); every
  cell below both coatoms lies below it;
* the capped lift from the LOW step is `ProfileTower.Lvl.Good.cappedLift_catS_of_catStep_top`.

## References

The LOW layer is the step of [AFK26] at the owner's grade; bountifulness is [Kni26, Definition
2.5.14].
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {N : Finset (Fin I.amalgam.card ⊕ Unit)}
  {T : Set (Fin I.amalgam.card ⊕ Unit)} {o r : Fin I.amalgam.card} {L : Lvl I m}

local notation "𝒞" => lowCat I (m + 1) N T o r

/-- **The LOW step from the donor coatom, except in the unserved case.**  Let the private context
(the left face of the seed) be a source-gap context of grade `m + 1` with the lost point last,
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
theorem Lvl.Good.lowStep_donor_top (hL : L.Good) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (hU : StageType.LowStepUnserved (m + 1) I.left (Fin.last m) o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ m + 1 →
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
  have ha : I.amalgam.rows.IsLawfulBelow (coatD, m + 1) fun d ↦ a d := by
    have h1 := (L.isLawfulBelow_lowS_iff (C := 𝒞) (fun h' ↦ Seed.ne_univ_erase _
      (univ_subset_iff.mp h'.1))).mp hw
    exact (hL.isLawfulBelow_old_iff (X := (coatD, m + 1)) (Seed.ne_univ_erase _)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
  have haP (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)) :
      min (a d) h = min (P (Sum.inl d)) h := hwP d hd.2 hd.1
  -- lift the trace on the common face into the private coatom, capped at `h` along `P`
  set O : Finset (Fin (m + 2)) × ℕ := (coatD ∩ coatC, m) with hO
  have hOV : O ≤ (coatC, m + 1) := ⟨inter_subset_right, by simp only [hO]; omega⟩
  have hOU : O ≤ (coatD, m + 1) := ⟨inter_subset_left, by simp only [hO]; omega⟩
  have hlift : I.amalgam.rows.CappedLift hOV :=
    cappedLift_inter_succ hOf hOcard (I.erase_mem_faces hyP) (Seed.card_erase _) hOV
  obtain ⟨q', hq', hq'P, hq'a⟩ := (Rows.cappedLift_iff_forall_exists hOV).mp hlift h hh
    (fun d ↦ a d) (fun d ↦ P (Sum.inl d)) (ha.mono hOU) hPC
    fun d ↦ (haP d (I.amalgam.toCellScheme.below_mono hOU d.2)).symm
  -- the glued amalgam profile
  set A : Prof I := fun d ↦
    if hd : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1) then a d
    else if hd' : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1) then q' ⟨d, hd'⟩
    else P (Sum.inl d) with hA
  have hAD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)) :
      A d = a d := dite_eq_left hd
  have hAC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)) :
      A d = q' ⟨d, hd⟩ := by
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)
    · rw [hAD d hdD]
      exact (hq'a ⟨d, ⟨subset_inter hdD.1 hd.1,
        (I.amalgam.isWellFormed.isWellFormed.grade_le_card d).trans
        ((card_le_card (subset_inter hdD.1 hd.1)).trans hOcard.le)⟩⟩).symm
    · exact (dite_eq_right hdD).trans (dite_eq_left hd)
  have hAP (d : Fin I.amalgam.card) : min (A d) h = min (P (Sum.inl d)) h := by
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)
    · rw [hAD d hdD]; exact haP d hdD
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)
    · rw [hAC d hdC]; exact hq'P ⟨d, hdC⟩
    · have hAd : A d = P (Sum.inl d) := (dite_eq_right hdD).trans (dite_eq_right hdC)
      rw [hAd]
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, m + 1) fun d ↦ A d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hAD d hd).symm).mp ha
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, m + 1) fun d ↦ A d := by
    convert hq' using 1
    funext d
    exact hAC d.1 d.2
  -- the agreement and the coded cutoff, for a profile equal to `A` below the donor coatom
  have hfinish (W : Prof I) (hWC : I.amalgam.rows.IsLawfulBelow (coatC, m + 1) fun d ↦ W d)
      (hWD : ∀ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : donorMax N (withCutoff W ⊥) < min (P (Sum.inr ())) h →
        ∀ x ∈ T, frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ withCutoff W ⊥ x) :
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (m + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ m + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.castSucc (Fin.last m)) →
            W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (m + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        IsLowAt (m + 1) N T (Sum.inl o) (Sum.inl r) (Sum.inr ())
          (withCutoff (orbitCode (m + 1) W) β) := by
    obtain ⟨β, hβB, hβ, hlow⟩ := exists_codedCutoff hP hh hsh hWP hNinr hTinr hfr
    exact ⟨W, β, ⟨hWC, (Rows.isLawfulBelow_congr fun d hd ↦ hWD d hd).mpr hAlD⟩,
      fun d hd hds ↦ (hWD d ⟨hds, hd⟩).trans (hAD d ⟨hds, hd⟩), hWP, hβB, hβ, hlow⟩
  by_cases hact : donorMax N (withCutoff A ⊥) < min (P (Sum.inr ())) h
  swap
  · exact hfinish A hAlC (fun _ _ ↦ rfl) hAP fun h' ↦ absurd h' hact
  -- the private face, lowered
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_left
  have hX : Prod.map (Finset.map (Coatom.left m)) id ((univ : Finset (Fin (m + 1))), m + 1) =
      (coatC, m + 1) := by
    rw [Prod.map_apply, Coatom.univ_map_left]; rfl
  set fc : Fin I.left.card → Fin I.amalgam.card := StageType.faceCell I.restrictFace_left with hfc
  set ut : Fin I.left.card → Label.{u} := fun i ↦ A (fc i) with hut_def
  have hut : I.left.rows.IsLawfulBelow ((univ : Finset (Fin (m + 1))), m + 1)
      (fun i ↦ ut i) := by
    refine (Scheme.isLawfulBelow_faceCell_iff he _ A).mpr ?_
    rw [hX]
    exact hAlC
  have hMh : donorMax N (withCutoff A ⊥) < h := hact.trans_le (min_le_right _ _)
  have hroot : ∀ i, I.left.toCellScheme.grade i ≤ m + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ → ut i ≤ h := fun i hi hl ht ↦
    ((le_donorMax (a := withCutoff A ⊥) (hNroot i hi hl ht)).trans hMh.le)
  obtain ⟨vt, hvt, hvcap, hvroot, hvfr⟩ :=
    hs.exists_frontier_le_of_unserved I.isLegal_left hU hut hh hb hroot
  have hinj : Function.Injective fc := Scheme.faceCell_injective he
  set vt' : Fin I.left.card → Label.{u} := fun i ↦
    if I.left.toCellScheme.grade i ≤ m + 1 then vt i else ut i with hvt'
  set W : Prof I := Function.extend fc vt' A with hW
  have hWf (i : Fin I.left.card) : W (fc i) = vt' i := hinj.extend_apply _ _ i
  have hWle (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i ≤ m + 1) :
      W (fc i) = vt i := (hWf i).trans (ite_eq_left hi)
  have hWgt (i : Fin I.left.card) (hi : ¬ I.left.toCellScheme.grade i ≤ m + 1) :
      W (fc i) = ut i := (hWf i).trans (ite_eq_right hi)
  have hWD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)) :
      W d = A d := by
    by_cases hex : ∃ i, fc i = d
    · obtain ⟨i, rfl⟩ := hex
      have hgi : I.left.toCellScheme.grade i ≤ m + 1 := by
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
  have hWC : I.amalgam.rows.IsLawfulBelow (coatC, m + 1) fun d ↦ W d := by
    rw [← hX]
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mp ?_
    exact (Rows.isLawfulBelow_congr (R := I.left.rows) (X := ((univ : Finset (Fin (m + 1))), m + 1))
      (w := fun i ↦ vt i) (w' := fun i ↦ W (fc i))
      fun i hi ↦ (hWle i (show I.left.toCellScheme.grade i ≤ m + 1 from hi.2)).symm).mp hvt
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P (Sum.inl d)) h := by
    by_cases hex : ∃ i, fc i = d
    · obtain ⟨i, rfl⟩ := hex
      by_cases hgi : I.left.toCellScheme.grade i ≤ m + 1
      · rw [hWle i hgi, hvcap i hgi]; exact hAP _
      · rw [hWgt i hgi]; exact hAP _
    · have hWd : W d = A d := Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hex ⟨i, hi⟩
      rw [hWd]; exact hAP d
  refine hfinish W hWC hWD hWP fun _ x hx ↦ ?_
  -- the frontier condition
  obtain ⟨d, rfl, hdD⟩ := hTQ x hx
  have hgo : I.left.toCellScheme.grade o' ≤ m + 1 := hs.grade_owner.le
  have hgr : I.left.toCellScheme.grade r' ≤ m + 1 :=
    (StageType.grade_le_topGrade hs.label_lost).trans hs.topGrade_eq.le
  have hfrW : frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ h := by
    unfold Label.frontier
    change min (W o) (visibilityReplace (m + 1) (m + 1) (W r)) ≤ h
    rw [ho, hr, hWle o' hgo, hWle r' hgr]
    exact hvfr
  change frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ W d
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
  have hmin := min_frontier_eq (K := m + 1) (o := Sum.inl o) (r := Sum.inl r)
    (a := withCutoff W ⊥) (b := P) hh (hWP o) (hWP r)
  have hfP : frontier (m + 1) (Sum.inl o) (Sum.inl r) P < h := hPx.trans_lt (hAPd ▸ hAh)
  have h2 : min (frontier (m + 1) (Sum.inl o) (Sum.inl r) P) h =
      min (frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥)) h := hmin.symm
  have hfW : frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) =
      frontier (m + 1) (Sum.inl o) (Sum.inl r) P := eq_of_min_eq_of_lt h2 hfP
  rw [hfW, ← hAPd]
  exact hPx

/-- **The LOW step from the private coatom, except in the tie case.**  Let the private context be
a source-gap context of grade `m + 1` with the lost point last, owner `o'` and lost top `r'`
(copies `o`, `r`), the donor of top grade at most `m + 1`, the donor tops the copies of the tops of
the donor, the copies of the proper donor cells of grade at most `m + 1` proper donor fields, and
the proper donor fields cells below the donor coatom.  Given the tie case of the donor face
(`StageType.LowStepTie`), the LOW step holds from the private coatom.  The trace of the
prescription on the common face is lifted into the donor coatom capped at the cap; when the
serving profile is active and the prescribed private frontier `c` is above the cap, the donor face
is replaced by one reading every donor top off the root at least at `c`
(`StageType.IsLowFamily.exists_raised`; the root tops are at least `c` by the strict source gaps);
when `c` is at most the cap, the capped agreement with the serving profile already gives the
frontier condition; the cutoff is coded by `exists_codedCutoff`. -/
theorem Lvl.Good.lowStep_private_top (hL : L.Good) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1)
    (hTie : StageType.LowStepTie (m + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ m + 1 →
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
  have ha : I.amalgam.rows.IsLawfulBelow (coatC, m + 1) fun d ↦ a d := by
    have h1 := (L.isLawfulBelow_lowS_iff (C := 𝒞) (fun h' ↦ Seed.ne_univ_erase _
      (univ_subset_iff.mp h'.1))).mp hw
    exact (hL.isLawfulBelow_old_iff (X := (coatC, m + 1)) (Seed.ne_univ_erase _)
      (w := fun e ↦ w (Fin.castAdd _ e))).mp h1
  have haP (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)) :
      min (a d) h = min (P (Sum.inl d)) h := hwP d hd.2 hd.1
  set O : Finset (Fin (m + 2)) × ℕ := (coatC ∩ coatD, m) with hO
  have hOV : O ≤ (coatD, m + 1) := ⟨inter_subset_right, by simp only [hO]; omega⟩
  have hOU : O ≤ (coatC, m + 1) := ⟨inter_subset_left, by simp only [hO]; omega⟩
  have hlift : I.amalgam.rows.CappedLift hOV :=
    cappedLift_inter_succ hOf hOcard (I.erase_mem_faces hyP) (Seed.card_erase _) hOV
  obtain ⟨q', hq', hq'P, hq'a⟩ := (Rows.cappedLift_iff_forall_exists hOV).mp hlift h hh
    (fun d ↦ a d) (fun d ↦ P (Sum.inl d)) (ha.mono hOU) hPD
    fun d ↦ (haP d (I.amalgam.toCellScheme.below_mono hOU d.2)).symm
  set A : Prof I := fun d ↦
    if hd : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1) then a d
    else if hd' : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1) then q' ⟨d, hd'⟩
    else P (Sum.inl d) with hA
  have hAC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)) :
      A d = a d := dite_eq_left hd
  have hAD (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)) :
      A d = q' ⟨d, hd⟩ := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)
    · rw [hAC d hdC]
      exact (hq'a ⟨d, ⟨subset_inter hdC.1 hd.1,
        (I.amalgam.isWellFormed.isWellFormed.grade_le_card d).trans
        ((card_le_card (subset_inter hdC.1 hd.1)).trans hOcard.le)⟩⟩).symm
    · exact (dite_eq_right hdC).trans (dite_eq_left hd)
  have hAP (d : Fin I.amalgam.card) : min (A d) h = min (P (Sum.inl d)) h := by
    by_cases hdC : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)
    · rw [hAC d hdC]; exact haP d hdC
    by_cases hdD : d ∈ I.amalgam.toCellScheme.below (coatD, m + 1)
    · rw [hAD d hdD]; exact hq'P ⟨d, hdD⟩
    · have hAd : A d = P (Sum.inl d) := (dite_eq_right hdC).trans (dite_eq_right hdD)
      rw [hAd]
  have hAlC : I.amalgam.rows.IsLawfulBelow (coatC, m + 1) fun d ↦ A d :=
    (Rows.isLawfulBelow_congr fun d hd ↦ (hAC d hd).symm).mp ha
  have hAlD : I.amalgam.rows.IsLawfulBelow (coatD, m + 1) fun d ↦ A d := by
    convert hq' using 1
    funext d
    exact hAD d.1 d.2
  have hfinish (W : Prof I) (hWD : I.amalgam.rows.IsLawfulBelow (coatD, m + 1) fun d ↦ W d)
      (hWC : ∀ d ∈ I.amalgam.toCellScheme.below (coatC, m + 1), W d = A d)
      (hWP : ∀ d, min (W d) h = min (P (Sum.inl d)) h)
      (hfr : donorMax N (withCutoff W ⊥) < min (P (Sum.inr ())) h →
        ∀ x ∈ T, frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) ≤ withCutoff W ⊥ x) :
      ∃ (W : Prof I) (β : Label.{u}), IsCutLawful I (m + 1) W ∧
        (∀ d, I.amalgam.toCellScheme.grade d ≤ m + 1 →
          I.amalgam.toCellScheme.scope d ⊆ univ.erase (Fin.last (m + 1)) →
            W d = w (Fin.castAdd _ (L.embed d))) ∧
        (∀ d, min (W d) h = min (P (Sum.inl d)) h) ∧ β ∈ codeGrid (m + 1) (bound I) ∧
        min β h = min (P (Sum.inr ())) h ∧
        IsLowAt (m + 1) N T (Sum.inl o) (Sum.inl r) (Sum.inr ())
          (withCutoff (orbitCode (m + 1) W) β) := by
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
  set c := frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff A ⊥) with hc_def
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
  have hF : StageType.IsLowFamily (m + 1) I.left I.right I.face o' r' :=
    ⟨I.isLegal_left, I.isLegal_right, I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩
  set fcL := StageType.faceCell I.restrictFace_left with hfcL
  set fcR := StageType.faceCell I.restrictFace_right with hfcR
  set f : Fin I.left.card → Label.{u} := I.left.toCellScheme.splice (m + 1) (fun _ ↦ ⊥)
    fun i ↦ A (fcL i) with hf_def
  set R : Fin I.right.card → Label.{u} := I.right.toCellScheme.splice (m + 1) (fun _ ↦ ⊥)
    fun j ↦ P (Sum.inl (fcR j)) with hR_def
  have hf : H2.LawfulAt I.left (m + 1) f := lawfulAt_left hAlC
  have hR : H2.LawfulAt I.right (m + 1) R := lawfulAt_right (W := amal P) hPD
  have hfle (i : Fin I.left.card) (hi : I.left.toCellScheme.grade i ≤ m + 1) : f i = A (fcL i) :=
    CellScheme.splice_of_le hi
  have hRle (j : Fin I.right.card) (hj : I.right.toCellScheme.grade j ≤ m + 1) :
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
    by_cases hx : I.left.toCellScheme.grade (StageType.faceCell I.restrictFace_face_left x) ≤ m + 1
    · rw [hfle _ hx, hRle _ (hg ▸ hx), hroot]; exact hAP _
    · rw [hf_def, hR_def, CellScheme.splice_of_lt (_root_.not_le.mp hx),
        CellScheme.splice_of_lt (_root_.not_le.mp (hg ▸ hx))]
  have hgo : I.left.toCellScheme.grade o' ≤ m + 1 := hs.grade_owner.le
  have hgr : I.left.toCellScheme.grade r' ≤ m + 1 :=
    (StageType.grade_le_topGrade hs.label_lost).trans hs.topGrade_eq.le
  have hcf : c = min (f o') (visibilityReplace (m + 1) (m + 1) (f r')) := by
    rw [hc_def, hfle o' hgo, hfle r' hgr, ← ho, ← hr]; rfl
  have htop : ∀ t, I.right.label t = ⊤ → I.right.toCellScheme.grade t ≤ m + 1 →
      t ∉ I.right.toScheme.visibleCells Fin.castSuccEmb → h ≤ R t := fun t ht hg _ ↦ by
    rw [hRle t hg]
    have := hgap _ (hTtop t ht)
    rwa [min_eq_right hhc.le] at this
  have hlow : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ m + 1 → R t < h :=
    fun t ht hg ↦ by
      rw [hRle t hg, hNP _ (hLoN t ht hg)]
      exact (le_donorMax (a := withCutoff A ⊥) (hLoN t ht hg)).trans_lt hMh
  obtain ⟨Wt, hWt, hWtr, hWtR, hWtc⟩ :=
    hF.exists_raised hTie hh hb hhc hR hf hag hlow hcf htop
  -- glue the raised donor face on the amalgam
  have he := StageType.comap_toScheme_of_restrictFace I.restrictFace_right
  have hX : Prod.map (Finset.map (Coatom.right m)) id ((univ : Finset (Fin (m + 1))), m + 1) =
      (coatD, m + 1) := by
    rw [Prod.map_apply, Coatom.univ_map_right]; rfl
  have hinj : Function.Injective fcR := Scheme.faceCell_injective he
  set wt' : Fin I.right.card → Label.{u} := fun j ↦
    if I.right.toCellScheme.grade j ≤ m + 1 then Wt j else A (fcR j) with hwt'
  set W : Prof I := Function.extend fcR wt' A with hW
  have hWf (j : Fin I.right.card) : W (fcR j) = wt' j := hinj.extend_apply _ _ j
  have hWle (j : Fin I.right.card) (hj : I.right.toCellScheme.grade j ≤ m + 1) :
      W (fcR j) = Wt j := (hWf j).trans (ite_eq_left hj)
  have hWgt (j : Fin I.right.card) (hj : ¬ I.right.toCellScheme.grade j ≤ m + 1) :
      W (fcR j) = A (fcR j) := (hWf j).trans (ite_eq_right hj)
  have hWC (d : Fin I.amalgam.card) (hd : d ∈ I.amalgam.toCellScheme.below (coatC, m + 1)) :
      W d = A d := by
    by_cases hex : ∃ j, fcR j = d
    · obtain ⟨j, rfl⟩ := hex
      have hgj : I.right.toCellScheme.grade j ≤ m + 1 := by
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
          m + 1 := by
        rw [StageType.grade_faceCell, ← StageType.grade_faceCell I.restrictFace_face_right]
        exact hgj
      exact hfle _ hgx
    · exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hex ⟨j, hj⟩
  have hWD : I.amalgam.rows.IsLawfulBelow (coatD, m + 1) fun d ↦ W d := by
    rw [← hX]
    refine (Scheme.isLawfulBelow_faceCell_iff he _ W).mp ?_
    exact (Rows.isLawfulBelow_congr (R := I.right.rows)
      (X := ((univ : Finset (Fin (m + 1))), m + 1)) (w := fun j ↦ Wt j) (w' := fun j ↦ W (fcR j))
      fun j hj ↦ (hWle j (show I.right.toCellScheme.grade j ≤ m + 1 from hj.2)).symm).mp hWt.1
  have hWP (d : Fin I.amalgam.card) : min (W d) h = min (P (Sum.inl d)) h := by
    by_cases hex : ∃ j, fcR j = d
    · obtain ⟨j, rfl⟩ := hex
      by_cases hgj : I.right.toCellScheme.grade j ≤ m + 1
      · rw [hWle j hgj, hWtR j, hRle j hgj]
      · rw [hWgt j hgj]; exact hAP _
    · have hWd : W d = A d := Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hex ⟨j, hj⟩
      rw [hWd]; exact hAP d
  refine hfinish W hWD hWC hWP fun _ x hx ↦ ?_
  -- the frontier condition: the frontier is the prescribed one, at most every donor top
  have hob : o ∈ I.amalgam.toCellScheme.below (coatC, m + 1) := by
    rw [ho, CellScheme.mem_below, CellScheme.gradedIndex, StageType.scope_faceCell,
      StageType.grade_faceCell]
    exact ⟨(map_subset_map.mpr (subset_univ _)).trans Coatom.univ_map_left.le, hgo⟩
  have hrb : r ∈ I.amalgam.toCellScheme.below (coatC, m + 1) := by
    rw [hr, CellScheme.mem_below, CellScheme.gradedIndex, StageType.scope_faceCell,
      StageType.grade_faceCell]
    exact ⟨(map_subset_map.mpr (subset_univ _)).trans Coatom.univ_map_left.le, hgr⟩
  have hfW : frontier (m + 1) (Sum.inl o) (Sum.inl r) (withCutoff W ⊥) = c := by
    rw [hc_def]
    unfold Label.frontier
    change min (W o) (visibilityReplace (m + 1) (m + 1) (W r)) =
      min (A o) (visibilityReplace (m + 1) (m + 1) (A r))
    rw [hWC o hob, hWC r hrb]
  rw [hfW]
  obtain ⟨t, ht, rfl⟩ := hTR x hx
  have hgt : I.right.toCellScheme.grade t ≤ m + 1 :=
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

/-- **The capped lift from a coatom into the LOW layer at the grade `m + 1` from the LOW step**
(`ProfileTower.Lvl.Good.cappedLift_catS_of_catStep_top`; the profiles with the cutoff `⊥` are
LOW). -/
theorem Lvl.Good.cappedLift_lowS_of_lowStep_top (hL : L.Good) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) (hstep : L.LowStep N T o r x) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_catS_of_catStep_top hx lowPred_withCut_bot hstep

/-- **The capped lift from either coatom into the LOW layer over a good level, from the two
named cases.**  Under the designations of `ProfileTower.Lvl.Good.lowStep_donor` and
`ProfileTower.Lvl.Good.lowStep_private`, the unserved case of the private frontier
(`StageType.LowStepUnserved`) and the tie case of the donor face (`StageType.LowStepTie`) give the
capped lift from either coatom at the grade `m + 1` into `(univ, m + 1)`
(`ProfileTower.Lvl.Good.cappedLift_lowS_of_lowStep`). -/
theorem Lvl.Good.cappedLift_lowS_of_unserved_tie_top (hL : L.Good)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1)
    (hU : StageType.LowStepUnserved (m + 1) I.left (Fin.last m) o' r')
    (hTie : StageType.LowStepTie (m + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ m + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N)
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ m + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ := by
  refine hL.cappedLift_lowS_of_lowStep_top hx ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hL.lowStep_private_top hs htb hTie ho hr hNQ hTR hTtop hLoN
  · rw [Finset.mem_singleton.mp hx']
    exact hL.lowStep_donor_top hs hU ho hr hNQ hTQ hNroot

/-- **The capped lift from either coatom into the LOW layer over a good level, from the tie case
alone**: at the full grade the unserved case holds (`StageType.lowStepUnserved`, `K = k + 1`
included), so `ProfileTower.Lvl.Good.cappedLift_lowS_of_unserved_tie_top` needs only
`StageType.LowStepTie`. -/
theorem Lvl.Good.cappedLift_lowS_of_tie_top (hL : L.Good)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1)
    (hTie : StageType.LowStepTie (m + 1) I.left I.right I.restrictFace_face_left
      I.restrictFace_face_right o' r')
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ m + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N)
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ m + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_lowS_of_unserved_tie_top hs htb
    (StageType.lowStepUnserved I.isLegal_left hs I.restrictFace_face_left) hTie ho hr
    hNQ hTQ hNroot hTR hTtop hLoN hx

/-- **The capped lift from either coatom into the LOW layer over a good level, when the donor has
a top of grade `m + 1`**: the tie case holds (`StageType.lowStepTie_of_top_grade`), so the capped
lift needs only the LOW designations. -/
theorem Lvl.Good.cappedLift_lowS_of_top_top (hL : L.Good)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = m + 1)
    (ho : o = StageType.faceCell I.restrictFace_left o')
    (hr : r = StageType.faceCell I.restrictFace_left r')
    (hNQ : ∀ f ∈ N, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hTQ : ∀ f ∈ T, ∃ d, f = Sum.inl d ∧ d ∈ I.amalgam.toCellScheme.below (coatD, m + 1))
    (hNroot : ∀ i, I.left.toCellScheme.grade i ≤ m + 1 →
      Fin.last m ∉ I.left.toCellScheme.scope i → I.left.label i ≠ ⊤ →
        Sum.inl (StageType.faceCell I.restrictFace_left i) ∈ N)
    (hTR : ∀ f ∈ T, ∃ t, I.right.label t = ⊤ ∧
      f = Sum.inl (StageType.faceCell I.restrictFace_right t))
    (hTtop : ∀ t, I.right.label t = ⊤ →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ T)
    (hLoN : ∀ t, I.right.label t ≠ ⊤ → I.right.toCellScheme.grade t ≤ m + 1 →
      Sum.inl (StageType.faceCell I.restrictFace_right t) ∈ N)
    {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS 𝒞).rows.CappedLift (X := (univ.erase x, m + 1))
      (Y := ((univ : Finset (Fin (m + 2))), m + 1)) ⟨erase_subset _ _, le_rfl⟩ :=
  hL.cappedLift_lowS_of_tie_top hs htb
    (StageType.lowStepTie_of_top_grade (hF := ⟨I.isLegal_left, I.isLegal_right,
      I.restrictFace_face_left, I.restrictFace_face_right, hs, htb⟩) hz hzK) ho hr
    hNQ hTQ hNroot hTR hTtop hLoN hx

end VaughtConjecture.ProfileTower

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-- **The capped lift from either coatom into the LOW layer at the grade `m + 1`, for the LOW
designations of the seed** (as `ProfileTower.Lvl.Good.cappedLift_lowS_seed`, at `g = m`), when
the private context is a source-gap context of grade `m + 1`
with the lost point last and the donor has top grade `m + 1`, attained: the designation hypotheses
of `ProfileTower.Lvl.Good.cappedLift_lowS_of_top` hold for `lowN`, `lowT` and the copies of the
owner and the lost top. -/
theorem Lvl.Good.cappedLift_lowS_seed_top {L : Lvl I m} (hL : L.Good)
    {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = m + 1) {x : Fin (m + 2)}
    (hx : x ∈ (Pts : Finset (Fin (m + 2)))) :
    (L.lowS (lowCat I (m + 1) (lowN I (m + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).rows.CappedLift
      (X := (univ.erase x, m + 1)) (Y := ((univ : Finset (Fin (m + 2))), m + 1))
      ⟨erase_subset _ _, le_rfl⟩ := by
  classical
  refine hL.cappedLift_lowS_of_top_top hs htb hz hzK rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ hx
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

end VaughtConjecture.ProfileTower

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m} {g : ℕ} {L : Lvl I g}
  {A : CProf I → Prop}

local notation "𝒞" => predCat I (g + 1) A

/-- **The good level below the catalogue layer, and the catalogue layer lifting from the two
coatoms at the grade `g + 1`, give a good level**, for `g + 1 ≤ m + 1` (as
`ProfileTower.Lvl.Good.catNext`): the catalogue layer may be the layer of grade `m + 1`. -/
theorem Lvl.Good.catNext_succ (hL : L.Good) (hgm : g + 1 ≤ m + 1)
    (hA0 : ∀ W : Prof I, A (withCut W ⊥))
    (hlift : ∀ x ∈ (Pts : Finset (Fin (m + 2))),
      (L.catS 𝒞).rows.CappedLift (X := (univ.erase x, g + 1))
        (Y := ((univ : Finset (Fin (m + 2))), g + 1)) ⟨erase_subset _ _, le_rfl⟩) :
    (L.catNext A).Good := by
  have hCsub : ∀ P ∈ 𝒞, (∀ f, P f ∈ codeGrid (g + 1) (bound I)) ∧
      IsCutLawful I (g + 1) (camal P) := fun P hP ↦ ⟨(mem_predCat.mp hP).1, (mem_predCat.mp hP).2.1⟩
  have hemb := Scheme.isLowerEmbedding_castAdd (S := L.S) (g + 1) (𝒞).card
    (fun i ↦ L.Φcat 𝒞 ((𝒞).equivFin.symm i).1) L.not_le
  refine
    { lowerEmb := hemb.comp hL.lowerEmb
      scope_embed := fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (hL.scope_embed d)
      comap_rows := ?_
      mem_range := ?_
      faces := hL.faces
      wf := Scheme.isWellFormed_appendFullCells (M := (𝒞).card)
        (r := fun i ↦ L.Φcat 𝒞 ((𝒞).equivFin.symm i).1) (h := L.not_le) hL.wf (by omega)
        (by omega)
      coded := Scheme.isCoded_appendFullCells (h := L.not_le) hL.coded fun i d ↦
        lt_omega0_sq_of_mem_codeGrid (hL.Φcat_mem_codeGrid (hCsub _ ((𝒞).equivFin.symm i).2).1 d)
      consistent := hL.catS_consistent hCsub
      lawful := fun P hP ↦ ?_
      mem := fun P hP z ↦ ?_
      literal := fun P d ↦ ?_
      capAgree := fun P P' hP h hh hs hag z ↦ ?_
      readable := fun Q hQ hQB z ↦ ?_
      lift := fun x hx j hj ↦ ?_
      complete := fun j hj0 hj ↦ ?_ }
  · have h := Rows.comap_comap (L.catS 𝒞).rows hemb hL.lowerEmb
    rw [Scheme.comap_rows_castAdd, hL.comap_rows] at h
    exact h.symm
  · intro z hz
    induction z using Fin.addCases with
    | right i => exact absurd (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ i) hz
    | left e =>
      have hz' : L.S.toCellScheme.scope e ≠ univ := by
        have := (Scheme.appendFullCellsScheme_scope_castAdd L.S (g + 1) (𝒞).card e)
        exact fun h ↦ hz (this.trans h)
      obtain ⟨d, rfl⟩ := hL.mem_range e hz'
      exact ⟨d, rfl⟩
  · -- lawful
    have hQ := withCut_code_mem_predCat hA0 hP
    have h := (hL.isLawfulBelow_Φcat hQ (hCsub _ hQ).1 (hCsub _ hQ).2).map_of_apply_eq_bot
      (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := hat I (g + 1) P) (B := bound I) (K := g + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    refine (Rows.isLawfulBelow_congr (R := (L.catS 𝒞).rows)
      (w := fun z ↦ upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (L.Φcat 𝒞 (withCut (code (g + 1) P) ⊥) z)) (w' := L.catσ A P) fun z hz ↦ ?_).mp h
    exact (L.catσ_of_le hz.2).symm
  · -- mem
    change L.catσ A P z ∈ _
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz]
      exact upperDecoderAt_mem_codeGrid_of_mem (by omega) (hat_mem_codeGrid hP)
        (hL.Φcat_mem_codeGrid (withCut_code_mem_codeGrid _) z)
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz]
      exact hP d
  · -- literal
    change L.catσ A P (Fin.castAdd _ (L.embed d)) = P d
    by_cases hd : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade
        (Fin.castAdd _ (L.embed d)) ≤ g + 1
    · rw [L.catσ_of_le hd, Lvl.Φcat_castAdd, hL.literal]
      change upperDecoderAt (g + 1) (g + 2) (bound I) (hat I (g + 1) P)
        (code (g + 1) P d) = P d
      rw [upperDecoderAt_orbitCode, hat_of_le]
      rw [Scheme.appendFullCellsScheme_grade_castAdd, hL.lowerEmb.grade_eq] at hd
      exact hd
    · exact hL.catσ_old_of_lt hd
  · -- capAgree
    change min (L.catσ A P z) h = min (L.catσ A P' z) h
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz, L.catσ_of_le hz]
      refine min_upperDecoderAt_comp_eq (k := g + 1) (K := g + 2) (by omega) hh hs
        (fun d ↦ le_gridPoint_of_mem_codeGrid (hat_mem_codeGrid hP d)) (min_hat_eq hag)
        (fun c ↦ L.Φcat 𝒞 (withCut c ⊥)) (fun c c' hc hc' Γ hΓv hΓs hcc z ↦ ?_) z
      have hcB (d : Fin I.amalgam.card) : c d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc d)
      have hcB' (d : Fin I.amalgam.card) : c' d ∈ codeGrid (g + 1) (bound I) :=
        codeGrid_mono (by simp only [Fintype.card_fin, bound]; omega) (hc' d)
      induction z using Fin.addCases with
      | left e =>
        rw [Lvl.Φcat_castAdd, Lvl.Φcat_castAdd]
        exact hL.capAgree c c' hcB Γ hΓv hΓs hcc e
      | right i =>
        rw [Lvl.Φcat_natAdd, Lvl.Φcat_natAdd]
        refine min_agreementHeight_eq_of_isShort hΓv hΓs (fun f ↦ ?_) (fun f ↦ ?_) _
        · rcases f with d | z
          · exact ⟨hcB d, hcB' d⟩
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        · rcases f with d | z
          · exact hcc d
          · rfl
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz, hL.catσ_old_of_lt hz]
      exact hag d
  · -- readable
    change IsReadableAt (g + 1 + 1) Q (L.catσ A Q z)
    by_cases hz : (L.S.appendFullCellsScheme (g + 1) (𝒞).card).grade z ≤ g + 1
    · rw [L.catσ_of_le hz]
      refine isReadableAt_upperDecoderAt_of_mem hQ (by omega) (hat_mem_codeGrid hQB)
        (fun d ↦ ?_) (hL.Φcat_mem_codeGrid (withCut_code_mem_codeGrid _) z)
      by_cases hd : I.amalgam.toCellScheme.grade d ≤ g + 1
      · rw [hat_of_le hd]; exact isReadableAt_apply Q d
      · rw [hat_of_lt (_root_.not_le.mp hd)]; exact .inl rfl
    · obtain ⟨d, rfl⟩ := hL.exists_old_of_lt_cat hz
      rw [hL.catσ_old_of_lt hz]
      exact isReadableAt_apply Q d
  · -- lift
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (L.cappedLift_catS_iff _ fun h ↦ absurd h.2 (by simp only; omega)).mpr
        (hL.lift x hx j (by omega))
    · exact hlift x hx
  · -- complete
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨e, he⟩ := hL.complete j hj0 (by omega)
      exact ⟨Fin.castAdd _ e, (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).trans he⟩
    · obtain ⟨i₀, -⟩ := exists_equivFin_eq (C := 𝒞) (bot_mem_predCat (hA0 (fun _ ↦ ⊥) |> fun h ↦
        by convert h using 1; funext f; rcases f with d | z <;> rfl))
      exact ⟨Fin.natAdd _ i₀, Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i₀⟩

/-- **The LOW layer at the grade `m + 1` is a good level**, for the LOW designations of the seed,
when the private context is a source-gap context of grade `m + 1` with the lost point last and the
donor has top grade `m + 1`, attained (`ProfileTower.Lvl.Good.catNext_succ`,
`ProfileTower.Lvl.Good.cappedLift_lowS_seed_top`). -/
theorem Lvl.Good.lowNext_top {L : Lvl I m} (hL : L.Good) {o' r' : Fin I.left.card}
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o' r')
    (htb : I.right.topGrade ≤ m + 1) {z : Fin I.right.card} (hz : I.right.label z = ⊤)
    (hzK : I.right.toCellScheme.grade z = m + 1) :
    (L.catNext (lowPred (m + 1) (lowN I (m + 1)) (lowT I)
      (StageType.faceCell I.restrictFace_left o')
      (StageType.faceCell I.restrictFace_left r'))).Good :=
  hL.catNext_succ le_rfl lowPred_withCut_bot fun _ hx ↦
    hL.cappedLift_lowS_seed_top hs htb hz hzK hx

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.LowFullGradeDisplay
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowFullGradeStep
-- import VaughtConjecture.Continuation.LowDisplayActual

/-!
# LOW displays at the full grade `K = k + 1`

Roadmap, Layer 3 ((R2), the LOW construction at the grade `K = k + 1`).

At a LOW family on `k + 1` points with `K = k + 1`, the owner is the cell of full scope and full
grade of the private context, and the seed `I` of the family lives on `k + 2` points.  The LOW
layer is the catalogue layer at the grade `k + 1` over the good level at the grade `k`
(`ProfileTower.Lvl.Good.lowNext_top`), and it is itself the top layer below the apex: no canonical
level and no field layer is placed above it.

* **The completion from a good level at the grade `m + 1`**
  (`ProfileTower.Lvl.Good.completionSucc`): a good level at the grade `m + 1` on `m + 2` points is
  legal below the full grade (`ProfileTower.Lvl.Good.isLegalBelowFullGrade_succ`: its lifts from
  the coatoms reach every grade up to `m + 1`, and off the full face the lifts are those of the
  amalgam), and with a lawful labelling extending the glued labels it is a completion below the
  full grade.
* **The reading at the top** (`ProfileTower.exists_isLowLayer_top`): the labels are the decoded
  row of the controller of the actual profile (`ProfileTower.sepHi`), reduced to the stage.  Every
  cell lies below that controller, so no condition on labels above `K` arises (there are no grades
  above `K` below the apex); the controller reads itself at the ceiling of the grid, `⊤`, and the
  controller of its partner (`ProfileTower.sepLo`) below the stage.  The display (the apex added)
  is legal, has literal faces, and carries a LOW layer with this separator
  (`ProfileTower.isLowLayer_of_isGradePrefix`).
* **The route** is `StageType.hasLowLayersOn_fullGradeAll` and
  `StageType.hasLowDisplaysOn_fullGradeAll` (`VaughtConjecture.Continuation.LowFullGradeAll`), for
  every LOW family with `K = k + 1`, with no condition on labels.  The earlier route on the class
  with a donor top of grade `K` (`StageType.hasLowDisplaysOn_fullGrade`) remains on the research
  branch `research/port-low-padded`.

## References

The LOW layer is the step of [AFK26] at the owner's grade; generalized saturation and the display
are those of [Kni26, §4.3].
-/

universe u

namespace VaughtConjecture.ProfileTower

open Finset Label CellScheme StageType

variable {α : Ordinal.{u}} {m : ℕ} {I : Seed.{u} α m}

/-! ### The completion from a good level at the grade `m + 1` -/

section Completion

variable {N : Lvl I (m + 1)}

/-- Every cell of a good level at the grade `m + 1` has grade below `m + 2`. -/
theorem Lvl.Good.grade_lt_succ (hN : N.Good) (z : Fin N.S.card) :
    N.S.toCellScheme.grade z < m + 2 := by
  rcases N.inv z with h | h
  · omega
  · obtain ⟨d, rfl⟩ := hN.mem_range z h
    rw [hN.lowerEmb.grade_eq]
    exact I.grade_lt d

/-- **A good level at the grade `m + 1` is legal below the full grade**: well formed, coded and
consistent by goodness; bountiful (`CellScheme.Rows.isBountiful_of_coatoms`), the lifts from the
coatoms into the full face at every grade up to `m + 1` being those of the level and the other
lifts those of the amalgam; complete below `m + 2`. -/
theorem Lvl.Good.isLegalBelowFullGrade_succ (hN : N.Good) : N.S.IsLegalBelowFullGrade where
  isWellFormed := hN.wf
  isCoded := hN.coded
  isConsistent := hN.consistent
  isBountiful := by
    have hfull {x : Fin (m + 2)} (hx : x ∈ (Pts : Finset (Fin (m + 2))))
        (j : ℕ) (hj : j ≤ #(univ.erase x)) :
        N.S.rows.CappedLift (X := (univ.erase x, j)) (Y := ((univ : Finset (Fin (m + 2))), j))
          ⟨erase_subset _ _, le_rfl⟩ := by
      rw [Seed.card_erase] at hj
      exact hN.lift x hx j hj
    have hfaces : N.S.toCellScheme.faces = I.amalgam.toCellScheme.faces := hN.faces
    have hgf : N.S.toCellScheme.gradedFaces = I.amalgam.toCellScheme.gradedFaces := by
      unfold CellScheme.gradedFaces
      rw [hfaces]
    exact Rows.isBountiful_of_coatoms (A := univ) (a := Fin.last (m + 1))
      (b := Fin.castSucc (Fin.last m)) (mem_univ _) (mem_univ _)
      (fun B hB hne ↦ I.subset_or_subset B (hfaces ▸ hB) hne)
      (hfaces ▸ I.erase_last_mem_faces)
      (hfaces ▸ I.erase_castSucc_mem_faces)
      (fun X Y hX hY h hYne ↦ hN.cappedLift_old (hgf ▸ hX) (hgf ▸ hY) hYne h)
      (hfull (by simp)) (hfull (by simp))
  grade_lt := hN.grade_lt_succ
  exists_gradedIndex_eq X hX hX2 := by
    obtain ⟨B, j⟩ := X
    by_cases hB : B = univ
    · subst hB
      exact hN.complete j hX.2.1 (by simp only at hX2; omega)
    · have hfaces : N.S.toCellScheme.faces = I.amalgam.toCellScheme.faces := hN.faces
      obtain ⟨d, hd⟩ := I.exists_gradedIndex_eq (B, j) ⟨hfaces ▸ hX.1, hX.2⟩ hB
      exact ⟨N.embed d, (hN.gradedIndex_embed d).trans hd⟩

/-- **The completion below the full grade from a good level at the grade `m + 1`** and a lawful
labelling extending the glued labels: the level itself, with no layer above it. -/
noncomputable def Lvl.Good.completionSucc (hN : N.Good) {q : Fin N.S.card → Label.{u}}
    (hq : N.S.rows.IsLawful q) (hqe : ∀ d, q (N.embed d) = I.amalgam.label d) :
    CompletionBelowFullGrade I where
  scheme := N.S
  embed := N.embed
  isLowerEmbedding := hN.lowerEmb
  scope_embed := hN.scope_embed
  comap_rows := hN.comap_rows
  mem_range_embed := hN.mem_range
  faces_eq := hN.faces
  isLegalBelowFullGrade := hN.isLegalBelowFullGrade_succ
  label := q
  isLawful := hq
  label_embed := hqe

end Completion

/-! ### The reading at the top -/

section Top

variable {o r : Fin I.left.card} {L : Lvl I m}

local notation "𝒜" => lowPred (m + 1) (lowN I (m + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

local notation "𝒞" => lowCat I (m + 1) (lowN I (m + 1)) (lowT I)
  (StageType.faceCell I.restrictFace_left o) (StageType.faceCell I.restrictFace_left r)

/-- **The actual profile and its partner agree up to the cutoff cut** at the grade `m + 1`
(`ProfileTower.agreementHeight_sepHi_sepLo_eq_cutoffCut` at `g = m`). -/
theorem agreementHeight_sepHi_sepLo_top
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o r) :
    agreementHeight (grid (m + 1) (bound I)) (sepHi I m) (sepLo I m) =
      cutoffCut (m + 1) (lowNAll I) (sepHi I m) :=
  agreementHeight_sepHi_sepLo_eq_cutoffCut hs

/-- **The LOW layer at the top of a legal display**: at a stage that is zero or a limit, for the
seed of a LOW family at `K = m + 1` (the private context a source-gap context of grade `m + 1` with
the lost point last, the donor of top grade at most `m + 1`), over a good level at the grade `m`
whose LOW layer is a good level (`ProfileTower.Lvl.Good.lowNext_top`), the decoded row of the
controller of the actual profile, reduced to the stage, completes the LOW layer to a legal display
with literal faces, carrying a LOW layer whose separator is labelled by a proper label and by
`⊤`. -/
theorem exists_isLowLayer_top (hα : Order.IsSuccPrelimit α) (hL : L.Good)
    (hs : I.left.IsSourceGapContextAt (m + 1) Fin.castSuccEmb (Fin.last m) o r)
    (htb : I.right.topGrade ≤ m + 1) (hN : (L.catNext 𝒜).Good) :
    ∃ (D : StageType.{u} α (m + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some I.left)
      (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some I.right)
      (G : Finset Label.{u}) (entry : Fin D.card → LowField D → Label.{u})
      (s : LowField D → Label.{u}) (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧
        D.label hi = ⊤ ∧ IsLowLayer (m + 1) h₁ h₂ o r G entry s lo hi := by
  classical
  obtain ⟨ihi, hihi⟩ := exists_equivFin_eq (sepHi_mem (o := o) (r := r) hs htb)
  obtain ⟨ilo, hilo⟩ := exists_equivFin_eq (sepLo_mem (o := o) (r := r) hs htb)
  set u : Fin (L.catS 𝒞).card := Fin.natAdd L.S.card ihi with hu_def
  have hu : (L.catS 𝒞).toCellScheme.gradedIndex u = ((univ : Finset (Fin (m + 2))), m + 1) :=
    Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _
  have hall (z : Fin (L.catS 𝒞).card) :
      z ∈ (L.catS 𝒞).toCellScheme.below ((univ : Finset (Fin (m + 2))), m + 1) :=
    ⟨subset_univ _, Nat.lt_succ_iff.mp (hN.grade_lt_succ z)⟩
  -- the decoded row of the controller of the actual profile
  have hK : (L.catS 𝒞).rows.IsLawfulBelow ((univ : Finset (Fin (m + 2))), m + 1)
      (fun d ↦ sepDecoder I m ((L.catS 𝒞).rowAt u d)) :=
    (Scheme.isLawfulBelow_rowAt hN.consistent hu).map_of_apply_eq_bot (fun z ↦ z.2.2)
      isWitness_sepDecoder fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot
  have hq₀ : (L.catS 𝒞).rows.IsLawful fun d ↦ sepDecoder I m ((L.catS 𝒞).rowAt u d) :=
    hK.isLawful hall
  set q : Fin (L.catS 𝒞).card → Label.{u} :=
    fun d ↦ Label.reduce α (sepDecoder I m ((L.catS 𝒞).rowAt u d)) with hq_def
  have hq : (L.catS 𝒞).rows.IsLawful q := hq₀.reduce hα
  have hqα (d : Fin (L.catS 𝒞).card) : AtStage α (q d) := atStage_reduce α _
  -- the old cells read the glued labels
  have hold (d : Fin I.amalgam.card) :
      sepDecoder I m ((L.catS 𝒞).rowAt u (Fin.castAdd _ (L.embed d))) = I.amalgam.label d := by
    have hd : I.amalgam.toCellScheme.grade d ≤ m + 1 := Nat.lt_succ_iff.mp (I.grade_lt d)
    rw [hu_def, rowAt_catS_natAdd_castAdd ihi (by rw [hL.lowerEmb.grade_eq]; exact hd),
      hL.literal, hihi]
    change upperDecoderAt (m + 1) (m + 2) (bound I) (hat I (m + 1) I.amalgam.label)
      (orbitCode (m + 1) (hat I (m + 1) I.amalgam.label) d) = _
    rw [upperDecoderAt_orbitCode, hat_of_le hd]
  have hqe (d : Fin I.amalgam.card) : q ((L.catNext 𝒜).embed d) = I.amalgam.label d := by
    change Label.reduce α (sepDecoder I m ((L.catS 𝒞).rowAt u (Fin.castAdd _ (L.embed d)))) = _
    rw [hold d, (I.amalgam.atStage d).reduce_eq]
  set F := hN.completionSucc (q := q) hq hqe with hF_def
  have hqF : F.scheme.rows.IsLawful q := hq
  -- the separator
  have hlo : q (Fin.natAdd L.S.card ilo) ≠ ⊤ := by
    change Label.reduce α (sepDecoder I m ((L.catS 𝒞).rowAt u (Fin.natAdd _ ilo))) ≠ ⊤
    rw [hu_def, rowAt_catS_natAdd_natAdd (L := L) ihi ilo, hihi, hilo,
      agreementHeight_sepHi_sepLo_top hs, reduce_of_lt (sepDecoder_cutoffCut_lt hα)]
    exact ne_top_of_lt (sepDecoder_cutoffCut_lt hα)
  have hhi : q (Fin.natAdd L.S.card ihi) = ⊤ := by
    change Label.reduce α (sepDecoder I m ((L.catS 𝒞).rowAt u (Fin.natAdd _ ihi))) = ⊤
    rw [hu_def, rowAt_catS_natAdd_natAdd (L := L) ihi ihi, hihi,
      agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx),
      sepDecoder_ceiling hs, reduce_top]
  have hP := F.isGradePrefix_display hqF hqα (K := m + 1) (by omega)
  refine ⟨F.display hqF hqα, F.restrictFace_left_display hqe, F.restrictFace_right_display hqe,
    _, _, _, _, _, F.isLegal_display hqF hqα, ?_, ?_,
    isLowLayer_of_isGradePrefix (o := o) (r := r) (ilo := ilo) (ihi := ihi) hL
      (ψ := Fin.castSucc) (show Scheme.IsGradePrefix (L.catS 𝒞) (F.display hqF hqα).toScheme
        Fin.castSucc (m + 1) from hP) _ _
      (fun i ↦ F.faceCell_display Coatom.univ_map_left_ne _ I.restrictFace_left i)
      (fun i ↦ F.faceCell_display Coatom.univ_map_right_ne _ I.restrictFace_right i)
      (by rw [hilo, hihi]; rfl) (by rw [hihi]; exact cutoffCut_sepHi_mem)
      (by rw [hihi]; exact cutoffCut_sepHi_lt hs)⟩
  · exact fun h' ↦ hlo ((F.display_label_castSucc hqF hqα _).symm.trans h')
  · exact (F.display_label_castSucc hqF hqα _).trans hhi

end Top

end VaughtConjecture.ProfileTower

end

-- VaughtConjecture.Continuation.MarkedCarrier
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.ExactReceiving
-- import VaughtConjecture.Extension.PrescribedFullRows
-- import VaughtConjecture.Stage.MarkedCap

/-!
# Marked carriers: determination over a marked-cap context with reference cells

Roadmap, Layer 3 ((R3) of the table of 3.4: the hollow context with its private cap, marker and
reference cells; determination) and 3.4 (prescribed rows at the cells of full scope).

**The marked-carrier context** (`StageType.IsMarkedCarrierContextAt`, defined in this repository).
A marked-cap context (`StageType.IsMarkedCapContext`, top cap `c` of grade `N > n + 1`, marker `r`,
and the row inequality at the root) together with a **reference cell** at the threshold `N`
(`StageType.IsReferenceAt`) for every proper label of a new cell of the donor `d`: a cell of grade
at most `N` labelled `μ + kz` with `kz < N`, the donor label being `μ + i` with `i ≤ N`.

**The marked prescription** (`StageType.markedPrescription`).  At the grade `N`, a cell of full
scope reads every new cell of `d` labelled `⊤` at least as the marker, and every new cell with a
proper label in one block with a reference cell; it asks nothing of the new cells labelled `⊥`.

**A marked carrier determines the donor** (`StageType.isDeterminedWithin_of_isPrescribedExtension`,
compiled in this repository (theorem named)).  A prescribed extension `D` for the marked
prescription over `t'` carrying `d` determines `d` over `t'` along `h` within the bottom-pattern
family of `D` (the clause of a model that prescribes where a realized coface is `⊥`, [Kni26,
Definition 3.2.1, clause 4(a)ii]): the bottom pattern fixes the new cells labelled `⊥`; availability
from the top cap gives a cell of graded index `(univ, N)` labelled `⊤`, and its row forces the
other new cells (`CellScheme.Rows.IsLawful.eq_top_of_row_le` for the tops, with no condition on
the grade of the marker; the reading of a reference cell for the proper labels).  A reading of a
new cell as `⊥` is avoided on purpose: by bountifulness it would force `⊥` in every extension of
every lawful labelling of `t'` whose cap is not `⊥`.

**Marked carriers** (`StageType.HasMarkedCarriers`, a named hypothesis on stage types; open): a
prescribed extension for the marked prescription exists over every legal marked-carrier context
and legal donor.  It follows from `StageType.HasPrescribedFullRows` (open) and the compatibility
of the marked prescriptions (`StageType.HasCompatibleMarkedPrescriptions`, open)
(`StageType.HasPrescribedFullRows.hasMarkedCarriers`), and it implies that compatibility
(`StageType.HasMarkedCarriers.hasCompatibleMarkedPrescriptions`).  No implication from
`StageType.HasApexCoatomExtensions` or `StageType.HasCoatomExtensions` is compiled.  Under it,
determination within the bottom-pattern family of a coface holds over marked-carrier contexts
(`StageType.HasMarkedCarriers.exists_coface_isDeterminedWithin`).

**The cutoff form** (`StageType.topMarkedPrescription`,
`StageType.isDeterminedWithin_receivingFamily_of_isPrescribedExtension`, compiled in this
repository (theorem named)).  The top-marked prescription asks only that the cells of graded index
`(univ, N)` read the new tops of `d` at least as the marker.  A prescribed extension for it
determines `d` within its receiving family at a cutoff above its labels other than `⊤`: the
cutoff keeps those labels, and the reading makes the new tops `⊤`.  No reference cell is needed.
**Top-marked carriers** (`StageType.HasTopMarkedCarriers`, a named hypothesis on stage types;
open) ask a prescribed extension for it over every legal marked-cap context; they follow from
`StageType.HasPrescribedFullRows` and `StageType.HasCompatibleTopMarkedPrescriptions` and imply
the latter.  Where the donor has no new top (or, for marked carriers, all its new cells are `⊥`)
the prescription is empty and the exact pinned extension is a carrier, under the coatom extension
property (`StageType.HasCoatomExtensions.exists_isPrescribedExtension_topMarkedPrescription`,
`StageType.HasCoatomExtensions.exists_isPrescribedExtension_markedPrescription`).

**Compatibility, argued.**  By bountifulness every lawful labelling of the context extends to a
carrier, so a prescription constrains every lawful labelling, not only the labels.  For the
readings of the new tops this is consistent with ties of a new top below a top of the root: at a
lawful labelling with the cap and the marker `⊤`, every cell read by the cap at least as the marker
is `⊤` (`CellScheme.Rows.IsLawful.eq_top_of_row_le` with the cap as reading cell), the tops of the
root among them.  The compatibility of either prescription is not proved here.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u v

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

/-! ### A cell read at least as a top under a top is a top -/

namespace StageType

variable {α : Ordinal.{u}} {k n : ℕ}

/-! ### The marked-carrier context and the marked prescription -/

/-- A **reference cell** at the threshold `N` for a label `o`: a cell `z` of grade at most `N`
labelled `μ + kz` with `μ` zero or a limit and `kz < N`, such that `o = μ + i` with `i ≤ N`.  The
label `o` is then the visibility replacement at the threshold `N` of the label of `z`. -/
def IsReferenceAt (t' : StageType.{u} α k) (N : ℕ) (o : Label.{u}) (z : Fin t'.card) : Prop :=
  t'.toCellScheme.grade z ≤ N ∧ ∃ (μ : Ordinal.{u}) (kz i : ℕ), Order.IsSuccPrelimit μ ∧
    t'.label z = ((μ + kz : Ordinal.{u}) : Label.{u}) ∧ kz < N ∧
    o = ((μ + i : Ordinal.{u}) : Label.{u}) ∧ i ≤ N

/-- A stage type `t'` on `k` points is a **marked-carrier context** along `h : Fin n ↪ Fin k` for
a donor `d` on `n + 1` points, with top cap `c` and marker `r`: `t'` is a marked-cap context
along `h` with these cells (`StageType.IsMarkedCapContext`), and every label of a new cell of `d`
(a cell whose scope contains the new point) other than `⊥` and `⊤` has a reference cell in `t'`
at the threshold `N`, the grade of `c`. -/
def IsMarkedCarrierContextAt (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) (c r : Fin t'.card) : Prop :=
  t'.IsTopCap c ∧ t'.IsMarker c r ∧ n + 1 < t'.toCellScheme.grade c ∧
    (∀ a ∈ t'.visibleCells h, t'.label a = ⊤ →
      visibilityReplace (t'.toCellScheme.grade c) (n + 1) (t'.rowAt c r) ≤ t'.rowAt c a) ∧
    ∀ j : Fin d.card, Fin.last n ∈ d.toCellScheme.scope j → d.label j ≠ ⊥ → d.label j ≠ ⊤ →
      ∃ z, t'.IsReferenceAt (t'.toCellScheme.grade c) (d.label j) z

/-- A **marked-carrier context**: a marked-carrier context with some top cap and marker. -/
def IsMarkedCarrierContext (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) : Prop :=
  ∃ c r, t'.IsMarkedCarrierContextAt h d c r

/-- A marked-carrier context is a marked-cap context. -/
theorem IsMarkedCarrierContext.isMarkedCapContext {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} (ht : t'.IsMarkedCarrierContext h d) :
    t'.IsMarkedCapContext h :=
  let ⟨c, r, hc, hr, hn, ha, _⟩ := ht
  ⟨c, r, hc, hr, hn, ha⟩

/-- The **marked prescription** with top cap `c` and marker `r`: at the grade `N` of `c`, a cell
of full scope reads every new cell of `d` labelled `⊤` at least as `r`, and every new cell with a
proper label `μ + i` in one block with a reference cell labelled `μ + kz` (`kz < N`, `i ≤ N`,
grade at most `N`), at `ω * ν + kz` and `ω * ν + i`.  It asks nothing of the new cells labelled
`⊥` (the bottom pattern fixes them) and nothing at the other grades. -/
def markedPrescription (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1)) (c r : Fin t'.card) :
    FullRowPrescription t' d :=
  fun g ρ _ ↦ g = t'.toCellScheme.grade c →
    ∀ j : Fin d.card, Fin.last n ∈ d.toCellScheme.scope j →
      (d.label j = ⊤ → ρ (.inl r) ≤ ρ (.inr j)) ∧
      (d.label j ≠ ⊥ → d.label j ≠ ⊤ → ∃ (z : Fin t'.card) (μ ν : Ordinal.{u}) (kz i : ℕ),
        Order.IsSuccPrelimit μ ∧ t'.toCellScheme.grade z ≤ g ∧
        t'.label z = ((μ + kz : Ordinal.{u}) : Label.{u}) ∧ kz < g ∧
        d.label j = ((μ + i : Ordinal.{u}) : Label.{u}) ∧ i ≤ g ∧
        ρ (.inl z) = ((ω * ν + kz : Ordinal.{u}) : Label.{u}) ∧
        ρ (.inr j) = ((ω * ν + i : Ordinal.{u}) : Label.{u}))

/-! ### Determination by a marked carrier -/

/-- **A marked carrier determines the donor.**  Let `t'` restrict along `h` to `t`, let `d` be a
one-point coface of `t`, let `c` be a top cap of `t'` of grade `N ≥ n + 1`, and `r` a cell of `t'`
labelled `⊤`.  If `D` is a prescribed extension for the marked prescription over `t'` carrying
`d` (a legal one-point extension of `t'` with face `d` along `extendByLast h` whose cells of
graded index `(univ, N)` read the new cells of `d` as prescribed), then `d` is determined over
`t'` along `h` within the bottom-pattern family of `D` (the stage types on the scheme of `D` that
are `⊥` exactly where `D` is, at the cells of grade at most `k`).

Let `q` be such a stage type with face `t'` along the first points.  The cells of the root keep
their labels, and the new cells labelled `⊥` in `d` are `⊥` in `q` (the bottom pattern).  The top
cap of `t'` is labelled `⊤` in `q`, so by availability some cell `u` of graded index `(univ, N)` is
labelled `⊤`, and its row reads the other new cells of `d` as prescribed: a new cell labelled `⊤`
in `d` is read at least as `r`, hence is `⊤` (`CellScheme.Rows.IsLawful.eq_top_of_row_le`); one
with a proper label is read in one block with its reference cell, under the top cap, hence has the
prescribed label (`CellScheme.Rows.IsLawful.label_eq_of_reading`).  No reading forces `⊥`: a
reading of a cell as `⊥` would force `⊥` in every extension of every lawful labelling of `t'` with
a cap not `⊥` (bountifulness), while the bottom pattern concerns the realized member only. -/
theorem isDeterminedWithin_of_isPrescribedExtension {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {t : StageType.{u} α n} {d : StageType.{u} α (n + 1)} {c r : Fin t'.card}
    (ht : restrictFace h t' = some t) (hd : restrictFace Fin.castSuccEmb d = some t)
    (hc : t'.IsTopCap c) (hr : t'.label r = ⊤) (hn : n + 1 ≤ t'.toCellScheme.grade c)
    {D : StageType.{u} α (k + 1)}
    (hD : IsPrescribedExtension t' h d (markedPrescription t' d c r) D) :
    IsDeterminedWithin (bottomPatternFamily D.toScheme D.label) t' h d := by
  obtain ⟨hDl, h₁, h₂, he₁, he₂, hS⟩ := hD
  rintro ⟨S, ℓ, hw, hcod, hl, hat⟩ ⟨hq, hpat⟩ hq₁
  -- the stage type `q` has the scheme of `D`
  change S = D.toScheme at hq
  subst hq
  set q : StageType.{u} α (k + 1) := ⟨D.toScheme, ℓ, hw, hcod, hl, hat⟩ with hqdef
  set N := t'.toCellScheme.grade c
  -- the cells of `t'` keep their labels in `q`
  have hold (z : Fin t'.card) : ℓ (faceCell h₁ z) = t'.label z := label_faceCell hq₁ z
  obtain ⟨hf₂, -⟩ := (restrictFace_eq_some_iff D (extendByLast h)).mp h₂
  have hf₂' : univ.map (extendByLast h) ∈ q.toCellScheme.faces := hf₂
  -- the labels of `q` at the cells of the donor face
  have hlab (j : Fin d.card) : ℓ (faceCell h₂ j) = d.label j := by
    by_cases hj : Fin.last n ∈ d.toCellScheme.scope j
    · -- a new cell: read by a cell of graded index `(univ, N)` labelled `⊤`
      have hNk : N ≤ k := t'.grade_le c
      have hpos : 0 < N := (Nat.succ_pos n).trans_le hn
      obtain ⟨u₀, hu₀⟩ := hDl.isComplete ((univ : Finset (Fin (k + 1))), N)
        ⟨D.univ_mem_faces, hpos, by simpa using hNk.trans (Nat.le_succ k)⟩
      have hc' : D.toCellScheme.grade (faceCell h₁ c) = N := grade_faceCell h₁ c
      have hsu₀ : D.toCellScheme.scope u₀ = univ := congrArg Prod.fst hu₀
      obtain ⟨u, hu, hcu⟩ := hl.availability (faceCell h₁ c) u₀
        (by rw [hsu₀]; exact subset_univ _) (hc'.trans (congrArg Prod.snd hu₀).symm)
      have hu' : D.toCellScheme.gradedIndex u = ((univ : Finset (Fin (k + 1))), N) := hu.trans hu₀
      have hℓu : ℓ u = ⊤ := by
        have h' : ℓ (faceCell h₁ c) ≤ ℓ u := hcu
        rw [hold, hc.2.1] at h'
        exact top_le_iff.mp h'
      have hbelow (y : Fin D.card) (hy : D.toCellScheme.grade y ≤ N) :
          y ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) := by
        rw [CellScheme.mem_below, hu']
        exact Prod.mk_le_mk.mpr ⟨subset_univ _, hy⟩
      have hx : faceCell h₂ j ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
        hbelow _ ((grade_faceCell h₂ j).trans_le ((d.grade_le j).trans hn))
      obtain ⟨htop, hprop⟩ := hS u N hu' rfl j hj
      -- the readings of the known cells are entries of the row of `u`
      have hread (y : Fin D.card) (hy : y ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u)) :
          D.rowAt u y = D.rows.row u ⟨y, hy⟩ := Scheme.rowAt_of_mem hy
      by_cases hjt : d.label j = ⊤
      · have hs : faceCell h₁ r ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
          hbelow _ ((grade_faceCell h₁ r).trans_le (hc.2.2 r hr))
        have hrow := htop hjt
        -- the readings are those of the cells of `D` at `r` and at `j`
        change D.rowAt u (faceCell h₁ r) ≤ D.rowAt u (faceCell h₂ j) at hrow
        rw [hread _ hs, hread _ hx] at hrow
        rw [hjt]
        exact hl.eq_top_of_row_le hs hx hℓu ((hold r).trans hr) hrow
      by_cases hjb : d.label j = ⊥
      · -- the bottom pattern of `D` at the cell of `j`, of grade at most `k`
        have hgx : D.toCellScheme.grade (faceCell h₂ j) ≤ k :=
          (grade_faceCell h₂ j).trans_le (((d.grade_le j).trans hn).trans hNk)
        rw [hjb]
        set x : Fin D.card := faceCell h₂ j
        exact (hpat x x rfl hgx).mpr ((label_faceCell h₂ j).trans hjb)
      obtain ⟨z, μ, ν, kz, i, hμ, hzN, hz, hkz, hdj, hiN, hρz, hρj⟩ := hprop hjb hjt
      have ha : faceCell h₁ z ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
        hbelow _ ((grade_faceCell h₁ z).trans_le hzN)
      have hb : faceCell h₁ c ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
        hbelow _ hc'.le
      -- the readings are those of the cells of `D` at `z` and at `j`
      change D.rowAt u (faceCell h₁ z) = _ at hρz
      change D.rowAt u (faceCell h₂ j) = _ at hρj
      rw [hread _ ha] at hρz
      rw [hread _ hx] at hρj
      have hcap : ℓ (faceCell h₁ c) = ⊤ := (hold c).trans hc.2.1
      rw [hdj]
      refine hl.label_eq_of_reading ha hb hx hμ ?_ (hc'.symm ▸ hkz) (hc'.symm ▸ hiN) ?_ hρz hρj
        ((hold z).trans hz) hcu (hcap ▸ WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
        (hcap ▸ WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      · rw [grade_faceCell, hc']
        exact hzN
      · rw [grade_faceCell, hc']
        exact (d.grade_le j).trans hn
    · -- a cell of the root: its label is that of `t'`
      obtain ⟨i, rfl⟩ := exists_faceCell_eq_of_last_notMem hd hj
      rw [← faceCell_faceCell h₁ h₂ ht hd i, hold, label_faceCell, label_faceCell]
  rw [restrictFace_of_mem q _ hf₂']
  refine congrArg some (StageType.ext ?_ fun i j hij ↦ ?_)
  · -- the scheme of the face of `q` is the face of the scheme of `D`
    change D.toScheme.comap (extendByLast h) = d.toScheme
    exact comap_toScheme_of_restrictFace h₂
  -- the label of the face at `i` is the label of `q` at the cell of `D` at `j`
  change ℓ (D.toScheme.cellMap (extendByLast h) i) = d.label j
  have hcell : D.toScheme.cellMap (extendByLast h) i = faceCell h₂ j := by
    change _ = D.toScheme.cellMap (extendByLast h) (Fin.cast _ j)
    congr 1
    exact Fin.ext hij
  rw [hcell, hlab]

/-! ### Marked carriers: a named hypothesis -/

variable (α) in
/-- **Marked carriers** at the stage `α` (a named hypothesis on stage types; open): over every
legal marked-carrier context `t'` along `h` for a legal donor `d`, a one-point coface of the face
of `t'` along `h`, with top cap `c` and marker `r`, there is a prescribed extension for the marked
prescription: a legal one-point extension of `t'` carrying `d` whose cells of graded index
`(univ, N)` (`N` the grade of `c`) read every new cell of `d` labelled `⊤` at least as `r`, and
every new cell with a proper label in one block with a reference cell. -/
def HasMarkedCarriers : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (_ : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (_ : restrictFace Fin.castSuccEmb d = some t) (c r : Fin t'.card), t'.IsLegal → d.IsLegal →
    t'.IsMarkedCarrierContextAt h d c r →
      ∃ D, IsPrescribedExtension t' h d (markedPrescription t' d c r) D

variable (α) in
/-- **Compatibility of the marked prescriptions** at the stage `α` (open): at every input of
`StageType.HasMarkedCarriers`, the marked prescription is compatible with the faces
(`StageType.IsFaceCompatible`). -/
def HasCompatibleMarkedPrescriptions : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t) (c r : Fin t'.card), t'.IsLegal → d.IsLegal →
    t'.IsMarkedCarrierContextAt h d c r → IsFaceCompatible t' ht d hd (markedPrescription t' d c r)

/-- **Marked carriers from prescribed rows**: `StageType.HasPrescribedFullRows` and the
compatibility of the marked prescriptions give marked carriers. -/
theorem HasPrescribedFullRows.hasMarkedCarriers (hpr : HasPrescribedFullRows.{u} α)
    (hcomp : HasCompatibleMarkedPrescriptions.{u} α) : HasMarkedCarriers.{u} α :=
  fun _ _ t' h t ht d hd c r ht' hd' hctx ↦
    hpr t' h t ht d hd ht' hd' _ (hcomp t' h t ht d hd c r ht' hd' hctx)

/-- **Compatibility is necessary**: marked carriers make the marked prescriptions compatible with
the faces (`StageType.IsPrescribedExtension.isFaceCompatible`).  So under
`StageType.HasPrescribedFullRows`, marked carriers are exactly this compatibility. -/
theorem HasMarkedCarriers.hasCompatibleMarkedPrescriptions (hcar : HasMarkedCarriers.{u} α) :
    HasCompatibleMarkedPrescriptions.{u} α := fun _ _ t' h t ht d hd c r ht' hd' hctx ↦
  let ⟨_, hD⟩ := hcar t' h t ht d hd c r ht' hd' hctx
  hD.isFaceCompatible ht hd

/-- **Marked carriers where the prescription is empty**: under the coatom extension property at
`α`, if every new cell of `d` is labelled `⊥`, the exact pinned extension of `t'` carrying `d`
(`StageType.exists_pinned_extension`) is a prescribed extension for the marked prescription, which
asks nothing there.  This is the only case of `StageType.HasMarkedCarriers` compiled here. -/
theorem HasCoatomExtensions.exists_isPrescribedExtension_markedPrescription
    (hext : HasCoatomExtensions.{u} α) {t' : StageType.{u} α k} (ht' : t'.IsLegal)
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} (ht : restrictFace h t' = some t)
    {d : StageType.{u} α (n + 1)} (hd' : d.IsLegal) (hd : restrictFace Fin.castSuccEmb d = some t)
    (c r : Fin t'.card)
    (hbot : ∀ j : Fin d.card, Fin.last n ∈ d.toCellScheme.scope j → d.label j = ⊥) :
    ∃ D, IsPrescribedExtension t' h d (markedPrescription t' d c r) D := by
  obtain ⟨D, hD, h₁, h₂⟩ := exists_pinned_extension hext ht' ht hd' hd
  refine ⟨D, hD, h₁, h₂, comap_toScheme_of_restrictFace h₁, comap_toScheme_of_restrictFace h₂,
    fun _ _ _ _ j hj ↦ ⟨fun htop ↦ absurd ((hbot j hj).symm.trans htop) bot_ne_top,
      fun hb ↦ absurd (hbot j hj) hb⟩⟩

/-- **Determination over a marked-carrier context**, conditional on marked carriers: over a legal
marked-carrier context `t'` along `h` for a legal one-point coface `d` of the face `t` of `t'`
along `h`, some legal one-point coface `D'` of `t'` determines `d` within its bottom-pattern
family. -/
theorem HasMarkedCarriers.exists_coface_isDeterminedWithin (hcar : HasMarkedCarriers.{u} α)
    {t' : StageType.{u} α k} (ht' : t'.IsLegal) {h : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace h t' = some t) {d : StageType.{u} α (n + 1)} (hd : d ∈ t.cofaces)
    (hctx : t'.IsMarkedCarrierContext h d) :
    ∃ D' ∈ t'.cofaces, IsDeterminedWithin (bottomPatternFamily D'.toScheme D'.label) t' h d := by
  obtain ⟨c, r, hcr⟩ := hctx
  obtain ⟨D, hD⟩ := hcar t' h t ht d hd.2 c r ht' hd.1 hcr
  exact ⟨D, ⟨hD.1, hD.2.1⟩, isDeterminedWithin_of_isPrescribedExtension ht hd.2 hcr.1
    hcr.2.1.1 hcr.2.2.1.le hD⟩

/-! ### The cutoff form: top-marked carriers -/

/-- The **top-marked prescription** with top cap `c` and marker `r`: at the grade `N` of `c`, a
cell of full scope reads every new cell of `d` labelled `⊤` at least as `r`.  It asks nothing
else. -/
def topMarkedPrescription (t' : StageType.{u} α k) (d : StageType.{u} α (n + 1))
    (c r : Fin t'.card) : FullRowPrescription t' d :=
  fun g ρ _ ↦ g = t'.toCellScheme.grade c →
    ∀ j : Fin d.card, Fin.last n ∈ d.toCellScheme.scope j → d.label j = ⊤ →
      ρ (.inl r) ≤ ρ (.inr j)

/-- A **top-reading carrier** over `t'` along `h` for `d`, with top cap `c` and marker `r`: a legal
one-point extension `D` of `t'` whose face along `extendByLast h` is `d`, such that every cell of
`D` of graded index `(univ, N)` (`N` the grade of `c`) **labelled `⊤` in `D`** reads every new
cell of `d` labelled `⊤` at least as `r`.  The cells of that graded index with a label other than
`⊤` are unconstrained. -/
structure IsTopReadingCarrier (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
    (d : StageType.{u} α (n + 1)) (c r : Fin t'.card) (D : StageType.{u} α (k + 1)) : Prop where
  /-- The carrier is legal. -/
  isLegal : D.IsLegal
  /-- Its face along the first points is `t'`. -/
  restrictFace_castSucc : restrictFace Fin.castSuccEmb D = some t'
  /-- Its face along `extendByLast h` is `d`. -/
  restrictFace_extendByLast : restrictFace (extendByLast h) D = some d
  /-- Every cell of graded index `(univ, N)` labelled `⊤` reads the new tops at least as `r`. -/
  reads : ∀ u, D.toCellScheme.gradedIndex u = ((univ : Finset (Fin (k + 1))),
      t'.toCellScheme.grade c) → D.label u = ⊤ → ∀ j : Fin d.card,
      Fin.last n ∈ d.toCellScheme.scope j → d.label j = ⊤ →
        D.rowAt u (faceCell restrictFace_castSucc r) ≤
          D.rowAt u (faceCell restrictFace_extendByLast j)

/-- **A prescribed extension for the top-marked prescription is a top-reading carrier**: it reads
the new tops at every cell of graded index `(univ, N)`, labelled `⊤` or not. -/
theorem IsPrescribedExtension.isTopReadingCarrier {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    {d : StageType.{u} α (n + 1)} {c r : Fin t'.card} {D : StageType.{u} α (k + 1)}
    (hD : IsPrescribedExtension t' h d (topMarkedPrescription t' d c r) D) :
    t'.IsTopReadingCarrier h d c r D := by
  obtain ⟨hDl, h₁, h₂, he₁, he₂, hS⟩ := hD
  exact ⟨hDl, h₁, h₂, fun u hu _ j hj hjt ↦ hS u _ hu rfl j hj hjt⟩

/-- **A top-reading carrier determines the donor at a cutoff**, with the reading asked only at the
cells labelled `⊤`: a member of the receiving family at a cutoff above the labels of
`D` other than `⊤` is `⊤` at a cell only where `D` is, so the cell of graded index `(univ, N)`
labelled `⊤` given by availability from the top cap is labelled `⊤` in `D` and reads the new tops
at least as the marker. -/
theorem isDeterminedWithin_receivingFamily_of_isTopReadingCarrier {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} {d : StageType.{u} α (n + 1)} {c r : Fin t'.card}
    (ht : restrictFace h t' = some t) (hd : restrictFace Fin.castSuccEmb d = some t)
    (hc : t'.IsTopCap c) (hr : t'.label r = ⊤) (hn : n + 1 ≤ t'.toCellScheme.grade c)
    {D : StageType.{u} α (k + 1)} (hD : t'.IsTopReadingCarrier h d c r D) {δ : Label.{u}}
    (hδ : ∀ j, D.label j ≠ ⊤ → D.label j < δ) :
    IsDeterminedWithin (receivingFamily D δ) t' h d := by
  obtain ⟨hDl, h₁, h₂, hS⟩ := hD
  rintro ⟨S, ℓ, hw, hcod, hl, hat⟩ ⟨hq, hcut⟩ hq₁
  -- the stage type `q` has the scheme of `D`
  change S = D.toScheme at hq
  subst hq
  set q : StageType.{u} α (k + 1) := ⟨D.toScheme, ℓ, hw, hcod, hl, hat⟩ with hqdef
  set N := t'.toCellScheme.grade c
  have hold (z : Fin t'.card) : ℓ (faceCell h₁ z) = t'.label z := label_faceCell hq₁ z
  obtain ⟨hf₂, -⟩ := (restrictFace_eq_some_iff D (extendByLast h)).mp h₂
  have hf₂' : univ.map (extendByLast h) ∈ q.toCellScheme.faces := hf₂
  have hlab (j : Fin d.card) : ℓ (faceCell h₂ j) = d.label j := by
    by_cases hjt : d.label j = ⊤
    · by_cases hj : Fin.last n ∈ d.toCellScheme.scope j
      · -- a new top: read by a cell of graded index `(univ, N)` labelled `⊤`
        have hNk : N ≤ k := t'.grade_le c
        have hpos : 0 < N := (Nat.succ_pos n).trans_le hn
        obtain ⟨u₀, hu₀⟩ := hDl.isComplete ((univ : Finset (Fin (k + 1))), N)
          ⟨D.univ_mem_faces, hpos, by simpa using hNk.trans (Nat.le_succ k)⟩
        have hc' : D.toCellScheme.grade (faceCell h₁ c) = N := grade_faceCell h₁ c
        have hsu₀ : D.toCellScheme.scope u₀ = univ := congrArg Prod.fst hu₀
        obtain ⟨u, hu, hcu⟩ := hl.availability (faceCell h₁ c) u₀
          (by rw [hsu₀]; exact subset_univ _) (hc'.trans (congrArg Prod.snd hu₀).symm)
        have hu' : D.toCellScheme.gradedIndex u = ((univ : Finset (Fin (k + 1))), N) :=
          hu.trans hu₀
        have hℓu : ℓ u = ⊤ := by
          have h' : ℓ (faceCell h₁ c) ≤ ℓ u := hcu
          rw [hold, hc.2.1] at h'
          exact top_le_iff.mp h'
        have hbelow (y : Fin D.card) (hy : D.toCellScheme.grade y ≤ N) :
            y ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) := by
          rw [CellScheme.mem_below, hu']
          exact Prod.mk_le_mk.mpr ⟨subset_univ _, hy⟩
        have hx : faceCell h₂ j ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
          hbelow _ ((grade_faceCell h₂ j).trans_le ((d.grade_le j).trans hn))
        have hs : faceCell h₁ r ∈ D.toCellScheme.below (D.toCellScheme.gradedIndex u) :=
          hbelow _ ((grade_faceCell h₁ r).trans_le (hc.2.2 r hr))
        -- the cell `u` is labelled `⊤` in `D`: the receiving family keeps the labels below `δ`
        have hDu : D.label u = ⊤ := by
          by_contra hne
          have hmin : min (ℓ u) δ = min (D.label u) δ := hcut u u rfl
          rw [hℓu, min_eq_right le_top, min_eq_left (hδ u hne).le] at hmin
          exact (hδ u hne).ne hmin.symm
        have hrow := hS u hu' hDu j hj hjt
        rw [Scheme.rowAt_of_mem hs, Scheme.rowAt_of_mem hx] at hrow
        rw [hjt]
        exact hl.eq_top_of_row_le hs hx hℓu ((hold r).trans hr) hrow
      · -- a top of the root: its label is that of `t'`
        obtain ⟨i, rfl⟩ := exists_faceCell_eq_of_last_notMem hd hj
        rw [← faceCell_faceCell h₁ h₂ ht hd i, hold, label_faceCell, label_faceCell]
    · -- a label other than `⊤` lies below the cutoff, where the receiving family keeps it
      set x : Fin D.card := faceCell h₂ j
      have hDx : D.label x = d.label j := label_faceCell h₂ j
      have hlt : D.label x < δ := hδ x (hDx ▸ hjt)
      have hmin := hcut x x rfl
      rw [min_eq_left hlt.le] at hmin
      rw [← hDx]
      rcases le_total (ℓ x) δ with hle | hle
      · rwa [min_eq_left hle] at hmin
      · rw [min_eq_right hle] at hmin
        exact absurd hmin hlt.ne'
  rw [restrictFace_of_mem q _ hf₂']
  refine congrArg some (StageType.ext ?_ fun i j hij ↦ ?_)
  · -- the scheme of the face of `q` is the face of the scheme of `D`
    change D.toScheme.comap (extendByLast h) = d.toScheme
    exact comap_toScheme_of_restrictFace h₂
  -- the label of the face at `i` is the label of `q` at the cell of `D` at `j`
  change ℓ (D.toScheme.cellMap (extendByLast h) i) = d.label j
  have hcell : D.toScheme.cellMap (extendByLast h) i = faceCell h₂ j := by
    change _ = D.toScheme.cellMap (extendByLast h) (Fin.cast _ j)
    congr 1
    exact Fin.ext hij
  rw [hcell, hlab]

/-- **A top-marked carrier determines the donor at a cutoff.**  Let `t'` restrict along `h` to
`t`, let `d` be a one-point coface of `t`, `c` a top cap of `t'` of grade `N ≥ n + 1`, and `r` a
cell of `t'` labelled `⊤`.  If `D` is a prescribed extension for the top-marked prescription over
`t'` carrying `d`, and the cutoff `δ` lies above every label of `D` other than `⊤`, then `d` is
determined over `t'` along `h` within the receiving family of `D` at `δ`.  The labels below `δ`
are kept by the receiving family, and a new cell labelled `⊤` in `d` is read at least as `r` by a
cell of graded index `(univ, N)` labelled `⊤` (availability from the top cap), hence is `⊤`.  Such
a prescribed extension is a top-reading carrier
(`StageType.IsPrescribedExtension.isTopReadingCarrier`), so this is
`StageType.isDeterminedWithin_receivingFamily_of_isTopReadingCarrier`. -/
theorem isDeterminedWithin_receivingFamily_of_isPrescribedExtension {t' : StageType.{u} α k}
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} {d : StageType.{u} α (n + 1)} {c r : Fin t'.card}
    (ht : restrictFace h t' = some t) (hd : restrictFace Fin.castSuccEmb d = some t)
    (hc : t'.IsTopCap c) (hr : t'.label r = ⊤) (hn : n + 1 ≤ t'.toCellScheme.grade c)
    {D : StageType.{u} α (k + 1)}
    (hD : IsPrescribedExtension t' h d (topMarkedPrescription t' d c r) D) {δ : Label.{u}}
    (hδ : ∀ j, D.label j ≠ ⊤ → D.label j < δ) :
    IsDeterminedWithin (receivingFamily D δ) t' h d :=
  isDeterminedWithin_receivingFamily_of_isTopReadingCarrier ht hd hc hr hn hD.isTopReadingCarrier
    hδ

variable (α) in
/-- **Top-marked carriers** at the stage `α` (a named hypothesis on stage types; open): over every
legal marked-cap context `t'` along `h` with top cap `c` and marker `r`, and every legal donor `d`
that is a one-point coface of the face of `t'` along `h`, there is a prescribed extension for the
top-marked prescription: a legal one-point extension of `t'` carrying `d` whose cells of graded
index `(univ, N)` read every new cell of `d` labelled `⊤` at least as `r`. -/
def HasTopMarkedCarriers : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (_ : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (_ : restrictFace Fin.castSuccEmb d = some t) (c r : Fin t'.card), t'.IsLegal → d.IsLegal →
    t'.IsMarkedCapContextAt h c r →
      ∃ D, IsPrescribedExtension t' h d (topMarkedPrescription t' d c r) D

variable (α) in
/-- **Compatibility of the top-marked prescriptions** at the stage `α` (open). -/
def HasCompatibleTopMarkedPrescriptions : Prop :=
  ∀ ⦃k n : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k) (t : StageType.{u} α n)
    (ht : restrictFace h t' = some t) (d : StageType.{u} α (n + 1))
    (hd : restrictFace Fin.castSuccEmb d = some t) (c r : Fin t'.card), t'.IsLegal → d.IsLegal →
    t'.IsMarkedCapContextAt h c r →
      IsFaceCompatible t' ht d hd (topMarkedPrescription t' d c r)

/-- **Top-marked carriers from prescribed rows** and the compatibility of the top-marked
prescriptions. -/
theorem HasPrescribedFullRows.hasTopMarkedCarriers (hpr : HasPrescribedFullRows.{u} α)
    (hcomp : HasCompatibleTopMarkedPrescriptions.{u} α) : HasTopMarkedCarriers.{u} α :=
  fun _ _ t' h t ht d hd c r ht' hd' hctx ↦
    hpr t' h t ht d hd ht' hd' _ (hcomp t' h t ht d hd c r ht' hd' hctx)

/-- **Compatibility is necessary** for top-marked carriers. -/
theorem HasTopMarkedCarriers.hasCompatibleTopMarkedPrescriptions
    (hcar : HasTopMarkedCarriers.{u} α) : HasCompatibleTopMarkedPrescriptions.{u} α :=
  fun _ _ t' h t ht d hd c r ht' hd' hctx ↦
    let ⟨_, hD⟩ := hcar t' h t ht d hd c r ht' hd' hctx
    hD.isFaceCompatible ht hd

/-- **Top-marked carriers where the prescription is empty**: under the coatom extension property
at `α`, if no new cell of `d` is labelled `⊤`, the exact pinned extension of `t'` carrying `d` is
a prescribed extension for the top-marked prescription, which asks nothing there. -/
theorem HasCoatomExtensions.exists_isPrescribedExtension_topMarkedPrescription
    (hext : HasCoatomExtensions.{u} α) {t' : StageType.{u} α k} (ht' : t'.IsLegal)
    {h : Fin n ↪ Fin k} {t : StageType.{u} α n} (ht : restrictFace h t' = some t)
    {d : StageType.{u} α (n + 1)} (hd' : d.IsLegal) (hd : restrictFace Fin.castSuccEmb d = some t)
    (c r : Fin t'.card)
    (hnt : ∀ j : Fin d.card, Fin.last n ∈ d.toCellScheme.scope j → d.label j ≠ ⊤) :
    ∃ D, IsPrescribedExtension t' h d (topMarkedPrescription t' d c r) D := by
  obtain ⟨D, hD, h₁, h₂⟩ := exists_pinned_extension hext ht' ht hd' hd
  exact ⟨D, hD, h₁, h₂, comap_toScheme_of_restrictFace h₁, comap_toScheme_of_restrictFace h₂,
    fun _ _ _ _ j hj htop ↦ absurd htop (hnt j hj)⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.MarkedCarrierAcquisition
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.MarkedCap
-- import VaughtConjecture.Continuation.MarkedCarrier
-- import VaughtConjecture.Continuation.RestrictedHollow
-- import VaughtConjecture.Realization.PrivateContext

/-!
# Acquisition of marked-cap contexts, and (R3) from marked carriers

Roadmap, Layer 3 ((R3) of the table of 3.4) and Layer 4 (cover-hollowness).

**Synchronization** (`Realization.IsModel.exists_synchronized`, compiled in this repository
(theorem named)).  In a model at a block stage `λ_ξ` that is cover-hollow and has unbounded
growth, every occurrence `y` containing a root `x` extends to an occurrence of top grade above
`y.arity + 1` in which the rows of every top cap read the thresholds forced at the tops of the
root.  By covering one occurrence contains `y`, an occurrence of large top grade, and for every top
of the root a rooted cover forcing `x.arity + 1` there, which cover-hollowness provides
(`Realization.IsTopAnchor`).  Forcing passes to the occurrence along the faces
(`StageType.ForcesThreshold.trans_face`), and the rows of a top cap read it
(`StageType.IsMarker.visibilityReplace_le_of_forcesThreshold` in `Stage/MarkedCap.lean`, from
`StageType.ForcesThreshold.le_grade_and_visibilityReplace_rowAt_le`).

**Acquisition.**  `Realization.hollowAcquisition_isMarkedCapContext` (compiled in this repository
(theorem named)) is `Realization.HollowAcquisition` for `Realization.IsCoverHollowAtBlock` and the
marked-cap context, with `y` the root.  `Realization.IsModel.exists_isMarkedCarrierContext`
(compiled in this repository (theorem named)) acquires, for every donor, a marked-carrier context
(`StageType.IsMarkedCarrierContext`), with `y` the private context of the root for the donor
(`Realization.IsModel.exists_privateContext`), whose reference cells keep their labels and grades.
The clauses of modelhood used are uniformity, high-arity dominance (for the private context),
exact consistency, covering and legal types; neither generalized saturation nor any receiving
hypothesis is used.

**(R3), scheme form** (`Realization.hollowReceiving_of_hasMarkedCarriers`, compiled in this
repository (theorem named)): `Realization.HollowReceiving` for `Realization.IsCoverHollowAtBlock`
holds if `StageType.HasMarkedCarriers` (open) holds at every block stage, through the acquisition
of marked-carrier contexts, determination by a marked carrier within its bottom-pattern family
(`StageType.HasMarkedCarriers.exists_coface_isDeterminedWithin`) and the bottom-pattern clause of
modelhood.  No receiving hypothesis is used.  The restricted form follows
(`Realization.hollowReceiving_withoutRigidCore_of_hasMarkedCarriers`), and so does the form from
`StageType.HasPrescribedFullRows` with the compatibility of the marked prescriptions
(`Realization.hollowReceiving_of_hasPrescribedFullRows`).

**(R3), cutoff form** (`Realization.hollowReceiving_of_hasTopMarkedCarriers`, compiled in this
repository (theorem named)): (R3) holds if `StageType.HasTopMarkedCarriers` (open; it prescribes
only the readings of the new tops) holds at every block stage and every model at every block stage
has finite-cut receiving ((R1), open; asked here at every block stage and in every universe, which
is more than the hypothesis `Expansion.FiniteCutReceiving`).  The receiving family at a cutoff
above the labels of the carrier other than `⊤` keeps the donor's labels other than `⊤`, so no
reference cell is needed.

All of these are conditional: marked carriers, top-marked carriers, prescribed full rows, the
compatibility of the prescriptions and (R1) at every block stage are open, and no implication
from the coatom extension property is compiled.

## Placement

This file belongs to Layer 4 of `roadmap/README.md`.
-/

universe u v w

namespace VaughtConjecture

open Finset Label
open scoped Ordinal

namespace Realization

variable {ξ : Ordinal.{u}} {M : Type v} {R : Realization.{u, v} (blockStage ξ) M}

/-- A label other than `⊥` and `⊤` is an ordinal. -/
private theorem exists_coe_eq_of_ne {x : Label.{u}} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ∃ o : Ordinal.{u}, x = o := by
  induction x using recBotCoeTop with
  | bot => exact absurd rfl hb
  | coe o => exact ⟨o, rfl⟩
  | top => exact absurd rfl ht

/-- **Synchronization**: let `R` be a model at the block stage `λ_ξ`, cover-hollow, with unbounded
growth, `x` an occurrence (the root) and `y` an occurrence containing `x` as a literal face along
`f`.  Some occurrence `Z` contains `y` as a literal face along an embedding `gy`, has top grade
above `y.arity + 1`, and at every top cap `c` of its type and every marker `r` of `c` the row of
`c` satisfies `visibilityReplace N (x.arity + 1) (rowAt c r) ≤ rowAt c a` at every cell `a` of the
root labelled `⊤` (`N` the grade of `c`).

`Z` contains, by covering, `y`, an occurrence of top grade above `y.arity + 1` (unbounded growth),
and for every cell of the root labelled `⊤` a rooted cover forcing `x.arity + 1` there
(cover-hollowness, `Realization.IsTopAnchor`).  Forcing is monotone along extensions
(`StageType.ForcesThreshold.trans_face`), the top grade only grows, and the rows of a top cap
read the forced thresholds (`StageType.IsMarker.visibilityReplace_le_of_forcesThreshold`). -/
theorem IsModel.exists_synchronized (hR : R.IsModel) (hhol : R.IsCoverHollow)
    (htop : R.topGradeSup = ⊤) (x y : R.Occurrence) {f : Fin x.arity ↪ Fin y.arity}
    (hf : f.trans y.tuple = x.tuple) :
    ∃ (Z : R.Occurrence) (gy : Fin y.arity ↪ Fin Z.arity), gy.trans Z.tuple = y.tuple ∧
      y.arity + 1 < Z.type.topGrade ∧ ∀ cc r, Z.type.IsTopCap cc → Z.type.IsMarker cc r →
        ∀ a ∈ Z.type.visibleCells (f.trans gy), Z.type.label a = ⊤ →
          visibilityReplace (Z.type.toCellScheme.grade cc) (x.arity + 1) (Z.type.rowAt cc r) ≤
            Z.type.rowAt cc a := by
  classical
  have hβ := isSuccLimit_blockStage ξ
  have hα : blockStage ξ + ω ≤ blockStage (ξ + 1) := (blockStage_add_one ξ).ge
  -- for every cell of the root labelled `⊤`, a rooted cover forcing `x.arity + 1` there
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
  -- an occurrence of top grade above `y.arity + 1`
  obtain ⟨w, hw⟩ : ∃ w : R.Occurrence, y.arity + 1 < w.type.topGrade := by
    have hlt : ((y.arity + 1 : ℕ) : ℕ∞) < R.topGradeSup := htop ▸ ENat.natCast_lt_top _
    obtain ⟨w, hw⟩ := lt_iSup_iff.mp hlt
    exact ⟨w, by exact_mod_cast hw⟩
  -- one occurrence containing all of them
  obtain ⟨Z, hZ⟩ := hR.isCovering.exists_subset_support
    (y.support ∪ w.support ∪ univ.biUnion fun a ↦ (O a).support)
  have hyZ : y ≤ Z := subset_union_left.trans (subset_union_left.trans hZ)
  have hwZ : w ≤ Z := subset_union_right.trans (subset_union_left.trans hZ)
  have hOZ (a : Fin x.type.card) : O a ≤ Z :=
    (subset_biUnion_of_mem (fun a ↦ (O a).support) (mem_univ a)).trans
      (subset_union_right.trans hZ)
  obtain ⟨gy, hgy, -⟩ := (Occurrence.le_iff_exists_restrictFace hR.isConsistent).mp hyZ
  set fZ : Fin x.arity ↪ Fin Z.arity := f.trans gy
  have hfZ : fZ.trans Z.tuple = x.tuple := by
    rw [Function.Embedding.trans_assoc, hgy, hf]
  have htZ : StageType.restrictFace fZ Z.type = some x.type :=
    Occurrence.restrictFace_eq_some_of_trans_eq hR.isConsistent hfZ
  have hlegal : Z.type.IsLegal := hR.isLegal _ _ Z.eval_tuple
  -- forcing at the root tops, transported to `Z`
  have hforce (a : Fin x.type.card) (ha : x.type.label a = ⊤) :
      StageType.ForcesThreshold (blockStage (ξ + 1)) (isSuccPrelimit_blockStage ξ) Z.type fZ
        x.type a (x.arity + 1) := by
    obtain ⟨g, hg, hfa⟩ := hO a ha
    obtain ⟨ga, hga, hgar⟩ := (Occurrence.le_iff_exists_restrictFace hR.isConsistent).mp (hOZ a)
    have heq : g.trans ga = fZ := by
      refine Function.Embedding.ext fun i ↦ Z.tuple.injective ?_
      have h₁ := DFunLike.congr_fun (congrArg (fun e ↦ g.trans e) hga) i
      have h₂ := DFunLike.congr_fun hg i
      have h₃ := DFunLike.congr_fun hfZ i
      simp only [Function.Embedding.trans_apply] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, h₃]
    exact heq ▸ hfa.trans_face hgar
  exact ⟨Z, gy, hgy, hw.trans_le (Occurrence.topGrade_mono hR.isConsistent hwZ),
    fun cc r hcc hr ↦ hr.visibilityReplace_le_of_forcesThreshold hβ hα hlegal htZ hcc hforce⟩

/-- An occurrence of positive top grade has a top cap with a marker. -/
private theorem exists_top_cap_marker (hR : R.IsModel) (Z : R.Occurrence)
    (hZ : 0 < Z.type.topGrade) :
    ∃ cc r, Z.type.IsTopCap cc ∧ Z.type.IsMarker cc r := by
  have hnt : ¬ Z.type.IsTopFree := fun htf ↦ by
    rw [← StageType.topGrade_eq_zero_iff] at htf
    omega
  obtain ⟨cc, hcc⟩ := StageType.exists_isTopCap (hR.isLegal _ _ Z.eval_tuple) hnt
  obtain ⟨r, hr⟩ := StageType.exists_isMarker hcc.2.1
  exact ⟨cc, r, hcc, hr⟩

/-- **Hollow acquisition of the marked-cap context**: in every model at a limit stage that is
cover-hollow at a block stage and has unbounded growth, every cover extends to a cover of a
marked-cap context (`StageType.IsMarkedCapContext`) along the root.  This is
`Realization.HollowAcquisition` for `Realization.IsCoverHollowAtBlock` and the marked-cap
context, through `Realization.IsModel.exists_synchronized` with `y` the root itself. -/
theorem hollowAcquisition_isMarkedCapContext :
    HollowAcquisition.{u, w} IsCoverHollowAtBlock fun t' h ↦ t'.IsMarkedCapContext h where
  exists_context α M R hα hR hH htop n t c hc := by
    obtain ⟨ξ, rfl, hhol⟩ := hH
    set x : R.Occurrence := ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩
    obtain ⟨Z, gy, hgy, hNZ, hineq⟩ := hR.exists_synchronized hhol htop x x
      (f := Function.Embedding.refl _) (Function.Embedding.refl_trans _)
    obtain ⟨cc, r, hcc, hr⟩ := exists_top_cap_marker hR Z (by omega)
    refine ⟨Z.arity, Z.type, Z.tuple, (Function.Embedding.refl _).trans gy,
      covers_of_eval _ Z.eval_tuple, ?_, cc, r, hcc, hr, ?_, hineq cc r hcc hr⟩
    · funext i
      exact DFunLike.congr_fun hgy i
    · rw [hcc.grade_eq_topGrade]
      exact hNZ

/-- **Acquisition of a marked-carrier context.**  Let `R` be a model at the block stage `λ_ξ`,
cover-hollow, with unbounded growth (`R.topGradeSup = ⊤`).  Over every cover `c` of a type `t` on
`n` points and for every donor `d` on `n + 1` points, some cover `c'` of a type `t'` restricts
along an embedding `h` to `c`, and `t'` is a marked-carrier context along `h` for `d`.

The private context of the root for the donor (`Realization.IsModel.exists_privateContext`)
gives the reference cells; synchronization (`Realization.IsModel.exists_synchronized`) extends it
to an occurrence of larger top grade where the rows of a top cap read the forced thresholds at the
root; the reference cells keep their labels and grades, below the top grade.

Of modelhood, uniformity, high-arity dominance, exact consistency, covering and legal types are
used; generalized saturation and the bottom pattern are not. -/
theorem IsModel.exists_isMarkedCarrierContext (hR : R.IsModel) (hhol : R.IsCoverHollow)
    (htop : R.topGradeSup = ⊤) {n : ℕ} {t : StageType.{u} (blockStage ξ) n} {c : Fin n → M}
    (hc : R.Covers t c) (d : StageType.{u} (blockStage ξ) (n + 1)) :
    ∃ (k : ℕ) (t' : StageType.{u} (blockStage ξ) k) (c' : Fin k → M) (h : Fin n ↪ Fin k),
      R.Covers t' c' ∧ c' ∘ h = c ∧ t'.IsMarkedCarrierContext h d := by
  classical
  have hβ := isSuccLimit_blockStage ξ
  set x : R.Occurrence := ⟨n, ⟨c, hc.injective⟩, t, hc.eval_eq⟩ with hxdef
  -- the private context: reference cells for the proper labels of the donor
  obtain ⟨y, f, C, hf, hny, -, -, -, hanc⟩ := hR.exists_privateContext x d hβ.pos 0
  obtain ⟨Z, gy, hgy, hNZ, hineq⟩ := hR.exists_synchronized hhol htop x y hf
  obtain ⟨cc, r, hcc, hr⟩ := exists_top_cap_marker hR Z (by omega)
  have hgcc := hcc.grade_eq_topGrade
  have hfZ : (f.trans gy).trans Z.tuple = x.tuple := by
    rw [Function.Embedding.trans_assoc, hgy, hf]
  refine ⟨Z.arity, Z.type, Z.tuple, f.trans gy, covers_of_eval _ Z.eval_tuple, ?_, cc, r, hcc, hr,
    ?_, hineq cc r hcc hr, fun j hj hjb hjt ↦ ?_⟩
  · funext i
    exact DFunLike.congr_fun hfZ i
  · rw [hgcc]
    have : x.arity + 1 < y.arity := hny
    change n + 1 < y.arity at this
    omega
  · -- the reference cell of the private context, in `Z`
    obtain ⟨o, ho⟩ := exists_coe_eq_of_ne hjb hjt
    obtain ⟨zy, i, hi, hdj, hns, -⟩ := hanc j o ho
    -- the label of the reference cell is `μ + kz` with `kz` below the arity of `y`
    have hzb : y.type.label zy ≠ ⊥ := fun h ↦ hns (h ▸ isSelfVisible_bot _)
    have hzt : y.type.label zy ≠ ⊤ := fun h ↦ hns (h ▸ isSelfVisible_top _)
    obtain ⟨o', ho'⟩ := exists_coe_eq_of_ne hzb hzt
    obtain ⟨μ, hμ, kz, rfl⟩ := exists_eq_add_natCast_isSuccPrelimit o'
    rw [ho', isSelfVisible_coe_add_natCast_iff hμ, not_le] at hns
    rw [ho', visibilityReplace_coe_add_natCast hμ hns] at hdj
    obtain ⟨z, hzl, hzg⟩ :=
      Occurrence.exists_label_grade_eq_of_trans_eq hR.isConsistent hgy zy
    have hyN : y.arity < Z.type.toCellScheme.grade cc := by omega
    refine ⟨z, ?_, μ, kz, i, hμ, hzl.trans ho', by omega, hdj, by omega⟩
    rw [hzg]
    exact (y.type.grade_le zy).trans hyN.le

/-! ### (R3) from marked carriers -/

/-- **(R3) for cover-hollowness from marked carriers**: if `StageType.HasMarkedCarriers` holds at
every block stage, then (R3) holds for cover-hollowness at a block stage.  Over a cover in a
cover-hollow model with unbounded growth, a marked-carrier context is acquired for the donor
(`Realization.IsModel.exists_isMarkedCarrierContext`); a marked carrier over it determines the
donor within the stage types on its scheme
(`StageType.HasMarkedCarriers.exists_coface_isDeterminedWithin`); the bottom-pattern
clause of modelhood realizes one of them over the context, and the donor is received
(`Realization.exists_covers_snoc_of_isDeterminedWithin`).  No receiving hypothesis is used. -/
theorem hollowReceiving_of_hasMarkedCarriers
    (hcar : ∀ ξ : Ordinal.{u}, StageType.HasMarkedCarriers.{u} (blockStage ξ)) :
    HollowReceiving.{u, w} IsCoverHollowAtBlock where
  exists_covers α M R hα hR hH htop n t c hc d hd := by
    obtain ⟨ξ, rfl, hhol⟩ := hH
    obtain ⟨k, t', c', h, hc', hcc', hctx⟩ := hR.exists_isMarkedCarrierContext hhol htop hc d
    have ht : StageType.restrictFace h t' = some t := by
      rw [← hR.isConsistent ⟨c', hc'.injective⟩ t' h hc'.eval_eq, ← hc.eval_eq]
      congr 1
      ext i
      exact congrFun hcc' i
    obtain ⟨D', hD', hdet⟩ := (hcar ξ).exists_coface_isDeterminedWithin
      (hR.isLegal _ _ hc'.eval_eq) ht hd hctx
    rw [← hcc']
    -- the bottom pattern of `D'` over the cover `c'`
    have hU : R.RealizesOver ⟨c', hc'.injective⟩
        (StageType.bottomPatternFamily D'.toScheme D'.label) :=
      hR.bottomPattern ⟨k, ⟨c', hc'.injective⟩, t', hc'.eval_eq⟩ D'.toScheme D'.label
        ⟨D', hD', rfl, fun i j hij _ ↦ by rw [Fin.ext hij]⟩
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc' hU hdet

/-- **The restricted form (item 6′) from marked carriers**: (R3) for cover-hollowness without a
globally rigid core at a block stage, through `Realization.HollowReceiving.withoutRigidCore`. -/
theorem hollowReceiving_withoutRigidCore_of_hasMarkedCarriers
    (hcar : ∀ ξ : Ordinal.{u}, StageType.HasMarkedCarriers.{u} (blockStage ξ)) :
    HollowReceiving.{u, w} IsCoverHollowWithoutRigidCoreAtBlock :=
  (hollowReceiving_of_hasMarkedCarriers hcar).withoutRigidCore

/-- **(R3) from prescribed rows and compatible marked prescriptions**: the hypotheses of
`Realization.hollowReceiving_of_hasMarkedCarriers` follow from `StageType.HasPrescribedFullRows`
and `StageType.HasCompatibleMarkedPrescriptions` at every block stage. -/
theorem hollowReceiving_of_hasPrescribedFullRows
    (hpr : ∀ ξ : Ordinal.{u}, StageType.HasPrescribedFullRows.{u} (blockStage ξ))
    (hcomp : ∀ ξ : Ordinal.{u}, StageType.HasCompatibleMarkedPrescriptions.{u} (blockStage ξ)) :
    HollowReceiving.{u, w} IsCoverHollowAtBlock :=
  hollowReceiving_of_hasMarkedCarriers fun ξ ↦ (hpr ξ).hasMarkedCarriers (hcomp ξ)

/-! ### (R3) from top-marked carriers and (R1) -/

/-- **(R3) for cover-hollowness from top-marked carriers and finite-cut receiving**: if
`StageType.HasTopMarkedCarriers` holds at every block stage, and every model at every block stage
has finite-cut receiving ((R1); this asks more than the hypothesis `Expansion.FiniteCutReceiving`,
which concerns countable stages in universe `0`), then (R3) holds for cover-hollowness at a block
stage.  Over a cover in a cover-hollow model with unbounded growth, a marked-cap context is
acquired (`Realization.hollowAcquisition_isMarkedCapContext`); a top-marked carrier over it
carrying the donor, at a permitted cutoff above its labels other than `⊤`, determines the donor
within its receiving family
(`StageType.isDeterminedWithin_receivingFamily_of_isPrescribedExtension`); (R1) realizes a member
of that family over the context, and the donor is received. -/
theorem hollowReceiving_of_hasTopMarkedCarriers
    (hcar : ∀ ξ : Ordinal.{u}, StageType.HasTopMarkedCarriers.{u} (blockStage ξ))
    (hrec : ∀ (ξ : Ordinal.{u}) (M : Type w) (R : Realization.{u, w} (blockStage ξ) M),
      R.IsModel → R.HasFiniteCutReceiving) :
    HollowReceiving.{u, w} IsCoverHollowAtBlock where
  exists_covers α M R hα hR hH htop n t c hc d hd := by
    obtain ⟨k, t', c', h, hc', hcc', ctx, r, hctx⟩ :=
      hollowAcquisition_isMarkedCapContext.exists_context hα hR hH htop t c hc
    obtain ⟨ξ, rfl, -⟩ := hH
    have ht : StageType.restrictFace h t' = some t := by
      rw [← hR.isConsistent ⟨c', hc'.injective⟩ t' h hc'.eval_eq, ← hc.eval_eq]
      congr 1
      ext i
      exact congrFun hcc' i
    obtain ⟨D, hD⟩ := hcar ξ t' h t ht d hd.2 ctx r (hR.isLegal _ _ hc'.eval_eq) hd.1 hctx
    obtain ⟨δ, hδα, hδ⟩ := D.exists_lt_forall_label_lt hα
    have hδc : IsPermittedCutoff (blockStage ξ) (δ : Label.{u}) := isPermittedCutoff_coe.mpr hδα
    have hdet := StageType.isDeterminedWithin_receivingFamily_of_isPrescribedExtension ht hd.2
      hctx.1 hctx.2.1.1 hctx.2.2.1.le hD hδ
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      ((hrec ξ M R hR).realizesOver_receivingFamily hc' ⟨hD.1, hD.2.1⟩ hδc) hdet

/-! ### (R3) for cover-hollow models with finite-cut receiving -/

/-- A realization is **cover-hollow with finite-cut receiving at a block stage** when it is
cover-hollow at a block stage and has finite-cut receiving ((R1) for this realization). -/
def IsCoverHollowWithReceivingAtBlock {α : Ordinal.{u}} {M : Type w}
    (R : Realization.{u, w} α M) : Prop :=
  R.IsCoverHollowAtBlock ∧ R.HasFiniteCutReceiving

/-- **(R3) for cover-hollow models with finite-cut receiving, from top-marked carriers**: if
`StageType.HasTopMarkedCarriers` holds at every block stage, then (R3) holds for the predicate
`Realization.IsCoverHollowWithReceivingAtBlock`; no receiving hypothesis on other models is used.
The argument is that of `Realization.hollowReceiving_of_hasTopMarkedCarriers`, with the finite-cut
receiving of the model itself. -/
theorem hollowReceiving_withReceiving_of_hasTopMarkedCarriers
    (hcar : ∀ ξ : Ordinal.{u}, StageType.HasTopMarkedCarriers.{u} (blockStage ξ)) :
    HollowReceiving.{u, w} IsCoverHollowWithReceivingAtBlock where
  exists_covers α M R hα hR hH htop n t c hc d hd := by
    obtain ⟨hH, hrec⟩ := hH
    obtain ⟨k, t', c', h, hc', hcc', ctx, r, hctx⟩ :=
      hollowAcquisition_isMarkedCapContext.exists_context hα hR hH htop t c hc
    obtain ⟨ξ, rfl, -⟩ := hH
    have ht : StageType.restrictFace h t' = some t := by
      rw [← hR.isConsistent ⟨c', hc'.injective⟩ t' h hc'.eval_eq, ← hc.eval_eq]
      congr 1
      ext i
      exact congrFun hcc' i
    obtain ⟨D, hD⟩ := hcar ξ t' h t ht d hd.2 ctx r (hR.isLegal _ _ hc'.eval_eq) hd.1 hctx
    obtain ⟨δ, hδα, hδ⟩ := D.exists_lt_forall_label_lt hα
    have hδc : IsPermittedCutoff (blockStage ξ) (δ : Label.{u}) := isPermittedCutoff_coe.mpr hδα
    have hdet := StageType.isDeterminedWithin_receivingFamily_of_isPrescribedExtension ht hd.2
      hctx.1 hctx.2.1.1 hctx.2.2.1.le hD hδ
    rw [← hcc']
    exact exists_covers_snoc_of_isDeterminedWithin hR.isConsistent hc'
      (hrec.realizesOver_receivingFamily hc' ⟨hD.1, hD.2.1⟩ hδc) hdet

end Realization

end VaughtConjecture

end

-- VaughtConjecture.Stage.MarkedCapRelabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Stage.MarkedCap

/-!
# The marked-cap context under relabelling

Roadmap, Layer 3 ((R3) of the table of 3.4: the marked-cap context of the hollow carrier).

Reindexing a stage type along a bijection `σ` of its points keeps every cell
(`Scheme.surjective_cellMap_equiv`), with its label, its grade, and the rows between cells
(`StageType.rowAt_reindex`, in `VaughtConjecture.Stage.Basic`).  So the marked-cap context
(`StageType.IsMarkedCapContext`) is invariant under relabelling, with the root relabelled along
(`StageType.IsMarkedCapContext.reindex`).  Each item is compiled in this repository (theorem
named).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **The marked-cap context is invariant under relabelling**: if `t'` is a marked-cap context
along `h`, then `t'.reindex σ` is one along `h.trans σ⁻¹`.  The top cap, the marker and the cells
of the root correspond through the cell map of `σ`. -/
theorem IsMarkedCapContext.reindex {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    (ht : t'.IsMarkedCapContext h) (σ : Equiv.Perm (Fin k)) :
    (t'.reindex σ).IsMarkedCapContext (h.trans σ.symm.toEmbedding) := by
  obtain ⟨c, r, ⟨hcs, hcl, hcg⟩, ⟨hrl, hrb, hrm⟩, hn, hroot⟩ := ht
  have hsurj := t'.toScheme.surjective_cellMap_equiv σ
  obtain ⟨c', rfl⟩ := hsurj c
  obtain ⟨r', rfl⟩ := hsurj r
  refine ⟨c', r', ⟨?_, hcl, fun x hx ↦ hcg _ hx⟩,
    ⟨hrl, (mem_below_reindex_iff t' σ c' r').mpr hrb, fun x hx hxb ↦ ?_⟩, hn, fun a ha hat ↦ ?_⟩
  · -- the scope of a cell of the reindexed type is the preimage of the scope of its cell
    change (t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding c')).preimage
      σ.toEmbedding σ.toEmbedding.injective.injOn = univ
    rw [hcs]
    exact Finset.preimage_univ _
  · exact (rowAt_reindex t' σ c' r').trans_le
      ((hrm _ hx ((mem_below_reindex_iff t' σ c' x).mp hxb)).trans_eq
        (rowAt_reindex t' σ c' x).symm)
  · have hvis : t'.toScheme.cellMap σ.toEmbedding a ∈ t'.visibleCells h := by
      rw [Scheme.mem_visibleCells] at ha ⊢
      intro y hy
      have hy' : σ.symm y ∈ ((t'.reindex σ).toCellScheme.scope a : Set (Fin k)) := by
        change σ.symm y ∈ (t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding a)).preimage
          σ.toEmbedding σ.toEmbedding.injective.injOn
        simpa using hy
      obtain ⟨i, hi⟩ := ha hy'
      exact ⟨i, by simpa using congrArg σ hi⟩
    exact (congrArg (visibilityReplace _ (n + 1)) (rowAt_reindex t' σ c' r')).trans_le
      ((hroot _ hvis hat).trans_eq (rowAt_reindex t' σ c' a).symm)

end StageType

end VaughtConjecture

end

-- VaughtConjecture.Continuation.SourceGapContextRelabel
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.SourceGapContext
-- import VaughtConjecture.Stage.MarkedCapRelabel

/-!
# The source-gap context under relabelling

Roadmap, Layer 3 ((R2) of the table of 3.4: the source-gap context of the residual carrier).

Reindexing a stage type along a bijection `σ` of its points keeps every cell
(`Scheme.surjective_cellMap_equiv`), with its label, its grade, the rows between cells
(`StageType.rowAt_reindex`, in `VaughtConjecture.Stage.Basic`), and its top grade
(`StageType.topGrade_reindex`, in `VaughtConjecture.Continuation.Terminal`).  So the source-gap
context (`StageType.IsSourceGapContextAt`, `StageType.IsSourceGapContext`) is invariant under
relabelling, with the root and the lost point relabelled along
(`StageType.IsSourceGapContextAt.reindex`, `StageType.IsSourceGapContext.reindex`).  Each item is
compiled in this repository (theorem named).

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-- **The source-gap clauses are invariant under relabelling**: if `t'` satisfies them along `h`
at the lost point `l`, the owner `o` and the lost top `r`, then `t'.reindex σ` satisfies them along
`h.trans σ⁻¹` at the lost point `σ⁻¹ l` and at the cells corresponding to `o` and `r`. -/
theorem IsSourceGapContextAt.reindex {K : ℕ} {t' : StageType.{u} α k} {σ : Equiv.Perm (Fin k)}
    {h : Fin n ↪ Fin k} {l : Fin k} {o' r' : Fin (t'.reindex σ).card}
    (hs : t'.IsSourceGapContextAt K h l (t'.toScheme.cellMap σ.toEmbedding o')
      (t'.toScheme.cellMap σ.toEmbedding r')) :
    (t'.reindex σ).IsSourceGapContextAt K (h.trans σ.symm.toEmbedding) (σ.symm l) o' r' := by
  have hscope (x : Fin (t'.reindex σ).card) (y : Fin k) :
      y ∈ (t'.reindex σ).toCellScheme.scope x ↔
        σ y ∈ t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding x) := by
    change y ∈ (t'.toCellScheme.scope (t'.toScheme.cellMap σ.toEmbedding x)).preimage
      σ.toEmbedding σ.toEmbedding.injective.injOn ↔ _
    rw [Finset.mem_preimage]
    rfl
  refine
    { notMem_range := fun ⟨i, hi⟩ ↦ hs.notMem_range ⟨i, by simpa using congrArg σ hi⟩
      topGrade_eq := (topGrade_reindex t' σ).trans hs.topGrade_eq
      scope_owner := Finset.eq_univ_of_forall fun y ↦ (hscope o' y).mpr
        (hs.scope_owner ▸ Finset.mem_univ _)
      grade_owner := hs.grade_owner
      label_owner := hs.label_owner
      label_lost := hs.label_lost
      mem_scope_lost := (hscope r' _).mpr (by simpa using hs.mem_scope_lost)
      gap_owner := (congrArg (visibilityReplace K K) (rowAt_reindex t' σ o' r')).trans_lt
        (hs.gap_owner.trans_eq (rowAt_reindex t' σ o' o').symm)
      gap_retained := fun a ha hla ↦
        (congrArg (visibilityReplace K K) (rowAt_reindex t' σ o' r')).trans_lt
          ((hs.gap_retained _ ha fun hm ↦ hla ((hscope a _).mpr (by simpa using hm))).trans_eq
            (rowAt_reindex t' σ o' a).symm) }

/-- **The source-gap context is invariant under relabelling**: if `t'` is a source-gap context of
grade `K` along `h`, then `t'.reindex σ` is one along `h.trans σ⁻¹`. -/
theorem IsSourceGapContext.reindex {K : ℕ} {t' : StageType.{u} α k} {h : Fin n ↪ Fin k}
    (hs : t'.IsSourceGapContext K h) (σ : Equiv.Perm (Fin k)) :
    (t'.reindex σ).IsSourceGapContext K (h.trans σ.symm.toEmbedding) := by
  obtain ⟨l, o, r, hs⟩ := hs
  have hsurj := t'.toScheme.surjective_cellMap_equiv σ
  obtain ⟨o', rfl⟩ := hsurj o
  obtain ⟨r', rfl⟩ := hsurj r
  exact ⟨σ.symm l, o', r', hs.reindex⟩

end StageType

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.DeterminationRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.CutoffStableRecovery
-- import VaughtConjecture.MainTheorem.CoatomDetermination
-- import VaughtConjecture.MainTheorem.CutoffCoatomRelabel
-- import VaughtConjecture.MainTheorem.ReceivingRoute
-- import VaughtConjecture.Stage.MarkedCapRelabel

/-!
# The receiving route from three finite statements about stage types

Roadmap, Layer 6 ("Status: the hypotheses of the main theorem"), for the receiving route
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_receivingModels'`); semantic contract,
items 5, 8 and 12.

The receiving route has three hypotheses: (R4), (R2) and (R3) for receiving models.  Each is
reduced here, by compiled implications, to an acquisition statement about models and a finite
statement about stage types of the shape "for every input, one carrier, and then every labelling in
a class".  Each item below is compiled in this repository (theorem named), unless marked
otherwise.

**The determination form**
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_determinations`).
The thin `ℵ₁` spectrum of the density sentence follows from:
* (R4): cutoff stable recovery for the graded cap calibration at every `ξ < ω₁`
  (`StageType.HasCutoffStableRecoverySchemes`, open; its acquisition is compiled,
  `Realization.IsModel.acquiresCalibratedContexts_gradedCap`);
* (R2): for a predicate `P₂` on contexts, residual acquisition (`Realization.ResidualAcquisition`)
  and cutoff determination (`Realization.CutoffDetermination`, open);
* (R3): for a predicate `P₃` on contexts, hollow acquisition at cover-hollowness at a block stage
  (`Realization.HollowAcquisition`) and hollow cutoff determination
  (`Realization.HollowCutoffDetermination`, open).
The predicates are parameters.  For (R2) the intended predicate is the source-gap context
(`StageType.IsSourceGapContext`) and for (R3) the marked-cap context
(`StageType.IsMarkedCapContext`); both acquisitions are compiled
(`Realization.residualAcquisition_isSourceGapContext`,
`Realization.hollowAcquisition_isMarkedCapContext`), and the instantiated form is
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap`.

**The coatom form**
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations`, and at the margin
calibration
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap_margin`).
The coatom forms are stronger hypotheses than the full forms: they imply them (compiled), and no
converse is claimed.
The same with the three finite statements in their coatom forms
(`StageType.HasCutoffFirstCoatomCompletions`, `Realization.CoatomCutoffDetermination`,
`Realization.HollowCoatomCutoffDetermination`, all open), in which the root lies in the first
coatom `Fin.castSuccEmb` of the context, the donor arrives through an arbitrary coface of the
coatom face, and the carrier completes the coatom pair.  For (R4) the reduction to the first
coatom is compiled (the graded cap calibration is invariant under relabelling,
`StageType.GradedCapCalibration.reindex`).
For (R2) and (R3) the reduction asks that the roots of the contexts are never onto and that the
predicate is invariant under relabelling the points of the context; for the marked-cap context the
two are compiled (`StageType.IsMarkedCapContext.not_surjective`,
`StageType.IsMarkedCapContext.reindex`), so its coatom form needs only the hollow acquisition and
the hollow coatom cutoff determination
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap`).

**Not claimed.**  None of the finite statements is proved for the intended inputs, so the spectrum
is not proved here.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Ordinal hiding univ

namespace MainTheorem

open FirstOrder Language baseLanguage Realization StageType

/-- **The thin `ℵ₁` spectrum from the determination statements**: the density sentence has exactly
`ℵ₁` classes of models coded on `ℕ` and no perfect set of pairwise nonisomorphic ones, conditional
on the following hypotheses, for predicates `P₂` and `P₃` on contexts:
* (R4): cutoff stable recovery for the graded cap calibration at every `ξ < ω₁` (`h4`);
* (R2): residual acquisition for `P₂` (`hacq₂`) and cutoff determination for `P₂` (`h2`);
* (R3): hollow acquisition at cover-hollowness at a block stage for `P₃` (`hacq₃`) and hollow
  cutoff determination for `P₃` (`h3`).
No hypothesis is proved here.  Through
`Expansion.ReceivingStableCappedReceiving.of_hasCutoffStableRecoverySchemes_gradedCap`,
`Realization.receivingResidualReceiving_of_cutoffDetermination` and
`Realization.receivingHollowReceiving_of_cutoffDetermination`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_determinations
    {P₂ : ∀ {α : Ordinal.{0}} {n k : ℕ}, ℕ → StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    {P₃ : ∀ {α : Ordinal.{0}} {n k : ℕ}, StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    (h4 : ∀ ξ < ω₁, HasCutoffStableRecoverySchemes.{0} ξ (GradedCapCalibration.{0} ξ))
    (hacq₂ : ResidualAcquisition.{0, 0} P₂) (h2 : CutoffDetermination.{0} P₂)
    (hacq₃ : HollowAcquisition.{0, 0} IsCoverHollowAtBlock P₃)
    (h3 : HollowCutoffDetermination.{0} P₃) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_receivingModels'
    (.of_hasCutoffStableRecoverySchemes_gradedCap h4)
    (receivingResidualReceiving_of_cutoffDetermination hacq₂ h2)
    (receivingHollowReceiving_of_cutoffDetermination hacq₃ h3)

/-- **The thin `ℵ₁` spectrum from the determination statements, with the marked-cap context**:
`densitySentence_hasThinAlephOneSpectrum_of_determinations` with `P₃` the marked-cap context
(`StageType.IsMarkedCapContext`).  Its hollow acquisition (`hacq₃`) is a hypothesis here. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_determinations_markedCap
    {P₂ : ∀ {α : Ordinal.{0}} {n k : ℕ}, ℕ → StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    (h4 : ∀ ξ < ω₁, HasCutoffStableRecoverySchemes.{0} ξ (GradedCapCalibration.{0} ξ))
    (hacq₂ : ResidualAcquisition.{0, 0} P₂) (h2 : CutoffDetermination.{0} P₂)
    (hacq₃ : HollowAcquisition.{0, 0} IsCoverHollowAtBlock fun t' h ↦ t'.IsMarkedCapContext h)
    (h3 : HollowCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_determinations h4 hacq₂ h2 hacq₃ h3

/-- **The thin `ℵ₁` spectrum from the coatom forms**: the conclusion of
`densitySentence_hasThinAlephOneSpectrum_of_determinations` with the three finite statements in
their coatom forms, conditional on:
* (R4): cutoff completions at the first coatom for the graded cap calibration at every `ξ < ω₁`
  (`h4`);
* (R2): residual acquisition for `P₂` (`hacq₂`), coatom cutoff determination for `P₂` (`h2`), roots
  of `P₂`-contexts never onto (`hns₂`) and `P₂` invariant under relabelling (`hinv₂`);
* (R3): hollow acquisition for `P₃` (`hacq₃`), hollow coatom cutoff determination for `P₃` (`h3`),
  roots never onto (`hns₃`) and invariance under relabelling (`hinv₃`).
The coatom extension property used by the reductions is compiled. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations
    {P₂ : ∀ {α : Ordinal.{0}} {n k : ℕ}, ℕ → StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    {P₃ : ∀ {α : Ordinal.{0}} {n k : ℕ}, StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapCalibration.{0} ξ))
    (hacq₂ : ResidualAcquisition.{0, 0} P₂) (h2 : CoatomCutoffDetermination.{0} P₂)
    (hns₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k),
      P₂ K t' h → ¬ Function.Surjective h)
    (hinv₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P₂ K t' h → P₂ K (t'.reindex σ) (h.trans σ.symm.toEmbedding))
    (hacq₃ : HollowAcquisition.{0, 0} IsCoverHollowAtBlock P₃)
    (h3 : HollowCoatomCutoffDetermination.{0} P₃)
    (hns₃ : ∀ ⦃α : Ordinal.{0}⦄ ⦃n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k),
      P₃ t' h → ¬ Function.Surjective h)
    (hinv₃ : ∀ ⦃α : Ordinal.{0}⦄ ⦃n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P₃ t' h → P₃ (t'.reindex σ) (h.trans σ.symm.toEmbedding)) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_determinations
    (fun ξ hξ ↦ (h4 ξ hξ).hasCutoffStableRecoverySchemes_gradedCap)
    hacq₂ (h2.cutoffDetermination hns₂ hinv₂) hacq₃ (h3.hollowCutoffDetermination hns₃ hinv₃)

/-- **The thin `ℵ₁` spectrum from the coatom forms, with the marked-cap context**:
`densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations` with `P₃` the marked-cap context
(`StageType.IsMarkedCapContext`), whose roots are never onto
(`StageType.IsMarkedCapContext.not_surjective`) and which is invariant under relabelling
(`StageType.IsMarkedCapContext.reindex`).  Its hollow acquisition (`hacq₃`) is a hypothesis
here. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap
    {P₂ : ∀ {α : Ordinal.{0}} {n k : ℕ}, ℕ → StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapCalibration.{0} ξ))
    (hacq₂ : ResidualAcquisition.{0, 0} P₂) (h2 : CoatomCutoffDetermination.{0} P₂)
    (hns₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k),
      P₂ K t' h → ¬ Function.Surjective h)
    (hinv₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P₂ K t' h → P₂ K (t'.reindex σ) (h.trans σ.symm.toEmbedding))
    (hacq₃ : HollowAcquisition.{0, 0} IsCoverHollowAtBlock fun t' h ↦ t'.IsMarkedCapContext h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations h4 hacq₂ h2 hns₂ hinv₂ hacq₃ h3
    (fun _ _ _ _ _ ht ↦ ht.not_surjective) fun _ _ _ _ _ σ ht ↦ ht.reindex σ

/-- **The thin `ℵ₁` spectrum from the coatom forms at the margin calibration, with the marked-cap
context**: `densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap` with (R4)
asked only at the inputs of the margin calibration (`StageType.GradedCapMarginCalibration`), whose
acquisition is compiled (`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`). -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap_margin
    {P₂ : ∀ {α : Ordinal.{0}} {n k : ℕ}, ℕ → StageType.{0} α k → (Fin n ↪ Fin k) → Prop}
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (hacq₂ : ResidualAcquisition.{0, 0} P₂) (h2 : CoatomCutoffDetermination.{0} P₂)
    (hns₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k),
      P₂ K t' h → ¬ Function.Surjective h)
    (hinv₂ : ∀ ⦃α : Ordinal.{0}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{0} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P₂ K t' h → P₂ K (t'.reindex σ) (h.trans σ.symm.toEmbedding))
    (hacq₃ : HollowAcquisition.{0, 0} IsCoverHollowAtBlock fun t' h ↦ t'.IsMarkedCapContext h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_receivingModels'
    (.of_hasCutoffStableRecoverySchemes_gradedCapMargin fun ξ hξ ↦
      (h4 ξ hξ).hasCutoffStableRecoverySchemes_gradedCapMargin)
    (receivingResidualReceiving_of_cutoffDetermination hacq₂ (h2.cutoffDetermination hns₂ hinv₂))
    (receivingHollowReceiving_of_cutoffDetermination hacq₃
      (h3.hollowCutoffDetermination (fun _ _ _ _ _ ht ↦ ht.not_surjective)
        fun _ _ _ _ _ σ ht ↦ ht.reindex σ))

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.SourceGapMarkedCapRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.MarkedCarrierAcquisition
-- import VaughtConjecture.Continuation.SourceGapContextRelabel
-- import VaughtConjecture.MainTheorem.DeterminationRoute

/-!
# The receiving route from three finite coatom statements

Roadmap, Layer 6 ("Status: the hypotheses of the main theorem"), for the receiving route
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_receivingModels'`); semantic contract,
items 5, 8 and 12.

**The main theorem from three finite statements**
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap`).
The thin `ℵ₁` spectrum of the density sentence follows from exactly three finite statements about
stage types, each open.  The coatom forms are stronger than the full forms
(`Realization.CutoffDetermination`, `Realization.HollowCutoffDetermination`,
`StageType.HasCutoffStableRecoverySchemes`): they imply them, and no converse is claimed.  The
(R2) coatom form quantifies over every coface `tb` of the coatom face, also of top grade above
`K`; the form restricted to `tb` of top grade at most `K`
(`Realization.BoundedCoatomCutoffDetermination`) gives cutoff determination for every predicate
whose contexts of grade `K` have top grade at most `K`, whose roots are never onto, and which is
invariant under relabelling the points of the context with the root relabelled along, through the
truncation of the pinned extension above `K`
(`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination`, in
`VaughtConjecture.MainTheorem.BoundedCoatomDetermination`); the three premises are compiled for the
source-gap context (`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination_sourceGap`).
* (R4): cutoff completions at the first coatom for the graded cap calibration at every `ξ < ω₁`
  (`StageType.HasCutoffFirstCoatomCompletions`);
* (R2): coatom cutoff determination for the source-gap context
  (`Realization.CoatomCutoffDetermination`, `StageType.IsSourceGapContext`);
* (R3): hollow coatom cutoff determination for the marked-cap context
  (`Realization.HollowCoatomCutoffDetermination`, `StageType.IsMarkedCapContext`).
Everything else is compiled in this repository (theorem named):
* the acquisitions: `Realization.residualAcquisition_isSourceGapContext` and
  `Realization.hollowAcquisition_isMarkedCapContext`, and for (R4)
  `Realization.IsModel.acquiresCalibratedContexts_gradedCap`;
* the roots of the contexts are not onto: `StageType.not_isSourceGapContext_of_surjective` and
  `StageType.IsMarkedCapContext.not_surjective`;
* the contexts are invariant under relabelling: `StageType.IsSourceGapContext.reindex` and
  `StageType.IsMarkedCapContext.reindex`;
* the coatom extension property at every stage that is zero or a limit:
  `StageType.hasCoatomExtensions`.

**Not claimed.**  None of the three finite statements is proved, so the spectrum is not proved
here.

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

namespace VaughtConjecture.MainTheorem

open FirstOrder Language baseLanguage Realization StageType
open Ordinal hiding univ

/-- **The thin `ℵ₁` spectrum from three finite coatom statements**: the density sentence has exactly
`ℵ₁` classes of models coded on `ℕ` and no perfect set of pairwise nonisomorphic ones, conditional
on exactly three finite statements about stage types, none proved:
* (R4): cutoff completions at the first coatom for the graded cap calibration at every `ξ < ω₁`
  (`h4`);
* (R2): coatom cutoff determination for the source-gap context (`h2`);
* (R3): hollow coatom cutoff determination for the marked-cap context (`h3`).
The acquisitions, the side conditions on the contexts and the coatom extension property are
compiled. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapCalibration.{0} ξ))
    (h2 : CoatomCutoffDetermination.{0} fun K t' h ↦ t'.IsSourceGapContext K h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap h4
    residualAcquisition_isSourceGapContext h2
    (fun _ _ _ _ _ _ hs hh ↦ not_isSourceGapContext_of_surjective hh hs)
    (fun _ _ _ _ _ _ σ hs ↦ hs.reindex σ) hollowAcquisition_isMarkedCapContext h3

/-- **The thin `ℵ₁` spectrum from three finite coatom statements, with the calibration margin**:
`densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap` with (R4)
asked only at the inputs of the margin calibration (`StageType.GradedCapMarginCalibration`: an
offset `R < N` above `γ` and a marker in the block of `λ_ξ`).  This (R4) hypothesis is implied
by the one of the graded cap form
(`StageType.HasCutoffFirstCoatomCompletions.gradedCapMargin`), and no converse is claimed, so this
theorem implies the graded cap form.  The acquisition of the margin calibration is
compiled (`Realization.IsModel.acquiresCalibratedContexts_gradedCapMargin`). -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap_margin
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapMarginCalibration.{0} ξ))
    (h2 : CoatomCutoffDetermination.{0} fun K t' h ↦ t'.IsSourceGapContext K h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_markedCap_margin h4
    residualAcquisition_isSourceGapContext h2
    (fun _ _ _ _ _ _ hs hh ↦ not_isSourceGapContext_of_surjective hh hs)
    (fun _ _ _ _ _ _ σ hs ↦ hs.reindex σ) hollowAcquisition_isMarkedCapContext h3

end VaughtConjecture.MainTheorem

end

-- VaughtConjecture.MainTheorem.SourceGapLastRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.SourceGapMarkedCapRoute

/-!
# The receiving route with the lost point last

Roadmap, Layer 6 ("Status: the hypotheses of the main theorem"), for the receiving route
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_receivingModels'`); semantic contract,
items 5 and 8.

The (R2) hypothesis of the main theorem from three finite coatom statements
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap`)
is coatom cutoff determination (`Realization.CoatomCutoffDetermination`) for the source-gap context
(`StageType.IsSourceGapContext`).  Its coatom form puts the root in the first coatom, so it asks
determination also at contexts whose lost point lies on the first coatom.  This file asks it only
at the source-gap contexts whose lost point is the last point (`StageType.IsSourceGapContextLast`).
Each item is compiled in this repository (theorem named).

* **The reduction**
  (`Realization.FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`, and for
  the coatom form
  `Realization.CoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`):
  cutoff determination at the first coatom for `IsSourceGapContextLast` gives cutoff determination
  for the source-gap contexts with the coatom off the lost point closed
  (`StageType.IsSourceGapContextOff`).  That coatom is closed by hypothesis; the transposition of
  the lost point with the last point only moves it to the coordinate first coatom
  (`Fin.castSuccEmb`), and makes the context one with the lost point last
  (`Realization.FirstCoatomCutoffDetermination.exists_coface_reindex`).  A relabelling
  never makes a coatom closed that is not.
* **The acquisition** (`Realization.residualAcquisition_isSourceGapContextOff`, in
  `VaughtConjecture.Continuation.SourceGapContext`): the acquired source-gap contexts have the lost
  point last, and their first coatom is the face of first loss, which is closed by the first-loss
  construction.
* **The main theorem from three finite statements, lost point last** (in `MainTheorem`,
  `densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGapLast_markedCap`), with
  (R4) and (R3) as in the source-gap form.  Its (R2) hypothesis is implied by the (R2)
  hypothesis of the source-gap form
  (`Realization.CoatomCutoffDetermination.isSourceGapContextLast`); no converse is claimed.

The reduction does not extend to the source-gap form by a relabelling.  The closed coatoms of a
context are the complements `univ.erase a` of the extreme points `a` of its plan
(`StageType.isPlan`, `Geometry.mem_extremes`, `StageType.erase_mem_faces_iff_mem_extremes`), at
most two (`Geometry.IsPlan.card_extremes_le_two`).  At a context none of whose witnessing lost
points is extreme, the coatom off each lost point is not closed: a relabelling can move it to the
coordinate first coatom but cannot make it closed, and the coatom form is asked only where the
first coatom is closed.  There the source-gap form asks determination with every witnessing lost
point on a closed first coatom, and this file does not reduce that to the form with the lost point
last.

**Not claimed.**  Coatom cutoff determination for `IsSourceGapContextLast` is not proved, and this
file proves neither (R4) nor (R3) in the forms it asks, so the spectrum is not proved through this
route.  The main theorem is proved through the replicated levels
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels`, in
`VaughtConjecture.MainTheorem.GrowthLevelRoute`).

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe u

namespace VaughtConjecture

open Finset

namespace Realization

/-- **The coatom form with the lost point last is implied by the source-gap coatom form**:
`CoatomCutoffDetermination.mono` with `StageType.IsSourceGapContextLast.isSourceGapContext`. -/
theorem CoatomCutoffDetermination.isSourceGapContextLast
    (hdet : CoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h) :
    CoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h :=
  hdet.mono fun _ _ _ _ _ _ hs ↦ hs.isSourceGapContext

/-- **Cutoff determination with the coatom off the lost point closed, from cutoff determination at
the first coatom with the lost point last**: relabel the context by the transposition `σ` of the
lost point `l` with the last point.  The relabelled context has the lost point last, its root
avoids the last point, and its coordinate first coatom is the image of the complement of `l`,
which is closed by the hypothesis (`IsSourceGapContextOff`); the transposition only moves it to the
coordinate position.  The form at the first coatom applies there
(`FirstCoatomCutoffDetermination.exists_coface_reindex`). -/
theorem FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff
    (hdet : FirstCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextOff K h where
  exists_coface α K n k t' h hα ht' hP t ht d hd hdK := by
    obtain ⟨l, o, r, hs, hface⟩ := hP
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := l.2; omega⟩
    set σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap l (Fin.last j) with hσ
    -- relabelled by `σ`, the context has the lost point last
    have hsurj := t'.toScheme.surjective_cellMap_equiv σ
    obtain ⟨o', rfl⟩ := hsurj o
    obtain ⟨r', rfl⟩ := hsurj r
    have hs' := hs.reindex (σ := σ)
    rw [show σ.symm l = Fin.last j by simp [hσ]] at hs'
    -- the relabelled root avoids the last point, so it lies in the first coatom
    have hne (i : Fin n) : (h.trans σ.symm.toEmbedding) i ≠ Fin.last j :=
      fun hi ↦ hs'.notMem_range ⟨i, hi⟩
    let g : Fin n ↪ Fin j :=
      ⟨fun i ↦ ((h.trans σ.symm.toEmbedding) i).castPred (hne i), fun a b hab ↦
        (h.trans σ.symm.toEmbedding).injective (by simpa using congrArg Fin.castSucc hab)⟩
    have hg : g.trans Fin.castSuccEmb = h.trans σ.symm.toEmbedding :=
      Function.Embedding.ext fun i ↦ by simp [g]
    have hroot : (g.trans Fin.castSuccEmb).trans σ.toEmbedding = h := by
      rw [hg]
      exact Function.Embedding.ext fun i ↦ by simp
    -- the first coatom of the relabelled context is the complement of `l`
    have hcoatom : univ.map (Fin.castSuccEmb.trans σ.toEmbedding) = univ.erase l := by
      rw [← Finset.map_map, ← erase_cons (s := univ.map Fin.castSuccEmb) (a := Fin.last j)
        (by simp [Fin.castSucc_ne_last]), ← Fin.univ_castSuccEmb, map_erase, map_univ_equiv]
      simp [hσ]
    have hp : StageType.restrictFace Fin.castSuccEmb (t'.reindex σ) =
        some (t'.comap (Fin.castSuccEmb.trans σ.toEmbedding) (hcoatom ▸ hface)) := by
      rw [StageType.restrictFace_reindex]
      exact StageType.restrictFace_of_mem t' _ _
    have := hdet.exists_coface_reindex hα ht' σ ⟨Fin.last j, o', r', by simp, hg ▸ hs'⟩ hp
      (hroot ▸ ht) hd hdK
    rwa [hroot] at this

/-- **Cutoff determination with the coatom off the lost point closed, from the coatom form with
the lost point last**: `FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`
through `CoatomCutoffDetermination.firstCoatom`. -/
theorem CoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff
    (hdet : CoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextOff K h :=
  hdet.firstCoatom.cutoffDetermination_isSourceGapContextOff

end Realization

namespace MainTheorem

open FirstOrder Language baseLanguage Realization StageType
open Ordinal hiding univ

/-- **The thin `ℵ₁` spectrum from three finite coatom statements, lost point last**: the density
sentence has exactly `ℵ₁` classes of models coded on `ℕ` and no perfect set of pairwise
nonisomorphic ones, conditional on exactly three finite statements about stage types, none proved:
* (R4): cutoff completions at the first coatom for the graded cap calibration at every `ξ < ω₁`
  (`h4`);
* (R2): coatom cutoff determination for the source-gap context with the lost point last
  (`StageType.IsSourceGapContextLast`, `h2`);
* (R3): hollow coatom cutoff determination for the marked-cap context (`h3`).
As `densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGap_markedCap`, whose
(R2) hypothesis implies `h2` (`Realization.CoatomCutoffDetermination.isSourceGapContextLast`).
The acquisition `Realization.residualAcquisition_isSourceGapContextOff` and the reduction
`Realization.CoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff` are compiled. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGapLast_markedCap
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapCalibration.{0} ξ))
    (h2 : CoatomCutoffDetermination.{0} fun K t' h ↦ t'.IsSourceGapContextLast K h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_determinations
    (fun ξ hξ ↦ (h4 ξ hξ).hasCutoffStableRecoverySchemes_gradedCap)
    residualAcquisition_isSourceGapContextOff h2.cutoffDetermination_isSourceGapContextOff
    hollowAcquisition_isMarkedCapContext
    (h3.hollowCutoffDetermination (fun _ _ _ _ _ ht ↦ ht.not_surjective)
      fun _ _ _ _ _ σ ht ↦ ht.reindex σ)

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.BoundedCoatomDetermination
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.MainTheorem.SourceGapLastRoute

/-!
# Bounded pinned extensions and the bounded coatom form of (R2)

Roadmap, Layer 3 ((R2) of the table of 3.4, and 3.4: the exact pinned extension); semantic
contract, item 5.

**The bounded pinned extension** (`StageType.exists_pinned_extension_topGrade_le`, in
`VaughtConjecture.MainTheorem.CoatomExtensionTheorem`).  At a limit stage, for a legal `P` of top
grade at most `K`, a closed face `f` of `P` with restriction `p`, and a legal coface `d` of `p` of
top grade at most `K`, some legal one-point extension `Q` of `P` of top grade at most `K` has the
face `d` along `extendByLast f`: the exact pinned extension truncated above `K`
(`StageType.exists_truncation_topGrade_le`, in `VaughtConjecture.Continuation.TopGradeTruncation`:
capping above `K`, `StageType.capAbove`, at a cap above every label other than `⊤`, keeps both
faces literally, labels above `K` included).  Nothing about the coding of the rows is used.

**The bounded coatom form of (R2)** (`Realization.BoundedCoatomCutoffDetermination`).  The coatom
form (`Realization.CoatomCutoffDetermination`) asks determination for every legal coface `tb` of
the coatom face, also of top grade above `K`.  The bounded form asks it only for `tb` of top grade
at most `K`; it is implied by the coatom form
(`Realization.CoatomCutoffDetermination.boundedCoatom`), and no converse is claimed.  The
reduction of the coatom form uses one `tb` only, the exact pinned extension of the coatom face
along the root and the donor (`Realization.exists_mem_cofaces_restrictFace_eq`), and does not use
that the chosen coface has face `tb` (the clause is dropped in
`Realization.CoatomCutoffDetermination.exists_coface_castSucc`).  So the bounded pinned extension
replaces that `tb` by one of top grade at most `K` whenever the coatom face has top grade at most
`K` (`Realization.exists_mem_cofaces_restrictFace_eq_topGrade_le`), and the bounded form gives
cutoff determination at the first coatom for every predicate `P` whose contexts have top grade at
most `K` (`Realization.BoundedCoatomCutoffDetermination.firstCoatom`); the coatom face of such a
context has top grade at most `K` (`StageType.topGrade_le_of_restrictFace`).  Cutoff
determination follows by relabelling as for the coatom form
(`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination`).

**Source-gap contexts.**  A source-gap context of grade `K` has top grade `K`
(`StageType.IsSourceGapContext.topGrade_eq`, in `VaughtConjecture.Continuation.SourceGapContext`),
so its coatom face has top grade at most `K`
(`StageType.IsSourceGapContext.topGrade_le_of_restrictFace`).  Hence:
* the bounded coatom form with the lost point last gives cutoff determination with the coatom off
  the lost point closed
  (`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`, by the
  transposition of
  `Realization.FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`), and (R2)
  for receiving models through the compiled acquisition with the first coatom closed
  (`Realization.receivingResidualReceiving_of_boundedCoatom_sourceGapLast`);
* the bounded coatom form for source-gap contexts gives cutoff determination for them
  (`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination_sourceGap`);
* the main theorem with (R2) in the bounded form with the lost point last
  (`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_boundedCoatom_sourceGapLast_markedCap`).

**Not claimed here.**  That the bounded coatom form holds for the source-gap contexts.  With the
lost point last it is compiled (`Realization.boundedCoatomCutoffDetermination_sourceGapLast`, from
LOW displays, in `VaughtConjecture.MainTheorem.LowPaddedRoute`); for `IsSourceGapContext` it is
not proved.

## Placement

This file belongs to Layer 3 of `roadmap/README.md`.

-/

universe u w

namespace VaughtConjecture

open Finset Label

namespace Realization

open StageType

variable {α : Ordinal.{u}} {n k : ℕ}

/-! ### The bounded coatom form -/

/-- **A coface of top grade at most `K` of the coatom face through the donor**: the statement of
`exists_mem_cofaces_restrictFace_eq` with a coface of top grade at most `K`, when the coatom face
and the donor have top grade at most `K` (the bounded pinned extension). -/
theorem exists_mem_cofaces_restrictFace_eq_topGrade_le (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {g : Fin n ↪ Fin k} {t : StageType.{u} α n}
    (ht : restrictFace (g.trans Fin.castSuccEmb) t' = some t) {d : StageType.{u} α (n + 1)}
    (hd : d ∈ t.cofaces) {K : ℕ} (hpK : p.topGrade ≤ K) (hdK : d.topGrade ≤ K) :
    ∃ tb ∈ p.cofaces, restrictFace (extendByLast g) tb = some d ∧ tb.topGrade ≤ K := by
  have hpt : restrictFace g p = some t := (restrictFace_trans t' _ g hp).trans ht
  obtain ⟨tb, htb, htbp, htbd, htbK⟩ := exists_pinned_extension_topGrade_le hα
    (ht'.restrictFace _ hp) hpt hd.1 hd.2 hpK hdK
  exact ⟨tb, ⟨htb, htbp⟩, htbd, htbK⟩

/-- **Bounded coatom cutoff determination** for `P`: the statement of
`CoatomCutoffDetermination` with the coface `tb` of the coatom face of top grade at most `K`.  At
a limit stage, over every legal `t'` on `k + 1` points with `P K t' (g.trans Fin.castSuccEmb)` and
face `p` along `Fin.castSuccEmb`, for every legal coface `tb` of `p` of top grade at most `K` whose
face along `g` followed by the new point is a donor `d` (of top grade at most `K`, as a face of
`tb`, `StageType.topGrade_le_of_restrictFace`), some coface `D'`
of `t'` with face `tb` along `extendByLast Fin.castSuccEmb` and some permitted cutoff `δ`
determine `d` over `t'` along `g.trans Fin.castSuccEmb` within the receiving family of `D'` at
`δ`.  The order of the quantifiers: the context `t'`, the root `g` and the coatom face `p` first;
then the coface `tb` with its bound; then the donor `d`; and only then the coface
`D'` and the cutoff `δ`, which may depend on all of them, and not on any member of the receiving
family.  Implied by the coatom form (`CoatomCutoffDetermination.boundedCoatom`).  Not proved for
any `P` here. -/
structure BoundedCoatomCutoffDetermination
    (P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop) :
    Prop where
  /-- Every donor through a coface of top grade at most `K` of the coatom face is determined at a
  cutoff. -/
  exists_coface ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α (k + 1))
    (g : Fin n ↪ Fin k) (p : StageType.{u} α k) :
    Order.IsSuccLimit α → t'.IsLegal → P K t' (g.trans Fin.castSuccEmb) →
      restrictFace Fin.castSuccEmb t' = some p → ∀ tb ∈ p.cofaces, tb.topGrade ≤ K →
        ∀ d : StageType.{u} α (n + 1), restrictFace (extendByLast g) tb = some d →
          ∃ D' ∈ t'.cofaces, restrictFace (extendByLast Fin.castSuccEmb) D' = some tb ∧
            ∃ δ : Label.{u}, IsPermittedCutoff α δ ∧
              IsDeterminedWithin (receivingFamily D' δ) t' (g.trans Fin.castSuccEmb) d

variable {P : ∀ {α : Ordinal.{u}} {n k : ℕ}, ℕ → StageType.{u} α k → (Fin n ↪ Fin k) → Prop}

/-- **The coatom form implies the bounded coatom form**: forget the cofaces `tb` of top grade
above `K`; the donor, a face of `tb`, has top grade at most `K`. -/
theorem CoatomCutoffDetermination.boundedCoatom (hdet : CoatomCutoffDetermination.{u} P) :
    BoundedCoatomCutoffDetermination.{u} P where
  exists_coface _ _ _ _ t' g p hα ht' hP hp tb htb htbK d htbd :=
    hdet.exists_coface t' g p hα ht' hP hp tb htb d htbd
      ((topGrade_le_of_restrictFace htbd).trans htbK)

/-- **Cutoff determination at the first coatom from the bounded coatom form**, for a predicate
`P` whose contexts of grade `K` have top grade at most `K` (`hK`).  For each input of cutoff
determination at the first coatom (context `t'`, root `g`, coatom face `p`, face `t` along the
root, donor `d` of top grade at most `K`): the coatom face has top grade at most `K` (by `hK` and
`StageType.topGrade_le_of_restrictFace`), so the bounded pinned extension gives one coface `tb` of
`p` of top grade at most `K` with face `d`; the bounded form at that `tb` gives `D'` and `δ`, and
the clause that `D'` has face `tb` is dropped. -/
theorem BoundedCoatomCutoffDetermination.firstCoatom
    (hdet : BoundedCoatomCutoffDetermination.{u} P)
    (hK : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P K t' h → t'.topGrade ≤ K) :
    FirstCoatomCutoffDetermination.{u} P where
  exists_coface _ _ _ _ t' g p hα ht' hP hp _ ht d hd hdK := by
    obtain ⟨tb, htb, htbd, htbK⟩ := exists_mem_cofaces_restrictFace_eq_topGrade_le hα ht' hp ht hd
      ((topGrade_le_of_restrictFace hp).trans (hK _ _ hP)) hdK
    obtain ⟨D', hD', -, hrest⟩ := hdet.exists_coface t' g p hα ht' hP hp tb htb htbK d htbd
    exact ⟨D', hD', hrest⟩

/-- **Cutoff determination from the bounded coatom form**, for a predicate `P` whose contexts of
grade `K` have top grade at most `K` (`hK`), whose roots are never onto (`hns`), and which is
invariant under relabelling the points of the context, with the root relabelled along (`hinv`). -/
theorem BoundedCoatomCutoffDetermination.cutoffDetermination
    (hdet : BoundedCoatomCutoffDetermination.{u} P)
    (hK : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P K t' h → t'.topGrade ≤ K)
    (hns : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k),
      P K t' h → ¬ Function.Surjective h)
    (hinv : ∀ ⦃α : Ordinal.{u}⦄ ⦃K n k : ℕ⦄ (t' : StageType.{u} α k) (h : Fin n ↪ Fin k)
      (σ : Equiv.Perm (Fin k)), P K t' h → P K (t'.reindex σ) (h.trans σ.symm.toEmbedding)) :
    CutoffDetermination.{u} P :=
  (hdet.firstCoatom hK).cutoffDetermination hns hinv

/-! ### Source-gap contexts -/

/-- **Cutoff determination with the coatom off the lost point closed, from the bounded coatom form
with the lost point last**: the contexts have top grade `K`, and the lost point is transposed with
the last point (`FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`). -/
theorem BoundedCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff
    (hdet : BoundedCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextOff K h :=
  FirstCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff
    (hdet.firstCoatom fun _ _ _ _ _ _ hs ↦ hs.topGrade_eq.le)

/-- **Cutoff determination for source-gap contexts from the bounded coatom form.** -/
theorem BoundedCoatomCutoffDetermination.cutoffDetermination_sourceGap
    (hdet : BoundedCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h) :
    CutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContext K h :=
  hdet.cutoffDetermination (fun _ _ _ _ _ _ hs ↦ hs.topGrade_eq.le)
    (fun _ _ _ _ _ _ hs hh ↦ not_isSourceGapContext_of_surjective hh hs)
    fun _ _ _ _ _ _ σ hs ↦ hs.reindex σ

/-- **(R2) for receiving models from the bounded coatom form with the lost point last**: the
acquisition with the first coatom closed (`residualAcquisition_isSourceGapContextOff`) and
`BoundedCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`. -/
theorem receivingResidualReceiving_of_boundedCoatom_sourceGapLast
    (hdet : BoundedCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h) :
    ReceivingResidualReceiving.{u, w} :=
  receivingResidualReceiving_of_cutoffDetermination residualAcquisition_isSourceGapContextOff
    hdet.cutoffDetermination_isSourceGapContextOff

end Realization

namespace MainTheorem

open FirstOrder Language baseLanguage Realization StageType
open Ordinal hiding univ

/-- **The thin `ℵ₁` spectrum from three finite statements, (R2) bounded with the lost point
last**: as
`densitySentence_hasThinAlephOneSpectrum_of_coatomDeterminations_sourceGapLast_markedCap`, with
(R2) asked only for the cofaces of the coatom face of top grade at most `K`:
* (R4): cutoff completions at the first coatom for the graded cap calibration at every `ξ < ω₁`
  (`h4`);
* (R2): bounded coatom cutoff determination for the source-gap context with the lost point last
  (`h2`);
* (R3): hollow coatom cutoff determination for the marked-cap context (`h3`).
None of the three is proved here.  The reduction of (R2) is
`Realization.BoundedCoatomCutoffDetermination.cutoffDetermination_isSourceGapContextOff`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_boundedCoatom_sourceGapLast_markedCap
    (h4 : ∀ ξ < ω₁, HasCutoffFirstCoatomCompletions.{0} ξ (GradedCapCalibration.{0} ξ))
    (h2 : BoundedCoatomCutoffDetermination.{0} fun K t' h ↦ t'.IsSourceGapContextLast K h)
    (h3 : HollowCoatomCutoffDetermination.{0} fun t' h ↦ t'.IsMarkedCapContext h) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_determinations
    (fun ξ hξ ↦ (h4 ξ hξ).hasCutoffStableRecoverySchemes_gradedCap)
    residualAcquisition_isSourceGapContextOff h2.cutoffDetermination_isSourceGapContextOff
    hollowAcquisition_isMarkedCapContext
    (h3.hollowCutoffDetermination (fun _ _ _ _ _ ht ↦ ht.not_surjective)
      fun _ _ _ _ _ σ ht ↦ ht.reindex σ)

end MainTheorem

end VaughtConjecture

end

-- VaughtConjecture.MainTheorem.LowDisplayRoute
section
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
-- import VaughtConjecture.Continuation.LowLayer
-- import VaughtConjecture.MainTheorem.BoundedCoatomDetermination

/-!
# (R2) for receiving models from LOW displays at source-gap contexts

Roadmap, Layer 3 ((R2) of the table of 3.4, the LOW construction of 3.3) and Layer 6 ("Status:
the hypotheses of the main theorem"); semantic contract, items 4, 5 and 8.

**LOW displays at source-gap contexts** (`StageType.HasLowDisplays`, a statement about stage
types; proved by `StageType.hasLowDisplays_of_padded` in
`VaughtConjecture.MainTheorem.LowPaddedRoute`).  At a limit stage, every LOW family
(`StageType.IsLowFamily`: a legal source-gap context `t'` of grade `K` on `k + 1` points with the
lost point last, along `Fin.castSuccEmb` at
`Fin.last k`, with coatom face `p` along `Fin.castSuccEmb`, and a legal coface `tb` of `p` of top
grade at most `K`) has a LOW display (`StageType.IsLowDisplay`) at a
threshold occurring at the stage: a legal `D` on `k + 2` points with faces `t'` and `tb`, such
that every lawful section of the rows of `D` with the private face literal and the observation of
`D` at a cutoff above the threshold has the donor face literal.  The separated form
(`StageType.HasSeparatedLowDisplays`, the separator and its reading, [Kni26, §3.3]) implies it
(`StageType.HasSeparatedLowDisplays.hasLowDisplays`, compiled in this repository), and the
controller form (`StageType.HasControlledLowDisplays`: the separator reading through the rows of
the cells of graded index `(univ, K)`, `StageType.IsControllerReading`) implies the separated form
(`StageType.HasControlledLowDisplays.hasSeparatedLowDisplays`, compiled in this repository).  In
the controller form no lawful section of the display enters: a lawful section `q` with the
private tops literal is `σ` of the row of some controller up to grade `K`
(`StageType.exists_controller`, from completeness, availability and locality).  LOW layers
(`StageType.HasLowLayers`: every controller of grade `K` carries a LOW profile, read by its row
at the other cells and at agreement heights at the controllers, `StageType.IsLowLayer`) give the
controller form (`StageType.HasLowLayers.hasControlledLowDisplays`, compiled in this repository).

**The bounded coatom form from LOW displays**
(`Realization.BoundedCoatomCutoffDetermination.of_hasLowDisplays`, compiled in this repository).
For the input of the bounded coatom form at a source-gap context with the lost point last (the
context `t'`, its root `g.trans Fin.castSuccEmb`, its coatom face `p`, a coface `tb` of `p` of top
grade at most `K`, and the face `d` of `tb` along `extendByLast g`), the LOW display `D'` of
`(t', tb)` is the coface, with face `tb`, and a permitted cutoff above its threshold
(`StageType.IsLowDisplay.exists_cutoff`) determines `d`: every member of the receiving family of
`D'` at that cutoff with face `t'` has face `tb` (`StageType.IsLowDisplay.isDeterminedWithin`),
hence face `d` along `extendByLast g` followed by the root.

**(R2) for receiving models** (`Realization.receivingResidualReceiving_of_hasLowDisplays`,
compiled in this repository): through the bounded coatom form, the compiled acquisition with the
first coatom closed, and the bounded pinned extension
(`Realization.receivingResidualReceiving_of_boundedCoatom_sourceGapLast`).  The model application
is the finite-cut receiving of the given model and its exact consistency: the display is received
over the cover of the context at the cutoff, the private labels stay literal by consistency,
recovery gives the donor, and restriction gives the original donor over the original tuple.
**The main theorem** with (R2) replaced by LOW displays
(`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_lowDisplays`), conditional on (R4),
`StageType.HasLowDisplays` at universe `0`, and (R3) for receiving models.

**The instance without new tops** (`StageType.exists_isLowDisplay_of_forall_top_root`, compiled in
this repository): at a limit stage, if every top of `tb` avoids the new point, the exact pinned
extension of `t'` through `tb` is a LOW display (`StageType.IsLowDisplay.of_forall_top_root`).  No
source-gap clause is used; the separator reading is needed only for the donor tops through the
new point.

**Status.**  `StageType.HasLowDisplays` is proved (`StageType.hasLowDisplays_of_padded`), and so are
its stronger forms (`StageType.hasLowLayers_of_padded`,
`StageType.hasControlledLowDisplays_of_padded`, `StageType.hasSeparatedLowDisplays_of_padded`) and
(R2) for receiving models (`Realization.receivingResidualReceiving_of_padded`), all in
`VaughtConjecture.MainTheorem.LowPaddedRoute`.  (R4) and (R3) for receiving models remain
hypotheses of the main theorem (`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded`).

## Placement

This file belongs to Layer 6 of `roadmap/README.md`.
-/

universe u w

namespace VaughtConjecture

open Finset Label

namespace StageType

variable {α : Ordinal.{u}} {n k K : ℕ}

/-- The source-gap clauses at the last point do not depend on the root, as long as the root avoids
the last point: they hold along `Fin.castSuccEmb`. -/
theorem IsSourceGapContextAt.castSuccEmb {t' : StageType.{u} α (k + 1)}
    {h : Fin n ↪ Fin (k + 1)} {o r : Fin t'.card}
    (hs : t'.IsSourceGapContextAt K h (Fin.last k) o r) :
    t'.IsSourceGapContextAt K Fin.castSuccEmb (Fin.last k) o r where
  notMem_range := fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi
  topGrade_eq := hs.topGrade_eq
  scope_owner := hs.scope_owner
  grade_owner := hs.grade_owner
  label_owner := hs.label_owner
  label_lost := hs.label_lost
  mem_scope_lost := hs.mem_scope_lost
  gap_owner := hs.gap_owner
  gap_retained := hs.gap_retained

/-- **LOW displays at source-gap contexts**: at every limit stage, every LOW family
(`IsLowFamily`: a legal source-gap context `t'` of grade `K` on `k + 1` points with the lost point
last, and a legal donor `tb` of top grade at most `K` with the same face `p` along
`Fin.castSuccEmb`) has a LOW display at a threshold occurring at the stage.

Proved: `StageType.hasLowDisplays_of_padded`, in `VaughtConjecture.MainTheorem.LowPaddedRoute`
(through the separated LOW displays; `K < k` through the padded tower of the LOW clause over the
proper donor fields of every grade, `K = k` by `StageType.hasLowLayersOn_eq`, `K = k + 1` by
`StageType.hasLowLayersOn_fullGradeAll`).  With a label other than `⊥` above `K < k` the
completed display over the LOW layer with the actual labels carries no separator
labelled `⊤` (`StageType.not_lowReadingFamily`); the padded tower reads the actual state through
the cutoff of the state of each cell of full scope above `K` instead. -/
def HasLowDisplays : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (a : Label.{u}), AtStage α a ∧ IsLowDisplay t' tb D a

/-- **Separated LOW displays at source-gap contexts**: the statement of `HasLowDisplays` with a
separated display (`IsSeparatedLowDisplay`).  Proved: `StageType.hasSeparatedLowDisplays_of_padded`,
in `VaughtConjecture.MainTheorem.LowPaddedRoute`. -/
def HasSeparatedLowDisplays : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (lo hi : Fin D.card), IsSeparatedLowDisplay t' tb D lo hi

/-- **Controlled LOW displays at source-gap contexts** (proved:
`StageType.hasControlledLowDisplays_of_padded`, in `VaughtConjecture.MainTheorem.LowPaddedRoute`):
the statement of
`HasSeparatedLowDisplays` with the separator reading given by the controller reading
(`IsControllerReading`) at grade `K`: every LOW family `(t', tb)` with owner `o` and lost top `r`
has a legal display `D` with separator cells `lo`, `hi` of grade at most `K`, labelled by a proper
label and by `⊤`, whose controllers of grade `K` read the private copies of `o` and `r`, the
separator, and the donor tops as required.  A statement about the rows of the controllers of `D`;
no lawful section of `D` other than its labels enters. -/
def HasControlledLowDisplays : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some t')
        (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) (lo hi : Fin D.card),
        D.IsLegal ∧ D.label lo ≠ ⊤ ∧ D.label hi = ⊤ ∧ D.toCellScheme.grade lo ≤ K ∧
          D.toCellScheme.grade hi ≤ K ∧
          IsControllerReading D K (faceCell h₁ o) (faceCell h₁ r) lo hi
            {i | ∃ x, tb.label x = ⊤ ∧ faceCell h₂ x = i}

/-- **The controller reading gives separated displays**
(`StageType.IsSeparatedLowDisplay.of_controllerReading`). -/
theorem HasControlledLowDisplays.hasSeparatedLowDisplays (h : HasControlledLowDisplays.{u}) :
    HasSeparatedLowDisplays.{u} := by
  intro α K k t' tb p o r hα hF
  obtain ⟨D, h₁, h₂, lo, hi, hD, hlo, hhi, hlog, hhig, hX⟩ := h t' tb p o r hα hF
  exact ⟨D, lo, hi, IsSeparatedLowDisplay.of_controllerReading hF.isSourceGapContextAt
    hF.topGrade_donor hD h₁ h₂ hlo hhi hlog hhig hX⟩

/-- **LOW layers at source-gap contexts**: every LOW family `(t', tb)` with owner `o` and lost top
`r` has a legal display `D` with a LOW layer at grade `K` (`IsLowLayer`) whose separator `lo`, `hi`
is labelled by a proper label and by `⊤`.  Proved: `StageType.hasLowLayers_of_padded`, in
`VaughtConjecture.MainTheorem.LowPaddedRoute`. -/
def HasLowLayers : Prop :=
  ∀ ⦃α : Ordinal.{u}⦄ ⦃K k : ℕ⦄ (t' tb : StageType.{u} α (k + 1)) (p : StageType.{u} α k)
    (o r : Fin t'.card), Order.IsSuccLimit α → IsLowFamily K t' tb p o r →
      ∃ (D : StageType.{u} α (k + 2)) (h₁ : restrictFace Fin.castSuccEmb D = some t')
        (h₂ : restrictFace (extendByLast Fin.castSuccEmb) D = some tb) (G : Finset Label.{u})
        (entry : Fin D.card → LowField D → Label.{u}) (s : LowField D → Label.{u})
        (lo hi : Fin D.card), D.IsLegal ∧ D.label lo ≠ ⊤ ∧ D.label hi = ⊤ ∧
          IsLowLayer K h₁ h₂ o r G entry s lo hi

/-- **LOW layers give controlled LOW displays** (`StageType.IsLowLayer.isControllerReading`). -/
theorem HasLowLayers.hasControlledLowDisplays (h : HasLowLayers.{u}) :
    HasControlledLowDisplays.{u} := by
  intro α K k t' tb p o r hα hF
  obtain ⟨D, h₁, h₂, G, entry, s, lo, hi, hD, hlo, hhi, hL⟩ := h t' tb p o r hα hF
  have hs := hF.isSourceGapContextAt
  have hr : t'.toCellScheme.grade r ≤ K := hs.topGrade_eq ▸ grade_le_topGrade hs.label_lost
  exact ⟨D, h₁, h₂, lo, hi, hD, hlo, hhi, (congrArg Prod.snd hL.gradedIndex_lo).le,
    (congrArg Prod.snd hL.gradedIndex_hi).le,
    hL.isControllerReading hs.grade_owner.le hr hF.topGrade_donor⟩

/-- **Separated displays give LOW displays** (`StageType.exists_isLowDisplay_of_separated`). -/
theorem HasSeparatedLowDisplays.hasLowDisplays (h : HasSeparatedLowDisplays.{u}) :
    HasLowDisplays.{u} := by
  intro α K k t' tb p o r hα hF
  obtain ⟨D, lo, hi, hD⟩ := h t' tb p o r hα hF
  obtain ⟨a, ha, hDa⟩ := exists_isLowDisplay_of_separated hα hD
  exact ⟨D, a, ha, hDa⟩

/-- **The instance without new tops**: at a limit stage, for a legal `t'` on `k + 1` points with
face `p` along `Fin.castSuccEmb` and a legal coface `tb` of `p` whose tops all avoid the new
point, the exact pinned extension of `t'` through `tb` is a LOW display at a threshold occurring
at the stage. -/
theorem exists_isLowDisplay_of_forall_top_root (hα : Order.IsSuccLimit α)
    {t' : StageType.{u} α (k + 1)} (ht' : t'.IsLegal) {p : StageType.{u} α k}
    (hp : restrictFace Fin.castSuccEmb t' = some p) {tb : StageType.{u} α (k + 1)}
    (htb : tb ∈ p.cofaces) (htop : ∀ x, tb.label x = ⊤ → Fin.last k ∉ tb.toCellScheme.scope x) :
    ∃ (D : StageType.{u} α (k + 2)) (a : Label.{u}), AtStage α a ∧ IsLowDisplay t' tb D a := by
  obtain ⟨D, hD, h₁, h₂⟩ :=
    exists_pinned_extension_of_isSuccPrelimit hα.isSuccPrelimit ht' hp htb.1 htb.2
  obtain ⟨o, hoα, ho⟩ := D.exists_lt_forall_label_lt hα
  have hoα' : (o : Label.{u}) < α := by exact_mod_cast hoα
  exact ⟨D, o, .inl hoα', IsLowDisplay.of_forall_top_root hD h₁ h₂ htop (ne_top_of_lt hoα')
    fun i hi ↦ (ho i hi).le⟩

end StageType

namespace Realization

open StageType

/-- **The bounded coatom form from LOW displays**: LOW displays at source-gap contexts give
bounded coatom cutoff determination for the source-gap contexts with the lost point last.  The
coface is the LOW display of `(t', tb)`, and the cutoff is a permitted cutoff above its
threshold. -/
theorem BoundedCoatomCutoffDetermination.of_hasLowDisplays (hlow : HasLowDisplays.{u}) :
    BoundedCoatomCutoffDetermination.{u} fun K t' h ↦ t'.IsSourceGapContextLast K h where
  exists_coface α K n k t' g p hα ht' hP hp tb htb hK d hd := by
    obtain ⟨l, o, r, hl, hs⟩ := hP
    obtain rfl : l = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    obtain ⟨D, a, ha, hD⟩ :=
      hlow t' tb p o r hα ⟨ht', htb.1, hp, htb.2, hs.castSuccEmb, hK⟩
    obtain ⟨δ, hδ, hdet⟩ := hD.exists_cutoff hα ha hd
    exact ⟨D, hD.mem_cofaces, hD.face_donor, δ, hδ, hdet⟩

/-- **(R2) for receiving models from LOW displays at source-gap contexts**: the bounded coatom
form (`BoundedCoatomCutoffDetermination.of_hasLowDisplays`) through the compiled acquisition with
the first coatom closed and the bounded pinned extension
(`receivingResidualReceiving_of_boundedCoatom_sourceGapLast`). -/
theorem receivingResidualReceiving_of_hasLowDisplays (hlow : HasLowDisplays.{u}) :
    ReceivingResidualReceiving.{u, w} :=
  receivingResidualReceiving_of_boundedCoatom_sourceGapLast
    (BoundedCoatomCutoffDetermination.of_hasLowDisplays hlow)

end Realization

namespace MainTheorem

open FirstOrder Language baseLanguage Realization StageType Expansion

/-- **The thin `ℵ₁` spectrum with (R2) from LOW displays**: the three-hypothesis receiving form
(`densitySentence_hasThinAlephOneSpectrum_of_receivingModels'`) with (R2) for receiving models
given by LOW displays at source-gap contexts
(`Realization.receivingResidualReceiving_of_hasLowDisplays`).  Conditional on (R4) for receiving
models (`hR4`), LOW displays at source-gap contexts (`hlow`), and (R3) for receiving models
(`hhol`).  The second is proved (`StageType.hasLowDisplays_of_padded`); the form without it is
`MainTheorem.densitySentence_hasThinAlephOneSpectrum_of_padded`. -/
theorem densitySentence_hasThinAlephOneSpectrum_of_lowDisplays
    (hR4 : ReceivingStableCappedReceiving.{0}) (hlow : HasLowDisplays.{0})
    (hhol : HollowReceiving.{0, 0} IsReceivingCoverHollowAtBlock) :
    HasThinAlephOneSpectrum densitySentence.{0} :=
  densitySentence_hasThinAlephOneSpectrum_of_receivingModels' hR4
    (receivingResidualReceiving_of_hasLowDisplays hlow) hhol

end MainTheorem

end VaughtConjecture

end
